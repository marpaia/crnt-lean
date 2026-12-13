"""Exercise the compiled analyzer, including siphon verdicts, CLI flags, and strict validation.

Run after `lake build analyze`: python3 -m unittest discover -s test -p '*_cli.py'.
"""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
ANALYZE = ROOT / ".lake" / "build" / "bin" / "analyze"


def network(num_species, *reactions):
    return {
        "numSpecies": num_species,
        "reactions": [
            {"source": source, "target": target} for source, target in reactions
        ],
    }


class AnalyzeCLI(unittest.TestCase):
    def invoke(self, payload=None, args=()):
        return subprocess.run(
            [str(ANALYZE), *args], input=payload, text=True, capture_output=True,
            timeout=30, cwd=ROOT,
        )

    def analyze(self, data, args=()):
        result = self.invoke(json.dumps(data), args=args)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def test_reversible_pair(self):
        actual = self.analyze(network(2, ([1, 0], [0, 1]), ([0, 1], [1, 0])))
        expected = {
            "version": 20, "numSpecies": 2, "numReactions": 2, "numComplexes": 2,
            "numLinkageClasses": 1, "stoichRank": 1, "deficiency": 0,
            "conservationLawDim": 1, "weaklyReversible": True,
            "unconditionalWRPersistence": True,
            "isConservative": True,
            "oneTerminalSLCPerLinkageClass": True,
            "deficiencyOneHypotheses": True,
            "hasCriticalSiphon": False, "persistenceCertified": True,
            "noPositivePeriodicOrbitCertified": True, "stoichRankTwo": False,
            "noDrainableSiphon": True, "noSelfReplicableSiphon": True,
            "minimalCriticalSiphonDichotomy": True, "persistenceSiphonDichotomy": True,
        }
        self.assertEqual({key: actual[key] for key in expected}, expected)

    def test_drainable_and_self_replicable_siphons(self):
        # 2A -> A can drain the only siphon; A -> 2A can replicate it. Reversing
        # both reactions admits both behaviors, so both exclusion flags must be false.
        cases = [
            (network(1, ([2], [1])), False, True),
            (network(1, ([1], [2])), True, False),
            (network(1, ([2], [1]), ([1], [2])), False, False),
        ]
        for data, no_drain, no_replicate in cases:
            with self.subTest(data=data):
                actual = self.analyze(data)
                self.assertEqual(actual["noDrainableSiphon"], no_drain)
                self.assertEqual(actual["noSelfReplicableSiphon"], no_replicate)
                self.assertTrue(actual["hasCriticalSiphon"])
                self.assertTrue(actual["minimalCriticalSiphonDichotomy"])
                self.assertFalse(actual["persistenceSiphonDichotomy"])

    def test_batch_matches_single_analysis(self):
        inputs = [network(0), network(1, ([1], [2]))]
        self.assertEqual(self.analyze(inputs), [self.analyze(data) for data in inputs])

    def test_empty_network(self):
        actual = self.analyze(network(0))
        self.assertEqual(actual["stoichRank"], 0)
        self.assertEqual(actual["deficiency"], 0)
        self.assertIsNone(actual["hopfBoundaryMargin"])
        self.assertIsNone(actual["gershgorinStabilityMargin"])
        self.assertIsNone(actual["gershgorinColStabilityMargin"])

    def test_invalid_input(self):
        for payload in ("{", '{"numSpecies":-1,"reactions":[]}', "[{}]"):
            with self.subTest(payload=payload):
                result = self.invoke(payload)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, "")
                self.assertIn("analyze: invalid NetworkData JSON:", result.stderr)

    def test_help_and_version_flags(self):
        help_res = self.invoke(args=("--help",))
        self.assertEqual(help_res.returncode, 0, help_res.stderr)
        self.assertIn("Usage: analyze", help_res.stdout)
        self.assertIn("contract v20", help_res.stdout)

        ver_res = self.invoke(args=("--version",))
        self.assertEqual(ver_res.returncode, 0, ver_res.stderr)
        self.assertEqual(ver_res.stdout.strip(), "crnt-lean analyze (contract v20)")

    def test_unknown_flag_exits_two(self):
        res = self.invoke(args=("--bogus",))
        self.assertEqual(res.returncode, 2)
        self.assertIn("unknown option '--bogus'", res.stderr)

    def test_pretty_and_file_input(self):
        data = network(2, ([1, 0], [0, 1]), ([0, 1], [1, 0]))
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "net.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            res = self.invoke(args=("--pretty", str(path)))
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("\n", res.stdout.strip())
            self.assertEqual(json.loads(res.stdout), self.analyze(data))

    def test_strict_validates_vector_lengths(self):
        bad = network(2, ([1], [0, 1]))
        # Default mode pads missing entries with 0 and succeeds
        self.assertEqual(self.analyze(bad)["numSpecies"], 2)
        # Strict mode rejects mismatched source/target lengths
        res = self.invoke(json.dumps(bad), args=("--strict",))
        self.assertEqual(res.returncode, 1)
        self.assertIn("source length 1 != numSpecies 2", res.stderr)

    def test_three_species_cycle_margins(self):
        # 3-species reversible cycle A <-> B <-> C <-> A
        data = network(
            3,
            ([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [1, 0, 0]),
            ([0, 1, 0], [0, 0, 1]), ([0, 0, 1], [0, 1, 0]),
            ([0, 0, 1], [1, 0, 0]), ([1, 0, 0], [0, 0, 1]),
        )
        actual = self.analyze(data, args=("--strict",))
        self.assertEqual(actual["deficiency"], 0)
        self.assertTrue(actual["weaklyReversible"])
        self.assertTrue(actual["persistenceCertified"])
        self.assertIsNotNone(actual["hopfBoundaryMargin"])
        self.assertIsNotNone(actual["gershgorinStabilityMargin"])
        self.assertIsNotNone(actual["gershgorinColStabilityMargin"])

    def test_v20_unconditional_wr_persistence_non_conservative(self):
        # Open inflow/outflow 0 <-> A is weakly reversible, non-conservative,
        # and unconditionally persistent/bounded by D12.
        open_wr = network(1, ([0], [1]), ([1], [0]))
        actual = self.analyze(open_wr, args=("--strict",))
        self.assertEqual(actual["version"], 20)
        self.assertTrue(actual["weaklyReversible"])
        self.assertTrue(actual["unconditionalWRPersistence"])
        self.assertFalse(actual["isConservative"])

        # Irreversible chain A -> B -> C is conservative but NOT weakly reversible.
        chain = network(3, ([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [0, 0, 1]))
        chain_actual = self.analyze(chain, args=("--strict",))
        self.assertFalse(chain_actual["weaklyReversible"])
        self.assertFalse(chain_actual["unconditionalWRPersistence"])
        self.assertTrue(chain_actual["isConservative"])

    def test_v20_conservativity_cases(self):
        # Reversible dimerization A + B <-> C is conservative (v = (1, 1, 2)).
        binding = network(3, ([1, 1, 0], [0, 0, 1]), ([0, 0, 1], [1, 1, 0]))
        self.assertTrue(self.analyze(binding)["isConservative"])

        # Autocatalytic A -> 2A is not conservative.
        autocat = network(1, ([1], [2]))
        self.assertFalse(self.analyze(autocat)["isConservative"])

        # Schlogl 0 <-> A, 2A <-> 3A is weakly reversible, delta=1, non-conservative.
        schlogl = network(1, ([0], [1]), ([1], [0]), ([2], [3]), ([3], [2]))
        s_act = self.analyze(schlogl, args=("--strict",))
        self.assertEqual(s_act["deficiency"], 1)
        self.assertFalse(s_act["isConservative"])
        self.assertTrue(s_act["unconditionalWRPersistence"])
        self.assertTrue(s_act["oneTerminalSLCPerLinkageClass"])
        self.assertFalse(s_act["deficiencyOneConditions"])
        self.assertFalse(s_act["deficiencyOneHypotheses"])

    def test_v20_deficiency_one_hypotheses_and_terminal_slc(self):
        # 0 <-> A <-> 2A: n=3, l=1, s=1 => delta=1, single linkage class, 1 terminal SLC.
        d1_single = network(1, ([0], [1]), ([1], [0]), ([1], [2]), ([2], [1]))
        act = self.analyze(d1_single, args=("--strict",))
        self.assertEqual(act["deficiency"], 1)
        self.assertTrue(act["deficiencyOneConditions"])
        self.assertTrue(act["oneTerminalSLCPerLinkageClass"])
        self.assertTrue(act["deficiencyOneHypotheses"])

        # Fork A -> B, A -> C: 1 linkage class, 2 terminal SLCs ({B}, {C}), delta=0.
        fork = network(3, ([1, 0, 0], [0, 1, 0]), ([1, 0, 0], [0, 0, 1]))
        f_act = self.analyze(fork, args=("--strict",))
        self.assertTrue(f_act["deficiencyOneConditions"])
        self.assertFalse(f_act["oneTerminalSLCPerLinkageClass"])
        self.assertFalse(f_act["deficiencyOneHypotheses"])
        self.assertFalse(f_act["unconditionalWRPersistence"])


if __name__ == "__main__":
    unittest.main()
