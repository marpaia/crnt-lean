-- Deriving handlers used by example and generated networks (`deriving Fintype`)
import Mathlib.Tactic.DeriveFintype

-- Per-domain umbrella modules for the verified CRNT core
import CRNT.Core
import CRNT.Decision
import CRNT.Geometry
import CRNT.Kinetics
import CRNT.Equilibria
import CRNT.Deficiency
import CRNT.Dynamics
import CRNT.Persistence
import CRNT.Multistationarity
import CRNT.Stochastic
import CRNT.Analysis
import CRNT.Algebra
import CRNT.Design
import CRNT.Theorems
import CRNT.OscillationCore
import CRNT.Extras
import CRNT.Examples

/-!
# `crnt-lean`: Chemical Reaction Network Theory in Lean 4

Top-level import for the stable core of the `CRNT` library. It re-exports the basic
CRN data structures, the reaction-graph and stoichiometry layers, mass-action
kinetics, the deficiency definition, and the deficiency-zero statement interface.

The stable core plus the global-persistence and oscillation APIs is re-exported
here.  Research-frontier statements in those layers are represented as ordinary
propositions, never as axioms; importing `CRNT` therefore does not turn an
unproved global claim into an available theorem.

Two caveats, both machine-checked by `scripts/`:

* Modules whose definitions do not yet carry their intended meaning (`:= True`,
  `dummy : True`, `isTrue` deciders) are listed in `LEDGER.md` and are deliberately
  excluded from this umbrella.  `scripts/check_stubs.py` fails if a new one appears
  or if one of them is re-exported here.
* Modules that do not elaborate are listed in `scripts/known_broken.txt`, which the
  lakefile consumes as its exclusion list.  `scripts/check_exclusions.py` fails if
  that list grows.
-/
