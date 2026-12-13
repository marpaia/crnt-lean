import CRNT.Persistence.ConservativePersistence
import CRNT.Examples.ConservativeNonPersistent
import CRNT.Persistence.VariableRateFloor
import CRNT.Persistence.UnconditionalWRPersistence

/-! Axiom audit: weakly reversible persistence (bounded trajectories; conservative networks). -/

/-- info: 'CRNT.Persistence.cut_pairing_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Persistence.cut_pairing_nonneg

/-- info: 'CRNT.Persistence.exists_crossing_of_reflTransGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Persistence.exists_crossing_of_reflTransGen

/-- info: 'CRNT.Network.dot_massActionField_nonneg_of_weaklyReversible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.dot_massActionField_nonneg_of_weaklyReversible

/-- info: 'CRNT.Network.exists_slack_weaklyReversible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.exists_slack_weaklyReversible

/-- info: 'CRNT.Network.weaklyReversible_forward_floor_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_forward_floor_uniform

/-- info: 'CRNT.Network.weaklyReversible_forward_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_forward_floor

/-- info: 'CRNT.Network.orbit_pos_forward_of_bdd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.orbit_pos_forward_of_bdd_nonneg

/-- info: 'CRNT.Network.conservative_forward_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.conservative_forward_bound

/-- info: 'CRNT.Network.weaklyReversible_conservative_persistentFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_conservative_persistentFrom

/-- info: 'CRNT.Network.weaklyReversible_conservative_structurallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_conservative_structurallyPersistent

/-- info: 'CRNT.Network.persistenceConjectureStrong_of_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.persistenceConjectureStrong_of_conservative

/-- info: 'CRNT.Network.persistenceConjecture_of_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.persistenceConjecture_of_conservative

/-- info: 'CRNT.Examples.Minimal.isConservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.Minimal.isConservative

/-- info: 'CRNT.Examples.Minimal.not_persistentFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.Minimal.not_persistentFrom

/-- info: 'CRNT.Examples.Minimal.not_structurallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.Minimal.not_structurallyPersistent

/-- info: 'CRNT.Network.exists_field_lower_bound_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.exists_field_lower_bound_uniform

/-- info: 'CRNT.Network.exists_slack_varK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.exists_slack_varK

/-- info: 'CRNT.Network.orbit_pos_forward_varK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.orbit_pos_forward_varK

/-- info: 'CRNT.Network.sub_mem_stoichSubspace_of_solution_varK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.sub_mem_stoichSubspace_of_solution_varK

/-- info: 'CRNT.Network.weaklyReversible_forward_floor_varK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_forward_floor_varK

/-- info: 'CRNT.Network.weaklyReversible_conservative_confined_varK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_conservative_confined_varK

-- non-vacuity: weak reversibility cannot be dropped from the conservative theorem
example : CRNT.Examples.Minimal.N.IsConservative ∧ ¬ CRNT.Examples.Minimal.N.WeaklyReversible ∧
    ¬ CRNT.Examples.Minimal.N.StructurallyPersistent :=
  ⟨CRNT.Examples.Minimal.isConservative, CRNT.Examples.Minimal.not_weaklyReversible,
    CRNT.Examples.Minimal.not_structurallyPersistent⟩

/-! Axiom audit: unconditional boundedness and persistence for all weakly reversible mass-action
systems in arbitrary dimension (resolving D12). -/

/-- info: 'CRNT.Persistence.exists_compact_wr_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Persistence.exists_compact_wr_region

/-- info: 'CRNT.Network.weaklyReversible_confined_varK_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_confined_varK_uniform

/-- info: 'CRNT.Network.weaklyReversible_confined_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_confined_uniform

/-- info: 'CRNT.Network.weaklyReversible_forward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_forward_bounded

/-- info: 'CRNT.Network.weaklyReversible_forward_floor_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_forward_floor_unconditional

/-- info: 'CRNT.Network.weaklyReversible_omegaPoint_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_omegaPoint_positive

/-- info: 'CRNT.Network.weaklyReversible_persistentFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_persistentFrom

/-- info: 'CRNT.Network.weaklyReversible_structurallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_structurallyPersistent

/-- info: 'CRNT.Network.weaklyReversible_structurallyPersistentStd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_structurallyPersistentStd

/-- info: 'CRNT.Network.persistenceConjectureStrong_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.persistenceConjectureStrong_unconditional

/-- info: 'CRNT.Network.persistenceConjecture_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.persistenceConjecture_unconditional

/-- info: 'CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_structurallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_structurallyPersistent

/-- info: 'CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_bounded_and_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_bounded_and_persistent

/-- info: 'CRNT.Network.weaklyReversible_exists_global_confined_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_exists_global_confined_solution

/-- info: 'CRNT.Network.weaklyReversible_unique_forward_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_unique_forward_solution

/-- info: 'CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_not_isSubconservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_not_isSubconservative

/-- info: 'CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_not_isConservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_not_isConservative

/-- info: 'CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_exists_global_confined_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.ThreeSpeciesRankThreeTwoLinkageExample.N_exists_global_confined_solution
