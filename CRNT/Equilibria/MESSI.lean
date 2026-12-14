import CRNT.Equilibria.ToricParametrization
import CRNT.LinearAlgebra.RationalDenominator
import CRNT.Reduction.Intermediates
import CRNT.Stoich.ConservationDimension

/-!
# Partitioned MESSI Systems and Rational Parametrizations of Toric Steady States

This module completes field-map leaf **S17** (Pérez Millán–Dickenstein 2018,
*"The Structure of MESSI Biological Systems"*, SIAM J. Appl. Dyn. Syst. 17(2):1650–1682;
Pérez Millán–Dickenstein–Shiu–Conradi 2012):

## Part 1: Integer-lattice bases and rational (Laurent-monomial) parametrizations

Every toric steady-state family `x ^ aᵢ = cᵢ x ^ bᵢ` has integer exponent-difference vectors
`aᵢ - bᵢ ∈ ℤ^S`. We prove:
* `CRNT.exists_int_basis_expLogKernel`: the real log-kernel `expLogKernel a b` admits a finite
  **integer basis** `B : Fin d → S → ℤ` whose cast vectors are `ℝ`-linearly independent and
  span `expLogKernel a b`.
* `CRNT.laurentParametrization`: for a positive reference steady state `x*` and integer matrix
  `B : Fin d → S → ℤ`, the Laurent-monomial map
  `t ↦ (s ↦ x* s * ∏ j, (t j) ^ (B j s))` (using integer powers `zpow`, i.e. a genuine rational
  function on `(0, ∞)^d`).
* `CRNT.Network.toric_exists_rationalParametrization`: every mass-action network with toric
  steady states and a positive steady state admits an **injective rational (Laurent-monomial)
  parametrization** `(0, ∞)^d → (0, ∞)^S` whose image is exactly the set of positive steady
  states.

## Part 2: Partitioned MESSI systems

Following Pérez Millán–Dickenstein (2018, Def. 2.1), a **MESSI system** partitions the species
set `S` into a set `S₀` of intermediate species and `m` pairwise-disjoint nonempty core
partitions `S₁, ..., Sₘ`, where:
* intermediates appear only as singleton complexes (`IsIntermediateSet S₀`);
* core complexes contain at most one species from each core partition (allowing bimolecular
  enzyme–substrate complexes `E + S`, unlike `SingletonSource`);
* each intermediate `h ∈ S₀` carries a partition signature `sig h : Fin m → ℕ`, and every
  reaction preserves the extended mass of every core partition `α : Fin m`.

We prove:
* `CRNT.Network.MESSISystem.partitionWeight_mem_conservationLawSpace`: each core partition `α`
  induces a nonnegative integer conservation law in `N.conservationLawSpace`;
* `CRNT.Network.MESSISystem.partitionWeight_linearIndependent` and
  `numPartitions_le_finrank_conservationLawSpace`: the `m` partition conservation laws are
  linearly independent, so `m ≤ Module.finrank ℝ N.conservationLawSpace`;
* `CRNT.Network.MESSISystem.totalWeight_pos` and `totalWeight_mem_conservationLawSpace`: when
  every intermediate has a nonzero signature, the sum of partition weights is a strictly
  positive conservation law (hence every compatibility class is compact);
* `CRNT.Network.MESSISystem.intermediate_source_monomial_eq_coord`: for every reaction whose
  source contains an intermediate `h ∈ S₀`, its mass-action monomial is simply `x h` (linear in
  the intermediate concentration).

## Part 3: Worked example

`CRNT.Examples.MESSIFutileCycle` verifies the 6-species enzymatic phosphorylation futile cycle
`E + S₀ ⇄ ES → E + S₁`, `F + S₁ ⇄ FS → F + S₀` as a genuine `MESSISystem` (with 3 core
partitions, 2 intermediates, and bimolecular complexes), establishing its three linearly
independent partition conservation laws, strict conservativity, toric steady states
(`hasToricSteadyStates`), positive steady-state existence, and injective rational
(Laurent-monomial) parametrization (`exists_rationalParametrization`) for every rate vector.
-/

namespace CRNT

open scoped BigOperators

section RationalParametrization

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A `ℚ`-linearly independent family of rational vectors remains `ℝ`-linearly independent
after casting entries from `ℚ` to `ℝ`. -/
theorem linearIndependent_rat_cast_real {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : κ → ι → ℚ)
    (hu : LinearIndependent ℚ u) :
    LinearIndependent ℝ (fun j i => (u j i : ℝ)) := by
  classical
  -- Construct a ℚ-linear left inverse L : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) with L (u j) = Pi.single j 1
  let spanU : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (Set.range u)
  let bU : Module.Basis κ ℚ spanU := Module.Basis.span hu
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl spanU
  let proj : (ι → ℚ) →ₗ[ℚ] spanU := Submodule.projectionOnto spanU W hW
  let L : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) := bU.equivFun.toLinearMap.comp proj
  have hL_u : ∀ j : κ, L (u j) = Pi.single j (1 : ℚ) := by
    intro j
    have hmem : u j ∈ spanU := Submodule.subset_span ⟨j, rfl⟩
    have hproj : proj (u j) = ⟨u j, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨u j, hmem⟩
    have hb : bU j = ⟨u j, hmem⟩ := Module.Basis.span_apply hu j
    ext k
    change bU.equivFun (proj (u j)) k = (Pi.single j (1 : ℚ) : κ → ℚ) k
    rw [hproj, ← hb, Module.Basis.equivFun_self]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  -- Represent L as a matrix P : Matrix κ ι ℚ
  let P : Matrix κ ι ℚ := fun k i => L (Pi.single i 1) k
  have hP_mul : ∀ v : ι → ℚ, P.mulVec v = L v := by
    intro v
    ext k
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℚ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, P, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hP_u : ∀ j k : κ, ∑ i : ι, (P k i : ℝ) * (u j i : ℝ) = if k = j then 1 else 0 := by
    intro j k
    have h1 := congrFun (hP_mul (u j)) k
    rw [hL_u j, Pi.single_apply] at h1
    simp only [Matrix.mulVec, dotProduct] at h1
    have hcast : ((∑ i : ι, P k i * u j i : ℚ) : ℝ) = ((if k = j then (1 : ℚ) else 0 : ℚ) : ℝ) :=
      congrArg (Rat.cast : ℚ → ℝ) h1
    simpa [Rat.cast_sum, Rat.cast_mul, apply_ite] using hcast
  -- Now prove ℝ-linear independence
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ∑ i : ι, (P j i : ℝ) * (∑ k : κ, c k * (u k i : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [hi, mul_zero]
  have hswap : ∑ i : ι, (P j i : ℝ) * (∑ k : κ, c k * (u k i : ℝ)) =
      ∑ k : κ, c k * (∑ i : ι, (P j i : ℝ) * (u k i : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hswap] at h0
  have hsimp : ∑ k : κ, c k * (∑ i : ι, (P j i : ℝ) * (u k i : ℝ)) = c j := by
    trans ∑ k : κ, c k * (if j = k then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun k _ => by rw [hP_u k j]
    · simp
  linarith

/-- **Existence of an integer basis for the log-kernel** of any finite family of binomials:
there exist `d : ℕ` and an integer family `B : Fin d → S → ℤ` whose cast vectors are
`ℝ`-linearly independent and span `expLogKernel a b`. -/
theorem exists_int_basis_expLogKernel {n : ℕ} (a b : Fin n → Complex S) :
    ∃ (d : ℕ) (B : Fin d → S → ℤ),
      LinearIndependent ℝ (fun j s => (B j s : ℝ)) ∧
      Submodule.span ℝ (Set.range (fun j s => (B j s : ℝ))) = expLogKernel a b := by
  classical
  -- Rational pairing map M_Q : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ)
  let MQ : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun v i => ∑ s : S, ((a i s : ℚ) - (b i s : ℚ)) * v s
      map_add' := fun v w => by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring }
  let KQ : Submodule ℚ (S → ℚ) := LinearMap.ker MQ
  let d : ℕ := Module.finrank ℚ KQ
  let bK : Module.Basis (Fin d) ℚ KQ := Module.finBasis ℚ KQ
  -- Clear denominators to obtain integer vectors B : Fin d → S → ℤ
  let B : Fin d → S → ℤ := fun j s => Network.clearRationalToInt (bK j : S → ℚ) s
  have hB_scale : ∀ j : Fin d, ∀ s : S,
      (B j s : ℚ) = (Network.rationalCommonDenominator (bK j : S → ℚ) : ℚ) * (bK j : S → ℚ) s :=
    fun j s => Network.cast_clearRationalToInt (bK j : S → ℚ) s
  -- Each B j lies in expLogKernel a b
  have hB_mem : ∀ j : Fin d, (fun s => (B j s : ℝ)) ∈ expLogKernel a b := by
    intro j
    rw [mem_expLogKernel]
    intro i
    have hkerQ : ∑ s : S, ((a i s : ℚ) - (b i s : ℚ)) * (bK j : S → ℚ) s = 0 :=
      congrFun (LinearMap.mem_ker.mp (bK j).2) i
    have hkerB : ∑ s : S, ((a i s : ℚ) - (b i s : ℚ)) * (B j s : ℚ) = 0 := by
      have : ∑ s : S, ((a i s : ℚ) - (b i s : ℚ)) * (B j s : ℚ) =
          (Network.rationalCommonDenominator (bK j : S → ℚ) : ℚ) *
            ∑ s : S, ((a i s : ℚ) - (b i s : ℚ)) * (bK j : S → ℚ) s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [hB_scale j s]; ring
      rw [this, hkerQ, mul_zero]
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hkerB
    unfold expPairing
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast] using hcast
  -- B is ℚ-linearly independent (positive scalar multiples of basis vectors)
  have hB_liQ : LinearIndependent ℚ (fun j s => (B j s : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ k : Fin d,
        (c k * (Network.rationalCommonDenominator (bK k : S → ℚ) : ℚ)) • (bK k : S → ℚ) = 0 := by
      ext s
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
      rw [← hs]
      refine Finset.sum_congr rfl fun k _ => by rw [hB_scale k s]; ring
    have hsum' : ∑ k : Fin d,
        (c k * (Network.rationalCommonDenominator (bK k : S → ℚ) : ℚ)) • bK k = 0 := by
      apply Subtype.ext
      simpa using hsum
    have hj := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hsum' j
    have hDpos : (Network.rationalCommonDenominator (bK j : S → ℚ) : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Network.rationalCommonDenominator_pos (bK j : S → ℚ)))
    exact (mul_eq_zero.mp hj).resolve_right hDpos
  -- Hence B is ℝ-linearly independent
  have hB_liR : LinearIndependent ℝ (fun j s => (B j s : ℝ)) := by
    have := linearIndependent_rat_cast_real (fun j s => (B j s : ℚ)) hB_liQ
    simpa [Rat.cast_intCast] using this
  -- Compare dimensions via rank-nullity to show span ℝ (range B) = expLogKernel a b
  have hspan_le : Submodule.span ℝ (Set.range (fun j s => (B j s : ℝ))) ≤ expLogKernel a b := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hB_mem j
  -- Lift a ℚ-basis of range MQ to ℝ-linearly independent vectors in range (expPairingMap a b)
  let RQ : Submodule ℚ (Fin n → ℚ) := LinearMap.range MQ
  let r : ℕ := Module.finrank ℚ RQ
  let bR : Module.Basis (Fin r) ℚ RQ := Module.finBasis ℚ RQ
  have hR_liQ : LinearIndependent ℚ (fun k i => (bR k : Fin n → ℚ) i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc' : ∑ j : Fin r, c j • bR j = 0 := by
      apply Subtype.ext; simpa using hc
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent c hc' k
  have hR_liR : LinearIndependent ℝ (fun k i => ((bR k : Fin n → ℚ) i : ℝ)) :=
    linearIndependent_rat_cast_real (fun k i => (bR k : Fin n → ℚ) i) hR_liQ
  have hR_mem : ∀ k : Fin r, (fun i => ((bR k : Fin n → ℚ) i : ℝ)) ∈ LinearMap.range (expPairingMap a b) := by
    intro k
    obtain ⟨v, hv⟩ := (bR k).2
    refine ⟨fun s => (v s : ℝ), ?_⟩
    ext i
    have hi := congrFun hv i
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hi
    change expPairing (a i) (b i) (fun s => (v s : ℝ)) = ((bR k : Fin n → ℚ) i : ℝ)
    unfold expPairing
    simpa [MQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast] using hcast
  have hr_le : r ≤ Module.finrank ℝ (LinearMap.range (expPairingMap a b)) := by
    have hsub : Submodule.span ℝ (Set.range (fun k i => ((bR k : Fin n → ℚ) i : ℝ))) ≤
        LinearMap.range (expPairingMap a b) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hR_mem k
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun k i => ((bR k : Fin n → ℚ) i : ℝ)))) :=
            (finrank_span_eq_card hR_liR).symm
      _ ≤ Module.finrank ℝ (LinearMap.range (expPairingMap a b)) := Submodule.finrank_mono hsub
  have hd_le : d ≤ Module.finrank ℝ (expLogKernel a b) := by
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j s => (B j s : ℝ)))) :=
            (finrank_span_eq_card hB_liR).symm
      _ ≤ Module.finrank ℝ (expLogKernel a b) := Submodule.finrank_mono hspan_le
  have hrankQ : r + d = Fintype.card S := by
    have h := LinearMap.finrank_range_add_finrank_ker MQ
    simpa [r, d, RQ, KQ, Module.finrank_fintype_fun_eq_card] using h
  have hrankR : Module.finrank ℝ (LinearMap.range (expPairingMap a b)) +
      Module.finrank ℝ (expLogKernel a b) = Fintype.card S := by
    have h := LinearMap.finrank_range_add_finrank_ker (expPairingMap a b)
    rw [← expLogKernel_eq_ker] at h
    simpa [Module.finrank_fintype_fun_eq_card] using h
  have hd_eq : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j s => (B j s : ℝ)))) =
      Module.finrank ℝ (expLogKernel a b) := by
    rw [finrank_span_eq_card hB_liR, Fintype.card_fin]
    omega
  exact ⟨d, B, hB_liR, Submodule.eq_of_le_of_finrank_eq hspan_le hd_eq⟩

/-- **Laurent-monomial (rational) parametrization**: given a positive reference concentration
`xstar` and an integer exponent matrix `B : Fin d → S → ℤ`, maps positive parameter vectors
`t : Fin d → ℝ` to `s ↦ xstar s * ∏ j, (t j) ^ (B j s)`.
For `t j > 0`, each coordinate is a genuine rational monomial in `t`. -/
noncomputable def laurentParametrization {d : ℕ} (xstar : Concentration S) (B : Fin d → S → ℤ)
    (t : Fin d → ℝ) : Concentration S :=
  fun s => xstar s * ∏ j : Fin d, (t j) ^ (B j s)

omit [DecidableEq S] [Fintype S] in
/-- The Laurent-monomial parametrization produces strictly positive concentrations from strictly
positive parameters. -/
theorem laurentParametrization_pos {d : ℕ} {xstar : Concentration S} (hxs : xstar.Positive)
    (B : Fin d → S → ℤ) {t : Fin d → ℝ} (ht : ∀ j, 0 < t j) :
    (laurentParametrization xstar B t).Positive := by
  intro s
  exact mul_pos (hxs s) (Finset.prod_pos fun j _ => zpow_pos (ht j) (B j s))

omit [DecidableEq S] [Fintype S] in
/-- Bridge between the Laurent-monomial parametrization and the exponential parametrization:
at `t j = Real.exp (c j)`, `laurentParametrization xstar B t s = xstar s * Real.exp (∑ j, c j * B j s)`. -/
theorem laurentParametrization_exp {d : ℕ} (xstar : Concentration S) (B : Fin d → S → ℤ)
    (c : Fin d → ℝ) :
    laurentParametrization xstar B (fun j => Real.exp (c j)) =
      fun s => xstar s * Real.exp (∑ j : Fin d, c j * (B j s : ℝ)) := by
  funext s
  unfold laurentParametrization
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_intCast, Real.exp_mul, Real.rpow_intCast]

omit [DecidableEq S] [Fintype S] in
/-- If the integer columns `B` are `ℝ`-linearly independent, then `laurentParametrization xstar B`
is **injective** on the positive orthant `{t | ∀ j, 0 < t j}`. -/
theorem laurentParametrization_injOn {d : ℕ} {xstar : Concentration S} (hxs : xstar.Positive)
    {B : Fin d → S → ℤ} (hB : LinearIndependent ℝ (fun j s => (B j s : ℝ))) :
    Set.InjOn (laurentParametrization xstar B) {t : Fin d → ℝ | ∀ j, 0 < t j} := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hlog : ∑ j : Fin d, (Real.log (t₁ j) - Real.log (t₂ j)) • (fun s => (B j s : ℝ)) = 0 := by
    funext s
    have hs := congrFun heq s
    have h1 : laurentParametrization xstar B t₁ s =
        xstar s * Real.exp (∑ j : Fin d, Real.log (t₁ j) * (B j s : ℝ)) := by
      have := congrFun (laurentParametrization_exp xstar B (fun j => Real.log (t₁ j))) s
      simpa [Real.exp_log (ht₁ _)] using this
    have h2 : laurentParametrization xstar B t₂ s =
        xstar s * Real.exp (∑ j : Fin d, Real.log (t₂ j) * (B j s : ℝ)) := by
      have := congrFun (laurentParametrization_exp xstar B (fun j => Real.log (t₂ j))) s
      simpa [Real.exp_log (ht₂ _)] using this
    rw [h1, h2] at hs
    have hexp : Real.exp (∑ j : Fin d, Real.log (t₁ j) * (B j s : ℝ)) =
        Real.exp (∑ j : Fin d, Real.log (t₂ j) * (B j s : ℝ)) :=
      mul_left_cancel₀ (ne_of_gt (hxs s)) hs
    have hsum := Real.exp_injective hexp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    linarith
  have hzero := Fintype.linearIndependent_iff.mp hB _ hlog
  funext j
  have hj : Real.log (t₁ j) = Real.log (t₂ j) := sub_eq_zero.mp (hzero j)
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (ht₁ j)) (Set.mem_Ioi.mpr (ht₂ j)) hj

namespace Network

/-- **Rational (Laurent-monomial) parametrization of toric steady states**:
every mass-action network with toric steady states and a positive steady state `x*` admits
an integer exponent matrix `B : Fin d → S → ℤ` such that the rational Laurent-monomial map
`t ↦ (s ↦ x* s * ∏ j, (t j) ^ (B j s))` is **injective** on `(0, ∞)^d` and its image is
**exactly** the set of positive steady states. -/
theorem toric_exists_rationalParametrization (N : Network S) (κ : RateConstants N)
    (htoric : N.HasToricSteadyStates κ) {xstar : Concentration S}
    (hxs_pos : xstar.Positive) (hxs_ss : N.IsMassActionSteadyState κ xstar) :
    ∃ (d : ℕ) (B : Fin d → S → ℤ),
      Set.InjOn (laurentParametrization xstar B) {t : Fin d → ℝ | ∀ j, 0 < t j} ∧
      {x : Concentration S | x.Positive ∧ N.IsMassActionSteadyState κ x} =
        laurentParametrization xstar B '' {t : Fin d → ℝ | ∀ j, 0 < t j} := by
  obtain ⟨n, a, b, c, hc, hiff⟩ := htoric
  obtain ⟨d, B, hB_li, hB_span⟩ := exists_int_basis_expLogKernel a b
  refine ⟨d, B, laurentParametrization_injOn hxs_pos hB_li, ?_⟩
  ext x
  constructor
  · rintro ⟨hx_pos, hx_ss⟩
    have hlog_mem : (fun s => Real.log (x s) - Real.log (xstar s)) ∈ expLogKernel a b := by
      rw [mem_expLogKernel]
      exact (binomial_solution_iff_log_orthogonal a b c hc hxs_pos hx_pos
        ((hiff xstar hxs_pos).mp hxs_ss)).mp ((hiff x hx_pos).mp hx_ss)
    rw [← hB_span, Finsupp.mem_span_range_iff_exists_finsupp] at hlog_mem
    obtain ⟨coeff, hcoeff⟩ := hlog_mem
    refine ⟨fun j => Real.exp (coeff j), fun j => Real.exp_pos _, ?_⟩
    rw [laurentParametrization_exp]
    funext s
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hcoeff
    have hs := congrFun hcoeff s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [hs, Real.exp_sub, Real.exp_log (hx_pos s), Real.exp_log (hxs_pos s),
      mul_div_cancel₀ _ (ne_of_gt (hxs_pos s))]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨laurentParametrization_pos hxs_pos B ht, ?_⟩
    rw [hiff _ (laurentParametrization_pos hxs_pos B ht)]
    rw [binomial_solution_iff_log_orthogonal a b c hc hxs_pos
      (laurentParametrization_pos hxs_pos B ht) ((hiff xstar hxs_pos).mp hxs_ss)]
    have hlog_eq : (fun s => Real.log (laurentParametrization xstar B t s) - Real.log (xstar s)) =
        ∑ j : Fin d, Real.log (t j) • (fun s => (B j s : ℝ)) := by
      funext s
      have hexp : laurentParametrization xstar B t s =
          xstar s * Real.exp (∑ j : Fin d, Real.log (t j) * (B j s : ℝ)) := by
        have := congrFun (laurentParametrization_exp xstar B (fun j => Real.log (t j))) s
        simpa [Real.exp_log (ht _)] using this
      rw [hexp, Real.log_mul (ne_of_gt (hxs_pos s)) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmem : (fun s => Real.log (laurentParametrization xstar B t s) - Real.log (xstar s)) ∈
        expLogKernel a b := by
      rw [hlog_eq, ← hB_span]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact mem_expLogKernel.mp hmem

end Network

end RationalParametrization

/-! ## Part 2: Partitioned MESSI Systems (Pérez Millán–Dickenstein 2018) -/

namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **A partitioned MESSI biological system** (Pérez Millán–Dickenstein 2018, Def. 2.1):
the species set `S` is partitioned into a set `intermediates` (`S₀`) of intermediate species
and `m` nonempty pairwise-disjoint core partitions `corePartition : Fin m → Finset S`, where:
* intermediates appear only as singleton complexes (`IsIntermediateSet intermediates`);
* every complex has at most one molecule in each core partition (allowing bimolecular
  enzyme–substrate complexes `E + S` across distinct core partitions);
* each intermediate `h ∈ intermediates` carries a partition signature `sig h : Fin m → ℕ`, and
  every reaction conserves the extended mass of each core partition `α : Fin m`. -/
structure MESSISystem (N : Network S) where
  /-- Number of core species partitions `S₁, ..., Sₘ`. -/
  numPartitions : ℕ
  /-- The set `S₀` of intermediate species. -/
  intermediates : Finset S
  /-- The `m` core species partitions `S₁, ..., Sₘ`. -/
  corePartition : Fin numPartitions → Finset S
  /-- Every core partition is nonempty. -/
  corePartition_nonempty : ∀ α, (corePartition α).Nonempty
  /-- Core partitions are pairwise disjoint. -/
  corePartition_disjoint : ∀ α β, α ≠ β → Disjoint (corePartition α) (corePartition β)
  /-- Intermediates are disjoint from every core partition. -/
  intermediates_disjoint : ∀ α, Disjoint intermediates (corePartition α)
  /-- Every species belongs to either `intermediates` or some core partition `S_α`. -/
  species_cover : ∀ s : S, s ∈ intermediates ∨ ∃ α, s ∈ corePartition α
  /-- Intermediates occur only as singleton complexes. -/
  isIntermediate : N.IsIntermediateSet intermediates
  /-- Every complex has at most one copy from each core partition. -/
  complex_atMostOne_per_partition : ∀ y ∈ N.complexes, ∀ α, ∑ s ∈ corePartition α, y s ≤ 1
  /-- Partition signature of each intermediate `h ∈ S₀` (for an enzyme–substrate intermediate
  `ES`, `sig ES α = 1` on the enzyme and substrate partitions and `0` elsewhere). -/
  intermediateSig : S → Fin numPartitions → ℕ
  /-- Every reaction conserves the extended mass of every core partition `α`. -/
  reaction_conserves_partition : ∀ (r : N.R) (α : Fin numPartitions),
    (∑ s ∈ corePartition α, (N.reaction r).target s) +
      (∑ h ∈ intermediates, intermediateSig h α * (N.reaction r).target h) =
    (∑ s ∈ corePartition α, (N.reaction r).source s) +
      (∑ h ∈ intermediates, intermediateSig h α * (N.reaction r).source h)

namespace MESSISystem

variable {N : Network S}

/-- The **partition conservation weight** associated to core partition `α`:
weight `1` on core species `s ∈ corePartition α`, weight `intermediateSig h α` on intermediates
`h ∈ intermediates`, and `0` elsewhere. -/
def partitionWeight (M : N.MESSISystem) (α : Fin M.numPartitions) (s : S) : ℝ :=
  if s ∈ M.corePartition α then 1
  else if s ∈ M.intermediates then (M.intermediateSig s α : ℝ)
  else 0

/-- Every partition weight is entrywise nonnegative. -/
theorem partitionWeight_nonneg (M : N.MESSISystem) (α : Fin M.numPartitions) (s : S) :
    0 ≤ M.partitionWeight α s := by
  unfold partitionWeight
  split_ifs
  · exact zero_le_one
  · exact Nat.cast_nonneg _
  · exact le_refl 0

/-- **Every core partition of a MESSI system induces a conservation law** in
`N.conservationLawSpace`. -/
theorem partitionWeight_mem_conservationLawSpace (M : N.MESSISystem) (α : Fin M.numPartitions) :
    M.partitionWeight α ∈ N.conservationLawSpace := by
  rw [mem_conservationLawSpace_iff]
  have hrxn : ∀ r : N.R, ∑ s : S, M.partitionWeight α s * N.reactionVector r s = 0 := by
    intro r
    have hsum_eval : ∀ y : Complex S,
        ∑ s : S, M.partitionWeight α s * (y s : ℝ) =
          (∑ s ∈ M.corePartition α, (y s : ℝ)) +
            ∑ h ∈ M.intermediates, (M.intermediateSig h α : ℝ) * (y h : ℝ) := by
      intro y
      have hdisj : Disjoint (M.corePartition α) M.intermediates :=
        (M.intermediates_disjoint α).symm
      have hsplit : ∑ s : S, M.partitionWeight α s * (y s : ℝ) =
          ∑ s ∈ M.corePartition α ∪ M.intermediates, M.partitionWeight α s * (y s : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
        have h1 : s ∉ M.corePartition α := fun h => hs (Finset.mem_union_left _ h)
        have h2 : s ∉ M.intermediates := fun h => hs (Finset.mem_union_right _ h)
        simp [partitionWeight, h1, h2]
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        simp [partitionWeight, hs]
      · refine Finset.sum_congr rfl fun h hh => ?_
        have hnot : h ∉ M.corePartition α := Finset.disjoint_right.mp hdisj hh
        simp [partitionWeight, hnot, hh]
    have hcon : (((∑ s ∈ M.corePartition α, (N.reaction r).target s) +
        (∑ h ∈ M.intermediates, M.intermediateSig h α * (N.reaction r).target h) : ℕ) : ℝ) =
        (((∑ s ∈ M.corePartition α, (N.reaction r).source s) +
        (∑ h ∈ M.intermediates, M.intermediateSig h α * (N.reaction r).source h) : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) (M.reaction_conserves_partition r α)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hcon
    have hdiff : ∑ s : S, M.partitionWeight α s * N.reactionVector r s =
        (∑ s : S, M.partitionWeight α s * ((N.reaction r).target s : ℝ)) -
          (∑ s : S, M.partitionWeight α s * ((N.reaction r).source s : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [reactionVector, mul_sub]
    rw [hdiff, hsum_eval, hsum_eval, hcon, sub_self]
  intro v hv
  refine Submodule.span_induction (p := fun w _ => ∑ s : S, M.partitionWeight α s * w s = 0)
    ?_ ?_ ?_ ?_ hv
  · rintro w ⟨r, rfl⟩; exact hrxn r
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  · intro c x _ hx
    have : ∑ s : S, M.partitionWeight α s * (c * x s) =
        c * ∑ s : S, M.partitionWeight α s * x s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, this, hx, mul_zero]

/-- The **total partition weight** `∑ α, M.partitionWeight α`. -/
def totalWeight (M : N.MESSISystem) (s : S) : ℝ :=
  ∑ α : Fin M.numPartitions, M.partitionWeight α s

/-- The total partition weight is a conservation law of `N`. -/
theorem totalWeight_mem_conservationLawSpace (M : N.MESSISystem) :
    M.totalWeight ∈ N.conservationLawSpace := by
  have hsum : M.totalWeight = ∑ α : Fin M.numPartitions, M.partitionWeight α := by
    funext s; simp [totalWeight, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun α _ => M.partitionWeight_mem_conservationLawSpace α

/-- **Conservativity of MESSI systems**: if every intermediate has at least one nonzero
partition signature, then `M.totalWeight` is strictly positive on every species, so `N` has a
strictly positive conservation law. -/
theorem totalWeight_pos (M : N.MESSISystem)
    (hsig : ∀ h ∈ M.intermediates, ∃ α, 0 < M.intermediateSig h α) (s : S) :
    0 < M.totalWeight s := by
  unfold totalWeight
  rcases M.species_cover s with hs_int | ⟨α₀, hs_core⟩
  · obtain ⟨α₀, hpos⟩ := hsig s hs_int
    have hnot : s ∉ M.corePartition α₀ := Finset.disjoint_left.mp (M.intermediates_disjoint α₀) hs_int
    have hterm : 0 < M.partitionWeight α₀ s := by
      simp only [partitionWeight, hnot, ↓reduceIte, hs_int]
      exact_mod_cast hpos
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun α _ => M.partitionWeight_nonneg α s) (Finset.mem_univ α₀))
  · have hterm : 0 < M.partitionWeight α₀ s := by
      simp [partitionWeight, hs_core]
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun α _ => M.partitionWeight_nonneg α s) (Finset.mem_univ α₀))

/-- **Linear independence of partition conservation laws**: because the `m` core partitions are
nonempty and pairwise disjoint (and disjoint from intermediates), the `m` partition weights
`M.partitionWeight α` are linearly independent over `ℝ`. -/
theorem partitionWeight_linearIndependent (M : N.MESSISystem) :
    LinearIndependent ℝ M.partitionWeight := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α₀
  obtain ⟨s₀, hs₀⟩ := M.corePartition_nonempty α₀
  have hnot_int : s₀ ∉ M.intermediates :=
    Finset.disjoint_right.mp (M.intermediates_disjoint α₀) hs₀
  have heval := congrFun hc s₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hterm : ∀ α : Fin M.numPartitions,
      c α * M.partitionWeight α s₀ = if α = α₀ then c α₀ else 0 := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      simp [partitionWeight, hs₀]
    · have hnot : s₀ ∉ M.corePartition α :=
        Finset.disjoint_right.mp (M.corePartition_disjoint α α₀ hα) hs₀
      simp [partitionWeight, hnot, hnot_int, hα]
  simp_rw [hterm] at heval
  simpa using heval

/-- **Conservation-law dimension lower bound for MESSI systems**: a MESSI system with `m` core
partitions has at least `m` linearly independent conservation laws. -/
theorem numPartitions_le_finrank_conservationLawSpace (M : N.MESSISystem) :
    M.numPartitions ≤ Module.finrank ℝ N.conservationLawSpace := by
  have hsub : Submodule.span ℝ (Set.range M.partitionWeight) ≤ N.conservationLawSpace := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact M.partitionWeight_mem_conservationLawSpace α
  calc M.numPartitions = Fintype.card (Fin M.numPartitions) := (Fintype.card_fin _).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range M.partitionWeight)) :=
          (finrank_span_eq_card M.partitionWeight_linearIndependent).symm
    _ ≤ Module.finrank ℝ N.conservationLawSpace := Submodule.finrank_mono hsub

/-- **Linearity of intermediate monomials in a MESSI system**: for any reaction whose source
contains an intermediate `h ∈ intermediates`, the source complex is `singletonComplex h`, so
its mass-action monomial is simply `x h` (linear in the intermediate concentration). -/
theorem intermediate_source_monomial_eq_coord (M : N.MESSISystem) {r : N.R} {h : S}
    (hh : h ∈ M.intermediates) (hsrc : (N.reaction r).source h ≠ 0) (x : Concentration S) :
    (N.reaction r).source.massActionMonomial x = x h := by
  have hsing : (N.reaction r).source = singletonComplex h :=
    M.isIntermediate.2 _ (N.source_mem_complexes r) h hh hsrc
  rw [hsing]
  unfold Complex.massActionMonomial singletonComplex
  rw [Finset.prod_eq_single h]
  · simp
  · intro s _ hs; simp [hs]
  · intro hmem; exact absurd (Finset.mem_univ h) hmem

end MESSISystem

end Network

/-! ## Part 3: Worked MESSI Example — Enzymatic Phosphorylation Futile Cycle -/

namespace Examples.MESSIFutileCycle

open Network

/-- Six species of the 1-site phosphorylation futile cycle, encoded as `Fin 6`:
`0 = E` (kinase), `1 = F` (phosphatase), `2 = S₀` (unphosphorylated substrate),
`3 = S₁` (phosphorylated substrate), `4 = ES` (kinase-substrate intermediate),
`5 = FS` (phosphatase-substrate intermediate). -/
abbrev Sp := Fin 6

def cE_S0 : Complex Sp := fun i => if i = 0 ∨ i = 2 then 1 else 0
def cE_S1 : Complex Sp := fun i => if i = 0 ∨ i = 3 then 1 else 0
def cF_S1 : Complex Sp := fun i => if i = 1 ∨ i = 3 then 1 else 0
def cF_S0 : Complex Sp := fun i => if i = 1 ∨ i = 2 then 1 else 0
def cES : Complex Sp := singletonComplex (4 : Sp)
def cFS : Complex Sp := singletonComplex (5 : Sp)

/-- Six reactions:
`0`: `E + S₀ → ES`, `1`: `ES → E + S₀`, `2`: `ES → E + S₁`,
`3`: `F + S₁ → FS`, `4`: `FS → F + S₁`, `5`: `FS → F + S₀`. -/
def N : Network Sp where
  R := Fin 6
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => { source := cE_S0, target := cES }
    | 1 => { source := cES, target := cE_S0 }
    | 2 => { source := cES, target := cE_S1 }
    | 3 => { source := cF_S1, target := cFS }
    | 4 => { source := cFS, target := cF_S1 }
    | 5 => { source := cFS, target := cF_S0 }

/-- The 1-site phosphorylation futile cycle is a genuine partitioned **MESSI system** with
`3` core partitions (`{E}`, `{F}`, `{S₀, S₁}`) and `2` intermediates (`{ES, FS}`). -/
def messi : N.MESSISystem where
  numPartitions := 3
  intermediates := {4, 5}
  corePartition
    | 0 => {0}
    | 1 => {1}
    | 2 => {2, 3}
  corePartition_nonempty α := by fin_cases α <;> simp
  corePartition_disjoint α β hab := by
    fin_cases α <;> fin_cases β <;> simp_all
  intermediates_disjoint α := by fin_cases α <;> simp
  species_cover s := by
    fin_cases s
    · right; exact ⟨0, by simp⟩
    · right; exact ⟨1, by simp⟩
    · right; exact ⟨2, by simp⟩
    · right; exact ⟨2, by simp⟩
    · left; simp
    · left; simp
  isIntermediate := by
    constructor
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact N.target_mem_complexes (0 : Fin 6)
      · exact N.target_mem_complexes (3 : Fin 6)
    · intro y hy h hh hyh
      simp only [Network.complexes, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · fin_cases r <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hh <;>
          rcases hh with rfl | rfl <;>
          simp_all [N, cE_S0, cF_S1, cES, cFS, singletonComplex]
      · fin_cases r <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hh <;>
          rcases hh with rfl | rfl <;>
          simp_all [N, cE_S0, cE_S1, cF_S1, cF_S0, cES, cFS, singletonComplex]
  complex_atMostOne_per_partition y hy α := by
    simp only [Network.complexes, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · fin_cases r <;> fin_cases α <;> decide
    · fin_cases r <;> fin_cases α <;> decide
  intermediateSig s α :=
    if s = 4 then (if α = 0 ∨ α = 2 then 1 else 0)
    else if s = 5 then (if α = 1 ∨ α = 2 then 1 else 0)
    else 0
  reaction_conserves_partition r α := by
    fin_cases r <;> fin_cases α <;> decide

/-- The futile cycle has a strictly positive conservation law (`E + F + S₀ + S₁ + 2 ES + 2 FS`)
derived automatically from its MESSI partition structure. -/
theorem totalWeight_pos (s : Sp) : 0 < messi.totalWeight s := by
  refine messi.totalWeight_pos ?_ s
  intro h hh
  simp only [messi, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact ⟨(0 : Fin 3), by decide⟩
  · exact ⟨(1 : Fin 3), by decide⟩

/-- The futile cycle is NOT a `SingletonSource` network (reaction 0 has bimolecular source
`E + S₀`), confirming that `MESSISystem` strictly generalizes `SingletonSource`. -/
theorem not_singletonSource : ¬ N.SingletonSource := by
  intro h
  obtain ⟨s, hs⟩ := h (0 : Fin 6)
  have h0 : (N.reaction (0 : Fin 6)).source 0 = 1 := by decide
  have h2 : (N.reaction (0 : Fin 6)).source 2 = 1 := by decide
  by_cases hs0 : s = 0
  · subst hs0
    have := hs.2 (2 : Sp) (by decide)
    omega
  · have := hs.2 (0 : Sp) (Ne.symm hs0)
    omega

private lemma mon_cE_S0 (x : Concentration Sp) : cE_S0.massActionMonomial x = x 0 * x 2 := by
  simp [Complex.massActionMonomial, cE_S0, Fin.prod_univ_six]

private lemma mon_cF_S1 (x : Concentration Sp) : cF_S1.massActionMonomial x = x 1 * x 3 := by
  simp [Complex.massActionMonomial, cF_S1, Fin.prod_univ_six]

private lemma mon_cES (x : Concentration Sp) : cES.massActionMonomial x = x 4 := by
  simp [Complex.massActionMonomial, cES, singletonComplex]

private lemma mon_cFS (x : Concentration Sp) : cFS.massActionMonomial x = x 5 := by
  simp [Complex.massActionMonomial, cFS, singletonComplex]

private lemma vf_eval (κ : RateConstants N) (x : Concentration Sp) :
    let k : Fin 6 → ℝ := κ.k
    N.massActionVectorField κ x 0 =
        -(k 0 * (x 0 * x 2)) + k 1 * x 4 + k 2 * x 4 ∧
    N.massActionVectorField κ x 1 =
        -(k 3 * (x 1 * x 3)) + k 4 * x 5 + k 5 * x 5 ∧
    N.massActionVectorField κ x 2 =
        -(k 0 * (x 0 * x 2)) + k 1 * x 4 + k 5 * x 5 ∧
    N.massActionVectorField κ x 3 =
        k 2 * x 4 - k 3 * (x 1 * x 3) + k 4 * x 5 ∧
    N.massActionVectorField κ x 4 =
        k 0 * (x 0 * x 2) - k 1 * x 4 - k 2 * x 4 ∧
    N.massActionVectorField κ x 5 =
        k 3 * (x 1 * x 3) - k 4 * x 5 - k 5 * x 5 := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Network.massActionVectorField_apply]
    change ∑ r : Fin 6, k r * (N.reaction r).source.massActionMonomial x *
      (((N.reaction r).target _ : ℝ) - ((N.reaction r).source _ : ℝ)) = _
    rw [Fin.sum_univ_six]
    simp only [N, mon_cE_S0, mon_cF_S1, mon_cES, mon_cFS]
    simp [cE_S0, cE_S1, cF_S1, cF_S0, cES, cFS, singletonComplex, sub_eq_add_neg]

/-- **The enzymatic phosphorylation futile cycle has toric steady states** for every positive
rate vector `κ`: its positive steady states are cut out by the three binomial equations
`ES = (k₀ / (k₁ + k₂)) E S₀`, `FS = (k₃ / (k₄ + k₅)) F S₁`, and `ES = (k₅ / k₂) FS`. -/
theorem hasToricSteadyStates (κ : RateConstants N) : N.HasToricSteadyStates κ := by
  let k : Fin 6 → ℝ := κ.k
  let a : Fin 3 → Complex Sp := fun i => match i with
    | 0 => cES
    | 1 => cFS
    | 2 => cES
  let b : Fin 3 → Complex Sp := fun i => match i with
    | 0 => cE_S0
    | 1 => cF_S1
    | 2 => cFS
  let c : Fin 3 → ℝ := fun i => match i with
    | 0 => k 0 / (k 1 + k 2)
    | 1 => k 3 / (k 4 + k 5)
    | 2 => k 5 / k 2
  have hk : ∀ r : Fin 6, (0 : ℝ) < k r := fun r => κ.positive r
  have hc : ∀ i : Fin 3, 0 < c i := by
    intro i
    fin_cases i
    · exact div_pos (hk 0) (add_pos (hk 1) (hk 2))
    · exact div_pos (hk 3) (add_pos (hk 4) (hk 5))
    · exact div_pos (hk 5) (hk 2)
  refine ⟨3, a, b, c, hc, fun x _ => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := vf_eval κ x
  have h12 : k 1 + k 2 ≠ 0 := ne_of_gt (add_pos (hk 1) (hk 2))
  have h45 : k 4 + k 5 ≠ 0 := ne_of_gt (add_pos (hk 4) (hk 5))
  have hk2 : k 2 ≠ 0 := ne_of_gt (hk 2)
  constructor
  · intro hss i
    have hv : ∀ s : Sp, N.massActionVectorField κ x s = 0 :=
      (N.isMassActionSteadyState_iff κ x).mp hss
    have hv2 := hv 2; rw [h2] at hv2
    have hv4 := hv 4; rw [h4] at hv4
    have hv5 := hv 5; rw [h5] at hv5
    fin_cases i
    · simp only [a, b, c, mon_cES, mon_cE_S0]
      rw [div_mul_eq_mul_div, eq_div_iff h12]
      linarith
    · simp only [a, b, c, mon_cFS, mon_cF_S1]
      rw [div_mul_eq_mul_div, eq_div_iff h45]
      linarith
    · simp only [a, b, c, mon_cES, mon_cFS]
      rw [div_mul_eq_mul_div, eq_div_iff hk2]
      linarith
  · intro hbin
    have hb0 : x 4 = k 0 / (k 1 + k 2) * (x 0 * x 2) := by
      simpa [a, b, c, mon_cES, mon_cE_S0] using hbin 0
    have hb1 : x 5 = k 3 / (k 4 + k 5) * (x 1 * x 3) := by
      simpa [a, b, c, mon_cFS, mon_cF_S1] using hbin 1
    have hb2 : x 4 = k 5 / k 2 * x 5 := by
      simpa [a, b, c, mon_cES, mon_cFS] using hbin 2
    have heq0 : x 4 * (k 1 + k 2) = k 0 * (x 0 * x 2) := by
      rw [hb0, div_mul_eq_mul_div, div_mul_cancel₀ _ h12]
    have heq1 : x 5 * (k 4 + k 5) = k 3 * (x 1 * x 3) := by
      rw [hb1, div_mul_eq_mul_div, div_mul_cancel₀ _ h45]
    have heq2 : x 4 * k 2 = k 5 * x 5 := by
      rw [hb2, div_mul_eq_mul_div, div_mul_cancel₀ _ hk2]
    unfold Network.IsMassActionSteadyState IsSteadyState
    intro s
    fin_cases s <;> dsimp
    · change N.massActionVectorField κ x 0 = 0; rw [h0]; linarith
    · change N.massActionVectorField κ x 1 = 0; rw [h1]; linarith
    · change N.massActionVectorField κ x 2 = 0; rw [h2]; linarith
    · change N.massActionVectorField κ x 3 = 0; rw [h3]; linarith
    · change N.massActionVectorField κ x 4 = 0; rw [h4]; linarith
    · change N.massActionVectorField κ x 5 = 0; rw [h5]; linarith

/-- The futile cycle has a strictly positive steady state for every positive rate vector `κ`. -/
theorem exists_positiveSteadyState (κ : RateConstants N) :
    ∃ x : Concentration Sp, x.Positive ∧ N.IsMassActionSteadyState κ x := by
  let k : Fin 6 → ℝ := κ.k
  have hk : ∀ r : Fin 6, (0 : ℝ) < k r := fun r => κ.positive r
  set es : ℝ := k 0 / (k 1 + k 2)
  set fs : ℝ := (k 2 / k 5) * es
  set s1 : ℝ := ((k 4 + k 5) / k 3) * fs
  have hes : 0 < es := div_pos (hk 0) (add_pos (hk 1) (hk 2))
  have hfs : 0 < fs := mul_pos (div_pos (hk 2) (hk 5)) hes
  have hs1 : 0 < s1 := mul_pos (div_pos (add_pos (hk 4) (hk 5)) (hk 3)) hfs
  let x : Concentration Sp := fun i => match i with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => s1
    | 4 => es
    | 5 => fs
  have hx_pos : x.Positive := by
    intro s
    fin_cases s <;> dsimp [x]
    · exact zero_lt_one
    · exact zero_lt_one
    · exact zero_lt_one
    · exact hs1
    · exact hes
    · exact hfs
  refine ⟨x, hx_pos, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := vf_eval κ x
  have h12 : k 1 + k 2 ≠ 0 := ne_of_gt (add_pos (hk 1) (hk 2))
  have hk3 : k 3 ≠ 0 := ne_of_gt (hk 3)
  have hk5 : k 5 ≠ 0 := ne_of_gt (hk 5)
  have heq0 : k 0 = (k 1 + k 2) * es := by
    simp only [es]; rw [mul_div_cancel₀ _ h12]
  have heq2 : k 2 * es = k 5 * fs := by
    simp only [fs]; field_simp [hk5]
  have heq1 : k 3 * s1 = (k 4 + k 5) * fs := by
    simp only [s1]; field_simp [hk3]
  unfold Network.IsMassActionSteadyState IsSteadyState
  intro s
  fin_cases s <;> dsimp
  · change N.massActionVectorField κ x 0 = 0; rw [h0]; dsimp [x]; linarith
  · change N.massActionVectorField κ x 1 = 0; rw [h1]; dsimp [x]; linarith
  · change N.massActionVectorField κ x 2 = 0; rw [h2]; dsimp [x]; linarith
  · change N.massActionVectorField κ x 3 = 0; rw [h3]; dsimp [x]; linarith
  · change N.massActionVectorField κ x 4 = 0; rw [h4]; dsimp [x]; linarith
  · change N.massActionVectorField κ x 5 = 0; rw [h5]; dsimp [x]; linarith

/-- **Injective rational (Laurent-monomial) parametrization of the futile cycle's positive
steady states** for every positive rate vector `κ`. -/
theorem exists_rationalParametrization (κ : RateConstants N) :
    ∃ (xstar : Concentration Sp) (d : ℕ) (B : Fin d → Sp → ℤ),
      xstar.Positive ∧
      Set.InjOn (laurentParametrization xstar B) {t : Fin d → ℝ | ∀ j, 0 < t j} ∧
      {x : Concentration Sp | x.Positive ∧ N.IsMassActionSteadyState κ x} =
        laurentParametrization xstar B '' {t : Fin d → ℝ | ∀ j, 0 < t j} := by
  obtain ⟨xstar, hxs_pos, hxs_ss⟩ := exists_positiveSteadyState κ
  obtain ⟨d, B, hinj, himg⟩ :=
    N.toric_exists_rationalParametrization κ (hasToricSteadyStates κ) hxs_pos hxs_ss
  exact ⟨xstar, d, B, hxs_pos, hinj, himg⟩

end Examples.MESSIFutileCycle

end CRNT
