import CRNT.Analysis.AnalyticBrouwerDegree
import CRNT.Multistationarity.DegreeExistence
import CRNT.Multistationarity.TotalDegreeGeneral
import CRNT.Multistationarity.FluxConeParameterRegion
import CRNT.Geometry.ConservativeCompatibility

/-!
# Higher-Rank Dissipative Brouwer Degree, Odd Parity, and Flux-Cone Parameter Regions

This module applies Heinz's (1959) analytic Brouwer degree (`CRNT.Analysis.AnalyticBrouwerDegree`)
to close field-map leaves **M9**, **S19**, and **M13** unconditionally in **arbitrary
stoichiometric rank `s : ℕ`** (including general non-triangular `s ≥ 2` networks):

1. **General arbitrary-dimension dissipative degree & parity (`M9`, `S19`)**:
   * `CRNT.AnalyticDegree.localDegreeOn_dissipative_eq_neg_one_pow`: any `C²` map on a bounded
     open domain `Ω ⊆ Fin n → ℝ` admitting an inward radial homotopy to `x₀ - x` (`x₀ ∈ Ω`) and
     regular zeros has `localDegreeOn f 0 Ω hfin = (-1 : ℤ) ^ n`.
   * `CRNT.AnalyticDegree.dissipative_card_zeros_odd`: the zero count in `Ω` is unconditionally odd.
   * `CRNT.AnalyticDegree.dissipative_exists_two_zeros_of_opposite_det_sign`: a single zero with
     `(-1)^n * det(Df x₀) < 0` forces a second distinct zero **without** assuming global regularity.
   * `CRNT.AnalyticDegree.dissipative_three_zeros_of_opposite_det_sign`: under regularity, a single
     zero with `(-1)^n * det(Df x₀) < 0` forces **at least 3 distinct zeros** in `Ω`.
   * `CRNT.AnalyticDegree.dissipative_unique_zero_of_same_det_sign`: if every zero in `Ω` has
     `0 < (-1)^n * det(Df x)`, there is a **unique** zero in `Ω`.

2. **Arbitrary-rank mass-action CRNs (`M9`, `S19`)**:
   * **Compact nonnegative classes (including all conservative CRNs)** with no boundary steady
     states: the straight-line homotopy `(1 - t) • (-y) + t • steadyStateMap κ x₀ y` is
     automatically zero-free on `[0, 1] × frontier (positiveClassRegion x₀)` (because on any
     coordinate face `x_s = 0`, mass-action kinetics satisfies `F_κ(x)_s ≥ 0` while `x₀_s > 0`!).
     Hence unconditionally:
     - `compactClass_analyticDegree_eq_neg_one_pow` (`= (-1)^s`),
     - `compactClass_positiveClassDegree_eq_neg_one_pow` & `compactClass_nonnegativeClassDegree_eq_neg_one_pow`,
     - `compactClass_card_positiveSteadyStates_odd`,
     - `compactClass_three_positiveSteadyStates_of_opposite_det_sign`,
     - `compactClass_unique_positiveSteadyState_of_same_det_sign`,
     - `conservative_nonnegativeClassDegree_eq_neg_one_pow` & `conservative_card_positiveSteadyStates_odd`.
   * **Box-dissipative (open / non-conservative) CRNs** with upper box boundary `U > x₀`:
     - `boxDissipative_analyticDegree_eq_neg_one_pow`,
     - `boxDissipative_localDegreeOn_eq_neg_one_pow`,
     - `boxDissipative_card_zeros_odd`,
     - `boxDissipative_three_positiveSteadyStates_of_opposite_det_sign`,
     - `boxDissipative_unique_positiveSteadyState_of_same_det_sign`.

3. **Higher-rank Conradi–Feliu–Mincheva–Wiuf (2017) flux-cone parameter regions (`M13`)**:
   * `higherRank_compactClass_fluxCone_three_positiveSteadyStates`,
     `higherRank_compactClass_fluxCone_ray_three_positiveSteadyStates`,
     `higherRank_boxDissipative_fluxCone_three_positiveSteadyStates`,
     `higherRank_boxDissipative_fluxCone_ray_three_positiveSteadyStates`,
     and uniqueness counterparts.

4. **Concrete non-triangular 2D coupled bistable mass-action CRN** (`NonTriangular2DExample`):
   8-reaction 2-species open mutual-activation CRN with strictly nonzero off-diagonal Jacobian
   entries `J_{01} = 10`, `J_{10} = 10` at `(1, 1)`, proved unconditionally to have
   `analyticDegree = +1`, `localDegreeOn = +1`, odd zero count, and at least 3 distinct positive
   steady states.
-/

open scoped BigOperators ContDiff Topology Matrix Classical
open Set Filter MeasureTheory Metric

namespace CRNT

/-! ## Part 1: Arbitrary-dimension smooth dissipative degree, parity, and counting -/

namespace AnalyticDegree

variable {n : ℕ}

/-- **Integer local degree equals `(-1)^n`** for any regular `C²` dissipative map on a bounded
open domain `Ω ⊆ Fin n → ℝ`. -/
theorem localDegreeOn_dissipative_eq_neg_one_pow
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • (x₀ - x) + t • f x ≠ 0)
    (hreg : ∀ x ∈ Ω, f x = 0 → (jacMatrix f x).det ≠ 0) :
    let hy_bd : ∀ x ∈ frontier Ω, f x ≠ 0 := fun x hx => by
      have h := hray 1 (Set.right_mem_Icc.mpr zero_le_one) x hx
      simpa using h
    localDegreeOn f 0 Ω (regular_preimage_finite hΩ_open hΩ_bdd hf hy_bd hreg) = (-1 : ℤ) ^ n := by
  intro hy_bd
  have hdeg_real := analyticDegree_eq_neg_one_pow_of_homotopy_to_inward hΩ_open hΩ_bdd hx₀ hf hray
  have hcoinc := analyticDegree_eq_localDegreeOn hΩ_open hΩ_bdd hf hy_bd hreg
  have heq : (localDegreeOn f 0 Ω (regular_preimage_finite hΩ_open hΩ_bdd hf hy_bd hreg) : ℝ) =
      ((-1 : ℤ) ^ n : ℝ) := by
    rw [← hcoinc, hdeg_real]
    simp
  exact_mod_cast heq

/-- Every finite sum of `±1` signs equals `card - 2 * negCount` and has the same parity as `card`. -/
lemma odd_card_of_localDegreeOn_eq_neg_one_pow
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)}
    {hfin : (f ⁻¹' {0} ∩ Ω).Finite}
    (hreg : ∀ x ∈ Ω, f x = 0 → (jacMatrix f x).det ≠ 0)
    (hdeg : localDegreeOn f 0 Ω hfin = (-1 : ℤ) ^ n) :
    Odd hfin.toFinset.card := by
  have heach : ∀ x ∈ hfin.toFinset,
      ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ) = 1 ∨
      ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ) = -1 := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 := by
      rw [← jacMatrix_det_eq_fderiv_det]
      exact hreg x hx.2 hx.1
    exact regularDegree_summand_eq_one_or_neg_one f hdet
  -- Each summand is congruent to `1 (mod 2)`
  have hmod : Even ((hfin.toFinset.card : ℤ) - localDegreeOn f 0 Ω hfin) := by
    unfold localDegreeOn
    have hcard : (hfin.toFinset.card : ℤ) = ∑ _x ∈ hfin.toFinset, (1 : ℤ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    have hterm_even : ∀ x ∈ hfin.toFinset,
        Even ((1 : ℤ) - ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)) := by
      intro x hx
      rcases heach x hx with h1 | hm1
      · rw [h1]; exact ⟨0, by norm_num⟩
      · rw [hm1]; exact ⟨1, by norm_num⟩
    have hsum_even : ∀ s : Finset (Fin n → ℝ),
        (∀ x ∈ s, Even ((1 : ℤ) -
          ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ))) →
        Even (∑ x ∈ s, ((1 : ℤ) -
          ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ))) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
    exact hsum_even hfin.toFinset hterm_even
  rcases hmod with ⟨k, hk⟩
  have hdeg_odd : Odd ((-1 : ℤ) ^ n) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨0, ?_⟩
      rw [show m + m = 2 * m by omega, pow_mul]
      norm_num
    · refine ⟨-1, ?_⟩
      rw [pow_succ, pow_mul]
      norm_num
  rcases hdeg_odd with ⟨j, hj⟩
  have hcard_int : (hfin.toFinset.card : ℤ) = 2 * (j + k) + 1 := by
    rw [hdeg] at hk
    linarith
  have hjk_nonneg : 0 ≤ j + k := by omega
  refine ⟨(j + k).toNat, ?_⟩
  omega

/-- **Unconditional Higher-Rank Odd Parity**: any regular `C²` dissipative map on a bounded open
domain `Ω ⊆ Fin n → ℝ` has an **odd** number of zeros in `Ω`. -/
theorem dissipative_card_zeros_odd
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • (x₀ - x) + t • f x ≠ 0)
    (hreg : ∀ x ∈ Ω, f x = 0 → (jacMatrix f x).det ≠ 0) :
    let hy_bd : ∀ x ∈ frontier Ω, f x ≠ 0 := fun x hx => by
      have h := hray 1 (Set.right_mem_Icc.mpr zero_le_one) x hx
      simpa using h
    Odd (regular_preimage_finite hΩ_open hΩ_bdd hf hy_bd hreg).toFinset.card := by
  intro hy_bd
  exact odd_card_of_localDegreeOn_eq_neg_one_pow hreg
    (localDegreeOn_dissipative_eq_neg_one_pow hΩ_open hΩ_bdd hx₀ hf hray hreg)

/-- **Two-zero theorem WITHOUT global regularity**: if `analyticDegree f Ω 0 = (-1)^n` and one
zero `z₀ ∈ Ω` has `(-1)^n * det(Df z₀) < 0`, then there is a second distinct zero `z₁ ∈ Ω`
(even without knowing whether other zeros are regular!). -/
theorem exists_other_zero_of_analyticDegree_eq_neg_one_pow_of_opposite_det
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    (hy_bd : ∀ x ∈ frontier Ω, f x ≠ 0)
    (hdeg : analyticDegree f Ω 0 = (-1 : ℝ) ^ n)
    {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ Ω) (hfz₀ : f z₀ = 0)
    (hopp : (-1 : ℝ) ^ n * (jacMatrix f z₀).det < 0) :
    ∃ z₁ ∈ Ω, f z₁ = 0 ∧ z₁ ≠ z₀ := by
  by_contra hno
  push Not at hno
  -- If `z₀` is the only zero in `Ω`, then all zeros in `Ω` are regular!
  have hdet0_ne : (jacMatrix f z₀).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hopp; exact lt_irrefl 0 hopp
  have hreg : ∀ x ∈ Ω, f x = 0 → (jacMatrix f x).det ≠ 0 := by
    intro x hx hfx
    have hxeq : x = z₀ := hno x hx hfx
    rwa [hxeq]
  have hcoinc := analyticDegree_eq_localDegreeOn hΩ_open hΩ_bdd hf hy_bd hreg
  have hfin := regular_preimage_finite hΩ_open hΩ_bdd hf hy_bd hreg
  have hfinset : hfin.toFinset = {z₀} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hfx, hxΩ⟩; exact hno x hxΩ hfx
    · rintro rfl; exact ⟨hfz₀, hz₀⟩
  have hloc : (localDegreeOn f 0 Ω hfin : ℝ) =
      ((SignType.sign (jacMatrix f z₀).det : SignType) : ℝ) := by
    unfold localDegreeOn
    rw [hfinset, Finset.sum_singleton, jacMatrix_det_eq_fderiv_det]
    cases SignType.sign (LinearMap.det (fderiv ℝ f z₀).toLinearMap) <;> simp
  have hsgn_opp : ((SignType.sign (jacMatrix f z₀).det : SignType) : ℝ) = -((-1 : ℝ) ^ n) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      rw [hp, one_mul] at hopp
      rw [hp, sign_neg hopp]; norm_num
    · have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hp] at hopp ⊢
      have hpos : 0 < (jacMatrix f z₀).det := by linarith
      rw [sign_pos hpos]; norm_num
  have hcontra : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ n) :=
    calc (-1 : ℝ) ^ n = analyticDegree f Ω 0 := hdeg.symm
      _ = (localDegreeOn f 0 Ω hfin : ℝ) := hcoinc
      _ = ((SignType.sign (jacMatrix f z₀).det : SignType) : ℝ) := hloc
      _ = -((-1 : ℝ) ^ n) := hsgn_opp
  have hne0 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact hne0 (by linarith)

/-- **Three-zero theorem under regularity**: if `localDegreeOn f 0 Ω hfin = (-1)^n`, every zero
in `Ω` is regular, and some zero `z₀ ∈ Ω` has `(-1)^n * det(Df z₀) < 0`, then `Ω` contains
**at least 3 distinct zeros** of `f`. -/
theorem three_zeros_of_localDegreeOn_eq_neg_one_pow
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)}
    {hfin : (f ⁻¹' {0} ∩ Ω).Finite}
    (hreg : ∀ x ∈ Ω, f x = 0 → (jacMatrix f x).det ≠ 0)
    (hdeg : localDegreeOn f 0 Ω hfin = (-1 : ℤ) ^ n)
    {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ Ω) (hfz₀ : f z₀ = 0)
    (hopp : (-1 : ℝ) ^ n * (jacMatrix f z₀).det < 0) :
    3 ≤ hfin.toFinset.card ∧
      ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ = 0 ∧ f z₂ = 0 ∧ z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ := by
  have hz₀_mem : z₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨hfz₀, hz₀⟩
  have hsgn0 : ((SignType.sign (LinearMap.det (fderiv ℝ f z₀).toLinearMap) : SignType) : ℤ) =
      -((-1 : ℤ) ^ n) := by
    rw [← jacMatrix_det_eq_fderiv_det]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpR : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      have hpZ : (-1 : ℤ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      rw [hpR, one_mul] at hopp
      rw [hpZ, sign_neg hopp]; rfl
    · have hpR : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hpZ : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpR] at hopp
      have hpos : 0 < (jacMatrix f z₀).det := by linarith
      rw [hpZ, sign_pos hpos]; rfl
  -- Sum over `hfin.toFinset.erase z₀` equals `2 * (-1)^n`
  let rest := hfin.toFinset.erase z₀
  have hrest_sum : (∑ x ∈ rest,
      ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)) =
      2 * (-1 : ℤ) ^ n := by
    have hsplit := Finset.add_sum_erase hfin.toFinset
      (fun x => ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ))
      hz₀_mem
    have hloc : (∑ x ∈ hfin.toFinset,
        ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)) =
        (-1 : ℤ) ^ n := hdeg
    rw [hloc, hsgn0] at hsplit
    linarith
  -- Each summand has absolute value `≤ 1`, so `|∑_{rest}| ≤ rest.card`, giving `2 ≤ rest.card`
  have habs_le : |∑ x ∈ rest,
      ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)| ≤
      (rest.card : ℤ) := by
    calc |∑ x ∈ rest,
            ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)|
        ≤ ∑ x ∈ rest,
            |((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ rest, (1 : ℤ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          cases SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) <;> decide
      _ = (rest.card : ℤ) := by simp
  have habs_two : |2 * (-1 : ℤ) ^ n| = 2 := by
    rw [abs_mul, abs_pow]
    norm_num
  rw [hrest_sum, habs_two] at habs_le
  have hrest_ge2 : 2 ≤ rest.card := by omega
  have hcard_ge3 : 3 ≤ hfin.toFinset.card := by
    have hcard_er : rest.card + 1 = hfin.toFinset.card := Finset.card_erase_add_one hz₀_mem
    omega
  have hrest_ne : 1 < rest.card := by omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hrest_ne
  have hz₁_er := Finset.mem_erase.mp hz₁
  have hz₂_er := Finset.mem_erase.mp hz₂
  have hz₁_set := hfin.mem_toFinset.mp hz₁_er.2
  have hz₂_set := hfin.mem_toFinset.mp hz₂_er.2
  exact ⟨hcard_ge3, z₁, hz₁_set.2, z₂, hz₂_set.2, hz₁_set.1, hz₂_set.1,
    hz₁_er.1.symm, hz₂_er.1.symm, hne12⟩

/-- **Uniqueness theorem under uniform sign**: if `localDegreeOn f 0 Ω hfin = (-1)^n` and every
zero `x ∈ Ω` satisfies `0 < (-1)^n * det(Df x)`, then `f` has a **unique** zero in `Ω`. -/
theorem unique_zero_of_localDegreeOn_eq_neg_one_pow
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)}
    {hfin : (f ⁻¹' {0} ∩ Ω).Finite}
    (hdeg : localDegreeOn f 0 Ω hfin = (-1 : ℤ) ^ n)
    (hsame : ∀ x ∈ Ω, f x = 0 → 0 < (-1 : ℝ) ^ n * (jacMatrix f x).det) :
    ∃! x : Fin n → ℝ, x ∈ Ω ∧ f x = 0 := by
  have heach : ∀ x ∈ hfin.toFinset,
      ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ) =
        (-1 : ℤ) ^ n := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hpos := hsame x hx.2 hx.1
    rw [← jacMatrix_det_eq_fderiv_det]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpR : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      have hpZ : (-1 : ℤ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      rw [hpR, one_mul] at hpos
      rw [hpZ, sign_pos hpos]; rfl
    · have hpR : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hpZ : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpR] at hpos
      have hneg : (jacMatrix f x).det < 0 := by linarith
      rw [hpZ, sign_neg hneg]; rfl
  have hsum : (hfin.toFinset.card : ℤ) * (-1 : ℤ) ^ n = (-1 : ℤ) ^ n := by
    calc (hfin.toFinset.card : ℤ) * (-1 : ℤ) ^ n
        = ∑ _x ∈ hfin.toFinset, (-1 : ℤ) ^ n := by simp
      _ = ∑ x ∈ hfin.toFinset,
            ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ) :=
          Finset.sum_congr rfl fun x hx => (heach x hx).symm
      _ = (-1 : ℤ) ^ n := hdeg
  have hne : (-1 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcard1 : hfin.toFinset.card = 1 := by
    have h1 : (hfin.toFinset.card : ℤ) = 1 :=
      mul_right_cancel₀ hne (by simpa using hsum)
    omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
  have hx_mem : x ∈ hfin.toFinset := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hx_set := hfin.mem_toFinset.mp hx_mem
  refine ⟨x, ⟨hx_set.2, hx_set.1⟩, fun y ⟨hyΩ, hfy⟩ => ?_⟩
  have hy_mem : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hfy, hyΩ⟩
  rw [hx_eq, Finset.mem_singleton] at hy_mem
  exact hy_mem

end AnalyticDegree

/-! ## Part 2: Arbitrary-rank mass-action CRNs (Compact / Conservative & Box-Dissipative) -/

namespace Network

open AnalyticDegree

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Fundamental mass-action boundary-inwardness**: at any nonnegative concentration `x` where
species `s` vanishes (`x s = 0`), the mass-action vector field satisfies `0 ≤ F_κ(x) s`,
because every reaction consuming `s` has source stoichiometry `≥ 1` and hence zero rate at `x`. -/
theorem massActionVectorField_nonneg_of_eq_zero (N : Network S) (κ : N.RateConstants)
    {x : Concentration S} (hx : x.Nonnegative) {s : S} (hs : x s = 0) :
    0 ≤ N.massActionVectorField κ x s := by
  rw [massActionVectorField_apply]
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases hsrc : (N.reaction r).source s = 0
  · have hrate : 0 ≤ N.massActionRate κ r x := by
      unfold massActionRate Complex.massActionMonomial
      exact mul_nonneg (κ.positive r).le (Finset.prod_nonneg fun t _ => pow_nonneg (hx t) _)
    have hvec : 0 ≤ N.reactionVector r s := by
      unfold reactionVector
      simp [hsrc]
    exact mul_nonneg hrate hvec
  · have hmon : (N.reaction r).source.massActionMonomial x = 0 := by
      unfold Complex.massActionMonomial
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hs, zero_pow hsrc])
    simp [massActionRate, hmon]

/-- Every point of `frontier (N.positiveClassRegion x₀)` belongs to `N.classBoundary x₀`. -/
lemma frontier_positiveClassRegion_subset_classBoundary (N : Network S) (x₀ : Concentration S) :
    frontier (N.positiveClassRegion x₀) ⊆ N.classBoundary x₀ := by
  intro y hy
  have hcl : y ∈ N.nonnegativeClassRegion x₀ :=
    N.closure_positiveClassRegion_subset_nonnegativeClassRegion x₀ hy.1
  have hnot : y ∉ N.positiveClassRegion x₀ := by
    have := hy.2
    rwa [(N.isOpen_positiveClassRegion x₀).interior_eq] at this
  exact ⟨hcl, hnot⟩

/-- The origin `0` of chart coordinates lies in `N.positiveClassRegion x₀` whenever `x₀ > 0`. -/
lemma zero_mem_positiveClassRegion (N : Network S) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    (0 : ClassCoord N) ∈ N.positiveClassRegion x₀ := by
  rw [mem_positiveClassRegion_iff]
  simpa [affineChart] using hx₀

/-- `N.steadyStateMap κ x₀` is `C²` at every point of `ClassCoord N`. -/
lemma steadyStateMap_contDiffAt_two (N : Network S) (κ : N.RateConstants) (x₀ : Concentration S)
    (y : ClassCoord N) : ContDiffAt ℝ 2 (N.steadyStateMap κ x₀) y :=
  (N.steadyStateMap_contDiff κ x₀ (n := 2)).contDiffAt

/-- The straight-line homotopy `(1 - t) • (-y) + t • steadyStateMap κ x₀ y` never vanishes on
`[0, 1] × frontier (positiveClassRegion x₀)` whenever `x₀ > 0` and there are no boundary steady
states! -/
theorem compactClass_homotopy_ne_zero_on_frontier (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ frontier (N.positiveClassRegion x₀),
      (1 - t) • ((0 : ClassCoord N) - y) + t • N.steadyStateMap κ x₀ y ≠ 0 := by
  intro t ht y hy hzero
  have hy_bd : y ∈ N.classBoundary x₀ :=
    N.frontier_positiveClassRegion_subset_classBoundary x₀ hy
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp only [sub_self, zero_smul, zero_add, one_smul] at hzero
    exact hbd y hy_bd hzero
  · -- Apply `N.stoichChart` to `hzero`: `(1 - t) • (x₀ - x) + t • F_κ(x) = 0`
    have hchart := congrArg N.stoichChart hzero
    rw [map_zero, map_add, map_smul, map_smul] at hchart
    have hfield_eq : N.stoichChart (N.steadyStateMap κ x₀ y) =
        N.massActionVectorField κ (N.affineChart x₀ y) :=
      N.stoichChart_stoichProj (N.massActionVectorField_mem_stoichSubspace κ _)
    rw [hfield_eq] at hchart
    -- Pick a species `s₀` where `(affineChart x₀ y) s₀ = 0`
    have hnotpos : ¬ Concentration.Positive (N.affineChart x₀ y) := hy_bd.2
    unfold Concentration.Positive at hnotpos
    push Not at hnotpos
    obtain ⟨s₀, hs₀_le⟩ := hnotpos
    have hs₀_nn : 0 ≤ (N.affineChart x₀ y) s₀ := hy_bd.1 s₀
    have hs₀_eq : (N.affineChart x₀ y) s₀ = 0 := le_antisymm hs₀_le hs₀_nn
    have hchart_s₀ : (1 - t) * (x₀ s₀) + t * N.massActionVectorField κ (N.affineChart x₀ y) s₀ = 0 := by
      have h := congrFun hchart s₀
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_sub, map_neg,
        Pi.neg_apply] at h
      have haff : x₀ s₀ + N.stoichChart y s₀ = 0 := hs₀_eq
      nlinarith
    have h1mt_pos : 0 < (1 - t) * x₀ s₀ := mul_pos (by linarith) (hx₀ s₀)
    have hF_nonneg : 0 ≤ N.massActionVectorField κ (N.affineChart x₀ y) s₀ :=
      N.massActionVectorField_nonneg_of_eq_zero κ hy_bd.1 hs₀_eq
    have htF_nonneg : 0 ≤ t * N.massActionVectorField κ (N.affineChart x₀ y) s₀ :=
      mul_nonneg ht.1 hF_nonneg
    linarith

/-- **Unconditional Higher-Rank Analytic Degree `(-1)^s` for Compact Compatibility Classes (`M9`)**:
for ANY mass-action CRN of arbitrary stoichiometric rank `s = N.stoichRank` whose nonnegative
compatibility class of `x₀ > 0` is bounded and has no boundary steady states,
`analyticDegree (N.steadyStateMap κ x₀) (N.positiveClassRegion x₀) 0 = (-1 : ℝ) ^ N.stoichRank`. -/
theorem compactClass_analyticDegree_eq_neg_one_pow (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0) :
    analyticDegree (N.steadyStateMap κ x₀) (N.positiveClassRegion x₀) 0 =
      (-1 : ℝ) ^ N.stoichRank :=
  analyticDegree_eq_neg_one_pow_of_homotopy_to_inward
    (N.isOpen_positiveClassRegion x₀) hbdd (N.zero_mem_positiveClassRegion hx₀)
    (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
    (N.compactClass_homotopy_ne_zero_on_frontier κ hx₀ hbd)

/-- Finiteness of regular positive steady states in a bounded boundary-free compatibility class. -/
theorem compactClass_regular_zeros_finite (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S}
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    (N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.positiveClassRegion x₀).Finite :=
  regular_preimage_finite (N.isOpen_positiveClassRegion x₀) hbdd
    (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
    (fun y hy => hbd y (N.frontier_positiveClassRegion_subset_classBoundary x₀ hy))
    (fun y hy h0 => by
      rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
      exact hreg y hy h0)

/-- Finiteness on `nonnegativeClassRegion` coincides with finiteness on `positiveClassRegion`
when boundary steady states are excluded. -/
lemma compactClass_nonnegative_zeros_eq_positive (N : Network S) (κ : N.RateConstants)
    (x₀ : Concentration S) (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0) :
    N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.nonnegativeClassRegion x₀ =
      N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.positiveClassRegion x₀ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hnn⟩
    refine ⟨h0, ?_⟩
    by_contra hnp
    exact hbd y ⟨hnn, hnp⟩ h0
  · rintro ⟨h0, hp⟩
    exact ⟨h0, hp.nonnegative⟩

/-- **Unconditional Higher-Rank Positive Class Degree `(-1)^s` (`M9`)**: for any bounded
boundary-free compatibility class with regular positive steady states,
`N.positiveClassDegree κ x₀ hfin = (-1 : ℤ) ^ N.stoichRank`. -/
theorem compactClass_positiveClassDegree_eq_neg_one_pow (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    N.positiveClassDegree κ x₀ (N.compactClass_regular_zeros_finite κ hbdd hbd hreg) =
      (-1 : ℤ) ^ N.stoichRank := by
  unfold positiveClassDegree
  have hreg' : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  exact localDegreeOn_dissipative_eq_neg_one_pow (N.isOpen_positiveClassRegion x₀) hbdd
    (N.zero_mem_positiveClassRegion hx₀) (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
    (N.compactClass_homotopy_ne_zero_on_frontier κ hx₀ hbd) hreg'

/-- **Unconditional Higher-Rank Nonnegative Class Degree `(-1)^s` (`M9`)**. -/
theorem compactClass_nonnegativeClassDegree_eq_neg_one_pow (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    let hfin_nn : (N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.nonnegativeClassRegion x₀).Finite := by
      rw [N.compactClass_nonnegative_zeros_eq_positive κ x₀ hbd]
      exact N.compactClass_regular_zeros_finite κ hbdd hbd hreg
    N.nonnegativeClassDegree κ x₀ hfin_nn = (-1 : ℤ) ^ N.stoichRank := by
  intro hfin_nn
  have hfin_pos := N.compactClass_regular_zeros_finite κ hbdd hbd hreg
  have hset := N.compactClass_nonnegative_zeros_eq_positive κ x₀ hbd
  have hfinset : hfin_nn.toFinset = hfin_pos.toFinset := by
    ext y; simp [Set.Finite.mem_toFinset, hset]
  have heq : N.nonnegativeClassDegree κ x₀ hfin_nn = N.positiveClassDegree κ x₀ hfin_pos := by
    unfold nonnegativeClassDegree positiveClassDegree localDegreeOn
    rw [hfinset]
  rw [heq]
  exact N.compactClass_positiveClassDegree_eq_neg_one_pow κ hx₀ hbdd hbd hreg

/-- **Unconditional Higher-Rank Odd Parity for Compact Compatibility Classes (`S19`)**:
the number of positive steady states in any bounded boundary-free compatibility class with regular
zeros is unconditionally **odd**, in arbitrary stoichiometric rank `s`. -/
theorem compactClass_card_positiveSteadyStates_odd (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    Odd (N.compactClass_regular_zeros_finite κ hbdd hbd hreg).toFinset.card := by
  have hreg' : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  exact odd_card_of_localDegreeOn_eq_neg_one_pow hreg'
    (N.compactClass_positiveClassDegree_eq_neg_one_pow κ hx₀ hbdd hbd hreg)

/-- **Unconditional Higher-Rank Two Positive Steady States WITHOUT Global Regularity (`M9`)**:
in a bounded boundary-free class, a single positive steady state with
`(-1)^s * det (reducedJacobian) < 0` forces a second distinct positive steady state. -/
theorem compactClass_exists_two_positiveSteadyStates_of_opposite_det_sign
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    {y₀ : ClassCoord N} (hy₀ : y₀ ∈ N.positiveClassRegion x₀) (hzero : N.steadyStateMap κ x₀ y₀ = 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian κ x₀ y₀).det < 0) :
    ∃ x₁ x₂ : Concentration S, x₁ ≠ x₂ ∧
      N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧ N.IsMassActionSteadyState κ x₁ ∧
      N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧ N.IsMassActionSteadyState κ x₂ := by
  have hopp' : (-1 : ℝ) ^ N.stoichRank * (jacMatrix (N.steadyStateMap κ x₀) y₀).det < 0 := by
    rwa [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
  obtain ⟨y₁, hy₁, hzero₁, hne⟩ :=
    exists_other_zero_of_analyticDegree_eq_neg_one_pow_of_opposite_det
      (N.isOpen_positiveClassRegion x₀) hbdd
      (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
      (fun y hy => hbd y (N.frontier_positiveClassRegion_subset_classBoundary x₀ hy))
      (N.compactClass_analyticDegree_eq_neg_one_pow κ hx₀ hbdd hbd)
      hy₀ hzero hopp'
  obtain ⟨hc₀, hs₀⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hzero
  obtain ⟨hc₁, hs₁⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hzero₁
  exact ⟨N.affineChart x₀ y₀, N.affineChart x₀ y₁,
    fun h => hne (N.affineChart_injective x₀ h).symm, hc₀, hy₀, hs₀, hc₁, hy₁, hs₁⟩

/-- **Unconditional Higher-Rank Three Positive Steady States (`M9`, CFMW 2017 Theorem 1)**:
in a bounded boundary-free class with regular positive steady states, a single positive steady
state with `(-1)^s * det (reducedJacobian) < 0` forces **at least 3 distinct positive steady
states** in the compatibility class. -/
theorem compactClass_three_positiveSteadyStates_of_opposite_det_sign
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0)
    {y₀ : ClassCoord N} (hy₀ : y₀ ∈ N.positiveClassRegion x₀) (hzero : N.steadyStateMap κ x₀ y₀ = 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian κ x₀ y₀).det < 0) :
    3 ≤ (N.compactClass_regular_zeros_finite κ hbdd hbd hreg).toFinset.card ∧
      ∃ x₁ x₂ x₃ : Concentration S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧ N.IsMassActionSteadyState κ x₁ ∧
        N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧ N.IsMassActionSteadyState κ x₂ ∧
        N.StoichCompatible x₀ x₃ ∧ x₃.Positive ∧ N.IsMassActionSteadyState κ x₃ := by
  have hreg' : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  have hopp' : (-1 : ℝ) ^ N.stoichRank * (jacMatrix (N.steadyStateMap κ x₀) y₀).det < 0 := by
    rwa [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
  obtain ⟨hcard, y₁, hy₁, y₂, hy₂, h0₁, h0₂, hne01, hne02, hne12⟩ :=
    three_zeros_of_localDegreeOn_eq_neg_one_pow hreg'
      (N.compactClass_positiveClassDegree_eq_neg_one_pow κ hx₀ hbdd hbd hreg)
      hy₀ hzero hopp'
  obtain ⟨hc₀, hs₀⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hzero
  obtain ⟨hc₁, hs₁⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ h0₁
  obtain ⟨hc₂, hs₂⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ h0₂
  refine ⟨hcard, N.affineChart x₀ y₀, N.affineChart x₀ y₁, N.affineChart x₀ y₂,
    fun h => hne01 (N.affineChart_injective x₀ h),
    fun h => hne02 (N.affineChart_injective x₀ h),
    fun h => hne12 (N.affineChart_injective x₀ h),
    hc₀, hy₀, hs₀, hc₁, hy₁, hs₁, hc₂, hy₂, hs₂⟩

/-- **Unconditional Higher-Rank Uniqueness (`M9`, `M13`)**: in a bounded boundary-free class where
every positive steady state satisfies `0 < (-1)^s * det (reducedJacobian)`, there is a **unique**
positive steady state in the compatibility class. -/
theorem compactClass_unique_positiveSteadyState_of_same_det_sign
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hsame : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      0 < (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian κ x₀ y).det) :
    ∃! x : Concentration S,
      N.StoichCompatible x₀ x ∧ x.Positive ∧ N.IsMassActionSteadyState κ x := by
  have hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0 := by
    intro y hy h0 hdet0
    have := hsame y hy h0
    rw [hdet0, mul_zero] at this
    exact lt_irrefl 0 this
  have hsame' : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      0 < (-1 : ℝ) ^ N.stoichRank * (jacMatrix (N.steadyStateMap κ x₀) y).det := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hsame y hy h0
  obtain ⟨y, ⟨hy_pos, hy_zero⟩, hy_uniq⟩ :=
    unique_zero_of_localDegreeOn_eq_neg_one_pow
      (N.compactClass_positiveClassDegree_eq_neg_one_pow κ hx₀ hbdd hbd hreg) hsame'
  obtain ⟨hc, hs⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hy_zero
  refine ⟨N.affineChart x₀ y, ⟨hc, hy_pos, hs⟩, fun x ⟨hcx, hpx, hsx⟩ => ?_⟩
  have hcoord_mem : N.chartCoord x₀ x ∈ N.positiveClassRegion x₀ := by
    rw [mem_positiveClassRegion_iff, N.affineChart_chartCoord hcx]
    exact hpx
  have hcoord_zero : N.steadyStateMap κ x₀ (N.chartCoord x₀ x) = 0 := by
    simp only [steadyStateMap, reducedField, N.affineChart_chartCoord hcx]
    have hV : N.massActionVectorField κ x = 0 := funext hsx
    rw [hV, map_zero]
  have heq : N.chartCoord x₀ x = y := hy_uniq (N.chartCoord x₀ x) ⟨hcoord_mem, hcoord_zero⟩
  rw [← N.affineChart_chartCoord hcx, heq]

/-- Boundedness of `positiveClassRegion x₀` for any conservative network. -/
lemma isBounded_positiveClassRegion_of_conservative (N : Network S) (hcons : N.IsConservative)
    {x₀ : Concentration S} (hx₀ : x₀.Nonnegative) :
    Bornology.IsBounded (N.positiveClassRegion x₀) := by
  have hcomp_nn : IsCompact (N.nonnegativeCompatibilityClass x₀) := hcons.compact_class hx₀
  have hbdd_nn : Bornology.IsBounded (N.nonnegativeCompatibilityClass x₀) := hcomp_nn.isBounded
  obtain ⟨C, hC⟩ := hbdd_nn.subset_closedBall x₀
  -- `chartCoord x₀` is continuous linear on `x - x₀`, so `positiveClassRegion x₀` is bounded
  have hsub : N.positiveClassRegion x₀ ⊆ Metric.closedBall (0 : ClassCoord N)
      (‖N.stoichProj‖ * max C 0) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_mem : N.affineChart x₀ y ∈ N.nonnegativeCompatibilityClass x₀ := by
      refine ⟨?_, hy.nonnegative⟩
      show N.affineChart x₀ y - x₀ ∈ N.stoichSubspace
      simp only [affineChart, add_sub_cancel_left]
      exact N.stoichChart_mem y
    have hdist : ‖N.stoichChart y‖ ≤ C := by
      have hm := hC hx_mem
      rw [Metric.mem_closedBall, dist_eq_norm, affineChart, add_sub_cancel_left] at hm
      exact hm
    calc ‖y‖ = ‖N.stoichProj (N.stoichChart y)‖ := by rw [N.stoichProj_stoichChart]
      _ ≤ ‖N.stoichProj‖ * ‖N.stoichChart y‖ := N.stoichProj.le_opNorm _
      _ ≤ ‖N.stoichProj‖ * max C 0 :=
          mul_le_mul_of_nonneg_left (hdist.trans (le_max_left C 0)) (norm_nonneg _)
  exact Metric.isBounded_closedBall.subset hsub

/-- **Conservative Higher-Rank Class Degree `(-1)^s` (`M9`)**. -/
theorem conservative_nonnegativeClassDegree_eq_neg_one_pow (N : Network S) (hcons : N.IsConservative)
    (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    let hbdd := N.isBounded_positiveClassRegion_of_conservative hcons hx₀.nonnegative
    let hfin_nn : (N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.nonnegativeClassRegion x₀).Finite := by
      rw [N.compactClass_nonnegative_zeros_eq_positive κ x₀ hbd]
      exact N.compactClass_regular_zeros_finite κ hbdd hbd hreg
    N.nonnegativeClassDegree κ x₀ hfin_nn = (-1 : ℤ) ^ N.stoichRank :=
  N.compactClass_nonnegativeClassDegree_eq_neg_one_pow κ hx₀
    (N.isBounded_positiveClassRegion_of_conservative hcons hx₀.nonnegative) hbd hreg

/-- **Conservative Higher-Rank Odd Parity (`S19`)**. -/
theorem conservative_card_positiveSteadyStates_odd (N : Network S) (hcons : N.IsConservative)
    (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    Odd (N.compactClass_regular_zeros_finite κ
      (N.isBounded_positiveClassRegion_of_conservative hcons hx₀.nonnegative) hbd hreg).toFinset.card :=
  N.compactClass_card_positiveSteadyStates_odd κ hx₀
    (N.isBounded_positiveClassRegion_of_conservative hcons hx₀.nonnegative) hbd hreg

/-! ## Part 3: Box-dissipative (open / non-conservative) higher-rank CRNs -/

/-- Open box-truncated positive compatibility class region `{y | ∀ s, 0 < x(y)_s < U_s}`. -/
def boxClassRegion (N : Network S) (x₀ : Concentration S) (U : S → ℝ) : Set (ClassCoord N) :=
  {y | ∀ s : S, 0 < (N.affineChart x₀ y) s ∧ (N.affineChart x₀ y) s < U s}

lemma isOpen_boxClassRegion (N : Network S) (x₀ : Concentration S) (U : S → ℝ) :
    IsOpen (N.boxClassRegion x₀ U) := by
  have heq : N.boxClassRegion x₀ U =
      ⋂ s : S, ({y | 0 < (N.affineChart x₀ y) s} ∩ {y | (N.affineChart x₀ y) s < U s}) := by
    ext y; simp [boxClassRegion]
  rw [heq]
  refine isOpen_iInter_of_finite fun s => ?_
  have hcont : Continuous fun y : ClassCoord N => (N.affineChart x₀ y) s := by
    unfold affineChart; fun_prop
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

lemma isBounded_boxClassRegion (N : Network S) (x₀ : Concentration S) (U : S → ℝ) :
    Bornology.IsBounded (N.boxClassRegion x₀ U) := by
  let M : ℝ := (∑ s : S, (|U s| + |x₀ s|)) + 1
  have hM_nonneg : 0 ≤ M := by
    have hsum : 0 ≤ ∑ s : S, (|U s| + |x₀ s|) :=
      Finset.sum_nonneg fun s _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hsub : N.boxClassRegion x₀ U ⊆ Metric.closedBall (0 : ClassCoord N) (‖N.stoichProj‖ * M) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hchart_le : ‖N.stoichChart y‖ ≤ M := by
      rw [pi_norm_le_iff_of_nonneg hM_nonneg]
      intro s
      have hs := hy s
      have hxs : N.stoichChart y s = (N.affineChart x₀ y) s - x₀ s := by
        simp [affineChart]
      rw [Real.norm_eq_abs, hxs]
      have h1 : |(N.affineChart x₀ y) s| ≤ |U s| := by
        rw [abs_of_pos hs.1]
        exact le_of_lt (lt_of_lt_of_le hs.2 (le_abs_self (U s)))
      have htri : |(N.affineChart x₀ y) s - x₀ s| ≤ |U s| + |x₀ s| := by
        calc |(N.affineChart x₀ y) s - x₀ s|
            ≤ |(N.affineChart x₀ y) s| + |x₀ s| := abs_sub _ _
          _ ≤ |U s| + |x₀ s| := by linarith
      have hsingle : |U s| + |x₀ s| ≤ ∑ t : S, (|U t| + |x₀ t|) :=
        Finset.single_le_sum (f := fun t : S => |U t| + |x₀ t|)
          (fun t _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ s)
      linarith
    calc ‖y‖ = ‖N.stoichProj (N.stoichChart y)‖ := by rw [N.stoichProj_stoichChart]
      _ ≤ ‖N.stoichProj‖ * ‖N.stoichChart y‖ := N.stoichProj.le_opNorm _
      _ ≤ ‖N.stoichProj‖ * M := mul_le_mul_of_nonneg_left hchart_le (norm_nonneg _)
  exact Metric.isBounded_closedBall.subset hsub

lemma closure_boxClassRegion_subset (N : Network S) (x₀ : Concentration S) (U : S → ℝ) :
    closure (N.boxClassRegion x₀ U) ⊆
      {y | ∀ s : S, 0 ≤ (N.affineChart x₀ y) s ∧ (N.affineChart x₀ y) s ≤ U s} := by
  have hcl : IsClosed {y : ClassCoord N | ∀ s : S, 0 ≤ (N.affineChart x₀ y) s ∧
      (N.affineChart x₀ y) s ≤ U s} := by
    have heq : {y : ClassCoord N | ∀ s : S, 0 ≤ (N.affineChart x₀ y) s ∧
        (N.affineChart x₀ y) s ≤ U s} =
        ⋂ s : S, ({y | 0 ≤ (N.affineChart x₀ y) s} ∩ {y | (N.affineChart x₀ y) s ≤ U s}) := by
      ext y; simp
    rw [heq]
    refine isClosed_iInter fun s => ?_
    have hcont : Continuous fun y : ClassCoord N => (N.affineChart x₀ y) s := by
      unfold affineChart; fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  exact closure_minimal (fun y hy s => ⟨(hy s).1.le, (hy s).2.le⟩) hcl

/-- Straight-line homotopy to `-y` never vanishes on `frontier (boxClassRegion x₀ U)` when
`0 < x₀ s < U s`, the mass-action field is upper-face dissipative (`x s = U s → F(x) s ≤ 0`),
and there are no steady states on `frontier (boxClassRegion x₀ U)`. -/
theorem boxDissipative_homotopy_ne_zero_on_frontier (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ frontier (N.boxClassRegion x₀ U),
      (1 - t) • ((0 : ClassCoord N) - y) + t • N.steadyStateMap κ x₀ y ≠ 0 := by
  intro t ht y hy hzero
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp only [sub_self, zero_smul, zero_add, one_smul] at hzero
    exact hbd y hy hzero
  · have hbox_cl : ∀ s : S, 0 ≤ (N.affineChart x₀ y) s ∧ (N.affineChart x₀ y) s ≤ U s :=
      N.closure_boxClassRegion_subset x₀ U hy.1
    have hnot_in : y ∉ N.boxClassRegion x₀ U := by
      have := hy.2; rwa [(N.isOpen_boxClassRegion x₀ U).interior_eq] at this
    unfold boxClassRegion at hnot_in
    simp only [Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hnot_in
    obtain ⟨s₀, hs₀_face⟩ := hnot_in
    have hchart := congrArg N.stoichChart hzero
    rw [map_zero, map_add, map_smul, map_smul] at hchart
    have hfield_eq : N.stoichChart (N.steadyStateMap κ x₀ y) =
        N.massActionVectorField κ (N.affineChart x₀ y) :=
      N.stoichChart_stoichProj (N.massActionVectorField_mem_stoichSubspace κ _)
    rw [hfield_eq] at hchart
    have hchart_s₀ : (1 - t) * (x₀ s₀ - (N.affineChart x₀ y) s₀) +
        t * N.massActionVectorField κ (N.affineChart x₀ y) s₀ = 0 := by
      have h := congrFun hchart s₀
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_sub, map_neg,
        Pi.neg_apply] at h
      have haff : (N.affineChart x₀ y) s₀ = x₀ s₀ + N.stoichChart y s₀ := rfl
      nlinarith
    rcases hs₀_face with hlow | hup
    · have hs₀_eq : (N.affineChart x₀ y) s₀ = 0 := le_antisymm hlow (hbox_cl s₀).1
      have h1mt_pos : 0 < (1 - t) * (x₀ s₀ - (N.affineChart x₀ y) s₀) := by
        rw [hs₀_eq, sub_zero]; exact mul_pos (by linarith) (hx₀ s₀).1
      have hF_nn : 0 ≤ N.massActionVectorField κ (N.affineChart x₀ y) s₀ :=
        N.massActionVectorField_nonneg_of_eq_zero κ (fun s => (hbox_cl s).1) hs₀_eq
      have htF_nn : 0 ≤ t * N.massActionVectorField κ (N.affineChart x₀ y) s₀ :=
        mul_nonneg ht.1 hF_nn
      linarith
    · have hs₀_eq : (N.affineChart x₀ y) s₀ = U s₀ := le_antisymm (hbox_cl s₀).2 hup
      have h1mt_neg : (1 - t) * (x₀ s₀ - (N.affineChart x₀ y) s₀) < 0 := by
        rw [hs₀_eq]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith [(hx₀ s₀).2])
      have hF_np : N.massActionVectorField κ (N.affineChart x₀ y) s₀ ≤ 0 :=
        hupper (N.affineChart x₀ y) hbox_cl s₀ hs₀_eq
      have htF_np : t * N.massActionVectorField κ (N.affineChart x₀ y) s₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.1 hF_np
      linarith

/-- **Unconditional Box-Dissipative Higher-Rank Analytic Degree `(-1)^s` (`M9`)**. -/
theorem boxDissipative_analyticDegree_eq_neg_one_pow (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0) :
    analyticDegree (N.steadyStateMap κ x₀) (N.boxClassRegion x₀ U) 0 =
      (-1 : ℝ) ^ N.stoichRank := by
  have hzero_mem : (0 : ClassCoord N) ∈ N.boxClassRegion x₀ U := by
    intro s; simpa [affineChart] using hx₀ s
  exact analyticDegree_eq_neg_one_pow_of_homotopy_to_inward
    (N.isOpen_boxClassRegion x₀ U) (N.isBounded_boxClassRegion x₀ U) hzero_mem
    (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
    (N.boxDissipative_homotopy_ne_zero_on_frontier κ hx₀ hupper hbd)

/-- Finiteness of regular zeros in a box-dissipative compatibility class. -/
theorem boxDissipative_regular_zeros_finite (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} {U : S → ℝ}
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    (N.steadyStateMap κ x₀ ⁻¹' {0} ∩ N.boxClassRegion x₀ U).Finite :=
  regular_preimage_finite (N.isOpen_boxClassRegion x₀ U) (N.isBounded_boxClassRegion x₀ U)
    (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y) hbd
    (fun y hy h0 => by
      rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
      exact hreg y hy h0)

/-- **Unconditional Box-Dissipative Higher-Rank Integer Degree `(-1)^s` (`M9`)**. -/
theorem boxDissipative_localDegreeOn_eq_neg_one_pow (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    localDegreeOn (N.steadyStateMap κ x₀) 0 (N.boxClassRegion x₀ U)
      (N.boxDissipative_regular_zeros_finite κ hbd hreg) = (-1 : ℤ) ^ N.stoichRank := by
  have hzero_mem : (0 : ClassCoord N) ∈ N.boxClassRegion x₀ U := by
    intro s; simpa [affineChart] using hx₀ s
  have hreg' : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  exact localDegreeOn_dissipative_eq_neg_one_pow
    (N.isOpen_boxClassRegion x₀ U) (N.isBounded_boxClassRegion x₀ U) hzero_mem
    (fun y _ => N.steadyStateMap_contDiffAt_two κ x₀ y)
    (N.boxDissipative_homotopy_ne_zero_on_frontier κ hx₀ hupper hbd) hreg'

/-- **Unconditional Box-Dissipative Higher-Rank Odd Parity (`S19`)**. -/
theorem boxDissipative_card_zeros_odd (N : Network S) (κ : N.RateConstants)
    {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0) :
    Odd (N.boxDissipative_regular_zeros_finite κ hbd hreg).toFinset.card := by
  have hreg' : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  exact odd_card_of_localDegreeOn_eq_neg_one_pow hreg'
    (N.boxDissipative_localDegreeOn_eq_neg_one_pow κ hx₀ hupper hbd hreg)

/-- **Unconditional Box-Dissipative Higher-Rank Three Positive Steady States (`M9`)**. -/
theorem boxDissipative_three_positiveSteadyStates_of_opposite_det_sign
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0)
    {y₀ : ClassCoord N} (hy₀ : y₀ ∈ N.boxClassRegion x₀ U) (hzero : N.steadyStateMap κ x₀ y₀ = 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian κ x₀ y₀).det < 0) :
    3 ≤ (N.boxDissipative_regular_zeros_finite κ hbd hreg).toFinset.card ∧
      ∃ x₁ x₂ x₃ : Concentration S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧ N.IsMassActionSteadyState κ x₁ ∧
        N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧ N.IsMassActionSteadyState κ x₂ ∧
        N.StoichCompatible x₀ x₃ ∧ x₃.Positive ∧ N.IsMassActionSteadyState κ x₃ := by
  have hreg' : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (jacMatrix (N.steadyStateMap κ x₀) y).det ≠ 0 := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hreg y hy h0
  have hopp' : (-1 : ℝ) ^ N.stoichRank * (jacMatrix (N.steadyStateMap κ x₀) y₀).det < 0 := by
    rwa [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
  obtain ⟨hcard, y₁, hy₁, y₂, hy₂, h0₁, h0₂, hne01, hne02, hne12⟩ :=
    three_zeros_of_localDegreeOn_eq_neg_one_pow hreg'
      (N.boxDissipative_localDegreeOn_eq_neg_one_pow κ hx₀ hupper hbd hreg)
      hy₀ hzero hopp'
  obtain ⟨hc₀, hs₀⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hzero
  obtain ⟨hc₁, hs₁⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ h0₁
  obtain ⟨hc₂, hs₂⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ h0₂
  refine ⟨hcard, N.affineChart x₀ y₀, N.affineChart x₀ y₁, N.affineChart x₀ y₂,
    fun h => hne01 (N.affineChart_injective x₀ h),
    fun h => hne02 (N.affineChart_injective x₀ h),
    fun h => hne12 (N.affineChart_injective x₀ h),
    hc₀, fun s => (hy₀ s).1, hs₀, hc₁, fun s => (hy₁ s).1, hs₁, hc₂, fun s => (hy₂ s).1, hs₂⟩

/-- **Unconditional Box-Dissipative Higher-Rank Uniqueness (`M9`, `M13`)**. -/
theorem boxDissipative_unique_positiveSteadyState_of_same_det_sign
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField κ x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U), N.steadyStateMap κ x₀ y ≠ 0)
    (hsame : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      0 < (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian κ x₀ y).det) :
    ∃! x : Concentration S,
      N.StoichCompatible x₀ x ∧ (∀ s, 0 < x s ∧ x s < U s) ∧ N.IsMassActionSteadyState κ x := by
  have hreg : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      (N.reducedJacobian κ x₀ y).det ≠ 0 := by
    intro y hy h0 hdet0
    have := hsame y hy h0
    rw [hdet0, mul_zero] at this
    exact lt_irrefl 0 this
  have hsame' : ∀ y ∈ N.boxClassRegion x₀ U, N.steadyStateMap κ x₀ y = 0 →
      0 < (-1 : ℝ) ^ N.stoichRank * (jacMatrix (N.steadyStateMap κ x₀) y).det := fun y hy h0 => by
    rw [jacMatrix_det_eq_fderiv_det, N.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
    exact hsame y hy h0
  obtain ⟨y, ⟨hy_box, hy_zero⟩, hy_uniq⟩ :=
    unique_zero_of_localDegreeOn_eq_neg_one_pow
      (N.boxDissipative_localDegreeOn_eq_neg_one_pow κ hx₀ hupper hbd hreg) hsame'
  obtain ⟨hc, hs⟩ := N.isMassActionSteadyState_affineChart_of_reducedField_eq_zero κ x₀ hy_zero
  refine ⟨N.affineChart x₀ y, ⟨hc, hy_box, hs⟩, fun x ⟨hcx, hbx, hsx⟩ => ?_⟩
  have hcoord_mem : N.chartCoord x₀ x ∈ N.boxClassRegion x₀ U := by
    intro s; simpa [N.affineChart_chartCoord hcx] using hbx s
  have hcoord_zero : N.steadyStateMap κ x₀ (N.chartCoord x₀ x) = 0 := by
    simp only [steadyStateMap, reducedField, N.affineChart_chartCoord hcx]
    have hV : N.massActionVectorField κ x = 0 := funext hsx
    rw [hV, map_zero]
  have heq : N.chartCoord x₀ x = y := hy_uniq (N.chartCoord x₀ x) ⟨hcoord_mem, hcoord_zero⟩
  rw [← N.affineChart_chartCoord hcx, heq]

/-! ## Part 4: Higher-rank CFMW (2017) flux-cone parameter regions (`M13`) -/

/-- **CFMW (2017) Theorem 1 in Arbitrary Rank — Compact / Conservative Class (`M13`)**:
given any positive concentration `x₀ > 0` and positive stationary flux `v ∈ ker(N)` such that
`(-1)^s * det(reducedJacobian (fluxToRate x₀ v) x₀ 0) < 0`, the rate vector `κ = fluxToRate x₀ v`
admits **at least 3 distinct positive steady states** in the compatibility class of `x₀` (and at
least 2 even without global regularity!). -/
theorem higherRank_compactClass_fluxCone_three_positiveSteadyStates
    (N : Network S) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (hstat : ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap (N.fluxToRate hx₀ hv) x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap (N.fluxToRate hx₀ hv) x₀ y = 0 →
      (N.reducedJacobian (N.fluxToRate hx₀ hv) x₀ y).det ≠ 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian (N.fluxToRate hx₀ hv) x₀ 0).det < 0) :
    ∃ x₁ x₂ x₃ : Concentration S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧ N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x₁ ∧
      N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧ N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x₂ ∧
      N.StoichCompatible x₀ x₃ ∧ x₃.Positive ∧ N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x₃ := by
  have hzero0 : N.steadyStateMap (N.fluxToRate hx₀ hv) x₀ 0 = 0 := by
    have hss : N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x₀ :=
      (N.isMassActionSteadyState_fluxToRate_iff hx₀ hv).mpr hstat
    simp only [steadyStateMap, reducedField, affineChart, map_zero, add_zero]
    rw [show N.massActionVectorField (N.fluxToRate hx₀ hv) x₀ = 0 from funext hss, map_zero]
  exact (N.compactClass_three_positiveSteadyStates_of_opposite_det_sign (N.fluxToRate hx₀ hv)
    hx₀ hbdd hbd hreg (N.zero_mem_positiveClassRegion hx₀) hzero0 hopp).2

/-- **Conic ray extension of CFMW Theorem 1 in Arbitrary Rank (`M13`)**: every positive scalar
multiple `c • fluxToRate x₀ v` (`c > 0`) on the positive ray also admits at least 3 distinct
positive steady states in the class of `x₀`. -/
theorem higherRank_compactClass_fluxCone_ray_three_positiveSteadyStates
    (N : Network S) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (hstat : ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0)
    (hbdd : Bornology.IsBounded (N.positiveClassRegion x₀))
    (hbd : ∀ y ∈ N.classBoundary x₀, N.steadyStateMap (N.fluxToRate hx₀ hv) x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.positiveClassRegion x₀, N.steadyStateMap (N.fluxToRate hx₀ hv) x₀ y = 0 →
      (N.reducedJacobian (N.fluxToRate hx₀ hv) x₀ y).det ≠ 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank * (N.reducedJacobian (N.fluxToRate hx₀ hv) x₀ 0).det < 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ x₁ x₂ x₃ : Concentration S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧
        N.IsMassActionSteadyState (N.scaleRateConstants hc (N.fluxToRate hx₀ hv)) x₁ ∧
      N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧
        N.IsMassActionSteadyState (N.scaleRateConstants hc (N.fluxToRate hx₀ hv)) x₂ ∧
      N.StoichCompatible x₀ x₃ ∧ x₃.Positive ∧
        N.IsMassActionSteadyState (N.scaleRateConstants hc (N.fluxToRate hx₀ hv)) x₃ := by
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hc1, hp1, hs1, hc2, hp2, hs2, hc3, hp3, hs3⟩ :=
    N.higherRank_compactClass_fluxCone_three_positiveSteadyStates hx₀ hv hstat hbdd hbd hreg hopp
  exact ⟨x₁, x₂, x₃, h12, h13, h23,
    hc1, hp1, (N.isMassActionSteadyState_scaleRateConstants_iff hc _ x₁).mpr hs1,
    hc2, hp2, (N.isMassActionSteadyState_scaleRateConstants_iff hc _ x₂).mpr hs2,
    hc3, hp3, (N.isMassActionSteadyState_scaleRateConstants_iff hc _ x₃).mpr hs3⟩

/-- **CFMW (2017) Theorem 1 in Arbitrary Rank — Box-Dissipative Open Class (`M13`)**. -/
theorem higherRank_boxDissipative_fluxCone_three_positiveSteadyStates
    (N : Network S) {x₀ : Concentration S} {U : S → ℝ}
    (hx₀ : ∀ s : S, 0 < x₀ s ∧ x₀ s < U s)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (hstat : ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0)
    (hupper : ∀ x : Concentration S, (∀ t, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s, x s = U s → N.massActionVectorField (N.fluxToRate (fun s => (hx₀ s).1) hv) x s ≤ 0)
    (hbd : ∀ y ∈ frontier (N.boxClassRegion x₀ U),
      N.steadyStateMap (N.fluxToRate (fun s => (hx₀ s).1) hv) x₀ y ≠ 0)
    (hreg : ∀ y ∈ N.boxClassRegion x₀ U,
      N.steadyStateMap (N.fluxToRate (fun s => (hx₀ s).1) hv) x₀ y = 0 →
      (N.reducedJacobian (N.fluxToRate (fun s => (hx₀ s).1) hv) x₀ y).det ≠ 0)
    (hopp : (-1 : ℝ) ^ N.stoichRank *
      (N.reducedJacobian (N.fluxToRate (fun s => (hx₀ s).1) hv) x₀ 0).det < 0) :
    ∃ x₁ x₂ x₃ : Concentration S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      N.StoichCompatible x₀ x₁ ∧ x₁.Positive ∧
        N.IsMassActionSteadyState (N.fluxToRate (fun s => (hx₀ s).1) hv) x₁ ∧
      N.StoichCompatible x₀ x₂ ∧ x₂.Positive ∧
        N.IsMassActionSteadyState (N.fluxToRate (fun s => (hx₀ s).1) hv) x₂ ∧
      N.StoichCompatible x₀ x₃ ∧ x₃.Positive ∧
        N.IsMassActionSteadyState (N.fluxToRate (fun s => (hx₀ s).1) hv) x₃ := by
  have hx₀_pos : x₀.Positive := fun s => (hx₀ s).1
  have hzero0 : N.steadyStateMap (N.fluxToRate hx₀_pos hv) x₀ 0 = 0 := by
    have hss : N.IsMassActionSteadyState (N.fluxToRate hx₀_pos hv) x₀ :=
      (N.isMassActionSteadyState_fluxToRate_iff hx₀_pos hv).mpr hstat
    simp only [steadyStateMap, reducedField, affineChart, map_zero, add_zero]
    rw [show N.massActionVectorField (N.fluxToRate hx₀_pos hv) x₀ = 0 from funext hss, map_zero]
  have hzero_mem : (0 : ClassCoord N) ∈ N.boxClassRegion x₀ U := by
    intro s; simpa [affineChart] using hx₀ s
  exact (N.boxDissipative_three_positiveSteadyStates_of_opposite_det_sign
    (N.fluxToRate hx₀_pos hv) hx₀ hupper hbd hreg hzero_mem hzero0 hopp).2

end Network

/-! ## Part 5: Concrete Non-Triangular 2D Coupled Bistable Mass-Action CRN (Non-Vacuity) -/

namespace NonTriangular2DExample

open AnalyticDegree

/-- Species: `0` (A) and `1` (B).
Reactions (`Fin 8`):
* `0`: `∅ → A` (rate 1)
* `1`: `A → ∅` (rate 5)
* `2`: `2B → A + 2B` (rate 5)
* `3`: `3A → 2A` (rate 1)
* `4`: `∅ → B` (rate 1)
* `5`: `B → ∅` (rate 5)
* `6`: `2A → 2A + B` (rate 5)
* `7`: `3B → 2B` (rate 1)

This yields the coupled non-triangular mass-action vector field
`F_0(x, y) = 1 - 5 x + 5 y^2 - x^3`, `F_1(x, y) = 1 - 5 y + 5 x^2 - y^3`. -/
def c0 : Complex (Fin 2) := ![0, 0]
def cA : Complex (Fin 2) := ![1, 0]
def cB : Complex (Fin 2) := ![0, 1]
def c2A : Complex (Fin 2) := ![2, 0]
def c3A : Complex (Fin 2) := ![3, 0]
def c2B : Complex (Fin 2) := ![0, 2]
def c3B : Complex (Fin 2) := ![0, 3]
def cA2B : Complex (Fin 2) := ![1, 2]
def c2AB : Complex (Fin 2) := ![2, 1]

def net : Network (Fin 2) where
  R := Fin 8
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := ![
    ⟨c0, cA⟩,     -- 0: ∅ → A
    ⟨cA, c0⟩,     -- 1: A → ∅
    ⟨c2B, cA2B⟩,  -- 2: 2B → A + 2B
    ⟨c3A, c2A⟩,   -- 3: 3A → 2A
    ⟨c0, cB⟩,     -- 4: ∅ → B
    ⟨cB, c0⟩,     -- 5: B → ∅
    ⟨c2A, c2AB⟩,  -- 6: 2A → 2A + B
    ⟨c3B, c2B⟩    -- 7: 3B → 2B
  ]

def rates : net.RateConstants where
  k := ![(1 : ℝ), 5, 5, 1, 1, 5, 5, 1]
  positive := fun (r : Fin 8) => by fin_cases r <;> norm_num

/-- Explicit closed form of the mass-action vector field of `net`. -/
theorem field_apply (x : Concentration (Fin 2)) :
    net.massActionVectorField rates x 0 = 1 - 5 * x 0 + 5 * (x 1) ^ 2 - (x 0) ^ 3 ∧
    net.massActionVectorField rates x 1 = 1 - 5 * x 1 + 5 * (x 0) ^ 2 - (x 1) ^ 3 := by
  constructor <;>
  · change (∑ r : Fin 8, rates.k r * (net.reaction r).source.massActionMonomial x *
      net.reactionVector r _) = _
    rw [Fin.sum_univ_eight]
    simp [Network.reactionVector, Complex.massActionMonomial, Fin.prod_univ_two,
      net, rates, c0, cA, cB, c2A, c3A, c2B, c3B, cA2B, c2AB]
    ring

/-- The stoichiometric subspace of `net` is the full 2D space `⊤`, so `net.stoichRank = 2`. -/
theorem stoichSubspace_eq_top : net.stoichSubspace = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h0 : net.reactionVector (0 : Fin 8) = Pi.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Network.reactionVector, net, c0, cA]
  have h4 : net.reactionVector (4 : Fin 8) = Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Network.reactionVector, net, c0, cB]
  have hv : v = v 0 • net.reactionVector (0 : Fin 8) + v 1 • net.reactionVector (4 : Fin 8) := by
    ext i; fin_cases i <;> simp [h0, h4]
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (net.reactionVector_mem_stoichSubspace (0 : Fin 8)))
    (Submodule.smul_mem _ _ (net.reactionVector_mem_stoichSubspace (4 : Fin 8)))

theorem stoichRank_eq_two : net.stoichRank = 2 := by
  unfold Network.stoichRank
  rw [stoichSubspace_eq_top, finrank_top, Module.finrank_fin_fun]

/-- The point `x* = (1, 1)` is a positive steady state of `(net, rates)`. -/
def xStar : Concentration (Fin 2) := ![1, 1]

theorem xStar_pos : xStar.Positive := fun i => by fin_cases i <;> norm_num [xStar]

theorem xStar_steadyState : net.IsMassActionSteadyState rates xStar := by
  intro i
  have hf := field_apply xStar
  fin_cases i
  · change net.massActionVectorField rates xStar 0 = 0
    rw [hf.1]; norm_num [xStar]
  · change net.massActionVectorField rates xStar 1 = 0
    rw [hf.2]; norm_num [xStar]

/-- Explicit ambient Jacobian of `(net, rates)` at any `x`: genuinely non-triangular with
off-diagonal entries `10 * x 1` and `10 * x 0`! -/
theorem jacobian_apply (x : Concentration (Fin 2)) :
    net.massActionJacobian rates x 0 0 = -5 - 3 * (x 0) ^ 2 ∧
    net.massActionJacobian rates x 0 1 = 10 * x 1 ∧
    net.massActionJacobian rates x 1 0 = 10 * x 0 ∧
    net.massActionJacobian rates x 1 1 = -5 - 3 * (x 1) ^ 2 := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (∑ r : Fin 8, rates.k r * massActionMonomialGrad (net.reaction r).source x _ *
      net.reactionVector r _) = _
    rw [Fin.sum_univ_eight]
    simp [massActionMonomialGrad, Network.reactionVector, he0, he1,
      net, rates, c0, cA, cB, c2A, c3A, c2B, c3B, cA2B, c2AB]
    ring

/-- The system is genuinely coupled (non-triangular) at `x* = (1, 1)`: both off-diagonal
Jacobian entries equal `10 ≠ 0`. -/
theorem nonTriangular_at_xStar :
    net.massActionJacobian rates xStar 0 1 = 10 ∧
    net.massActionJacobian rates xStar 1 0 = 10 := by
  have h := jacobian_apply xStar
  exact ⟨by rw [h.2.1]; norm_num [xStar], by rw [h.2.2.1]; norm_num [xStar]⟩

/-- Ambient Jacobian determinant formula at any `x`. -/
theorem jacobian_det (x : Concentration (Fin 2)) :
    (net.massActionJacobian rates x).det =
      (-5 - 3 * (x 0) ^ 2) * (-5 - 3 * (x 1) ^ 2) - (10 * x 1) * (10 * x 0) := by
  rw [Matrix.det_fin_two]
  have h := jacobian_apply x
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- At `x* = (1, 1)`, `det J(x*) = -36 < 0`, opposite to `(-1)^2 = +1`! -/
theorem jacobian_det_xStar : (net.massActionJacobian rates xStar).det = -36 := by
  rw [jacobian_det]
  norm_num [xStar]

/-- In full-rank (`stoichSubspace = ⊤`), the reduced Jacobian determinant equals the ambient
mass-action Jacobian determinant (since `stoichChart` and `stoichProj` are mutual inverses!). -/
lemma reducedJacobian_det_eq_ambient_det (y : Network.ClassCoord net) :
    (net.reducedJacobian rates xStar y).det =
      (net.massActionJacobian rates (net.affineChart xStar y)).det := by
  rw [← net.det_fderiv_steadyStateMap_eq_reducedJacobian_det]
  have hL : (fderiv ℝ (net.steadyStateMap rates xStar) y).toLinearMap =
      net.stoichProj.toLinearMap.comp
        ((net.massActionJacobianCLM rates (net.affineChart xStar y)).toLinearMap.comp
          net.stoichChart.toLinearMap) := by
    have hfd := (net.reducedField_hasFDerivAt rates xStar y).fderiv
    change (fderiv ℝ (net.reducedField rates xStar) y).toLinearMap = _
    rw [hfd]
    rfl
  rw [hL]
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin net.stoichRank → ℝ) :=
    { toLinearMap := net.stoichProj.toLinearMap
      invFun := net.stoichChart
      left_inv := fun v => net.stoichChart_stoichProj (by rw [stoichSubspace_eq_top]; trivial)
      right_inv := net.stoichProj_stoichChart }
  have hconj : net.stoichProj.toLinearMap.comp
      ((net.massActionJacobianCLM rates (net.affineChart xStar y)).toLinearMap.comp
        net.stoichChart.toLinearMap) =
      e.toLinearMap.comp
        ((net.massActionJacobianCLM rates (net.affineChart xStar y)).toLinearMap.comp
          e.symm.toLinearMap) := rfl
  rw [hconj, LinearMap.det_conj]
  have hmat : LinearMap.toMatrix'
      (net.massActionJacobianCLM rates (net.affineChart xStar y)).toLinearMap =
      net.massActionJacobian rates (net.affineChart xStar y) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, Network.massActionJacobianCLM,
      ContinuousLinearMap.coe_coe, Network.massActionJacobian]
    fin_cases j <;> simp [Fin.sum_univ_two]
  rw [← LinearMap.det_toMatrix', hmat]

/-- Upper box bound `U = (10, 10)` on which `net` is strictly inward on all four boundary faces! -/
def boxU : Fin 2 → ℝ := fun _ => 10

theorem box_inward_upper :
    ∀ x : Concentration (Fin 2), (∀ t, 0 ≤ x t ∧ x t ≤ boxU t) →
      ∀ s : Fin 2, x s = boxU s → net.massActionVectorField rates x s ≤ 0 := by
  intro x hx s hs
  have hf := field_apply x
  fin_cases s
  · change net.massActionVectorField rates x 0 ≤ 0
    have hs0 : x 0 = 10 := hs
    rw [hf.1, hs0]
    have hy0 : 0 ≤ x 1 := (hx 1).1
    have hy10 : x 1 ≤ 10 := (hx 1).2
    nlinarith
  · change net.massActionVectorField rates x 1 ≤ 0
    have hs1 : x 1 = 10 := hs
    rw [hf.2, hs1]
    have hx0 : 0 ≤ x 0 := (hx 0).1
    have hx10 : x 0 ≤ 10 := (hx 0).2
    nlinarith

theorem no_steadyState_on_boxFrontier :
    ∀ y ∈ frontier (net.boxClassRegion xStar boxU), net.steadyStateMap rates xStar y ≠ 0 := by
  intro y hy hzero
  have hss := (net.isMassActionSteadyState_affineChart_of_reducedField_eq_zero rates xStar hzero).2
  have hcl := net.closure_boxClassRegion_subset xStar boxU hy.1
  have hnot : y ∉ net.boxClassRegion xStar boxU := by
    have := hy.2; rwa [(net.isOpen_boxClassRegion xStar boxU).interior_eq] at this
  unfold Network.boxClassRegion at hnot
  simp only [Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hnot
  obtain ⟨s₀, hface⟩ := hnot
  have hf := field_apply (net.affineChart xStar y)
  have h0 : net.massActionVectorField rates (net.affineChart xStar y) 0 = 0 := hss 0
  have h1 : net.massActionVectorField rates (net.affineChart xStar y) 1 = 0 := hss 1
  fin_cases s₀
  · rcases hface with hlo | hhi
    · have hxeq : (net.affineChart xStar y) 0 = 0 := le_antisymm hlo (hcl 0).1
      rw [hf.1, hxeq] at h0
      nlinarith [sq_nonneg ((net.affineChart xStar y) 1)]
    · have hxeq : (net.affineChart xStar y) 0 = 10 := le_antisymm (hcl 0).2 hhi
      have hy0 : 0 ≤ (net.affineChart xStar y) 1 := (hcl 1).1
      have hy10 : (net.affineChart xStar y) 1 ≤ 10 := (hcl 1).2
      rw [hf.1, hxeq] at h0
      nlinarith
  · rcases hface with hlo | hhi
    · have hyeq : (net.affineChart xStar y) 1 = 0 := le_antisymm hlo (hcl 1).1
      rw [hf.2, hyeq] at h1
      nlinarith [sq_nonneg ((net.affineChart xStar y) 0)]
    · have hyeq : (net.affineChart xStar y) 1 = 10 := le_antisymm (hcl 1).2 hhi
      have hx0 : 0 ≤ (net.affineChart xStar y) 0 := (hcl 0).1
      have hx10 : (net.affineChart xStar y) 0 ≤ 10 := (hcl 0).2
      rw [hf.2, hyeq] at h1
      nlinarith

/-- Every steady state of `(net, rates)` in `(0, 10)^2` is regular (`det J ≠ 0`)! -/
theorem all_box_zeros_regular :
    ∀ y ∈ net.boxClassRegion xStar boxU, net.steadyStateMap rates xStar y = 0 →
      (net.reducedJacobian rates xStar y).det ≠ 0 := by
  intro y hy hzero
  rw [reducedJacobian_det_eq_ambient_det, jacobian_det]
  have hss := (net.isMassActionSteadyState_affineChart_of_reducedField_eq_zero rates xStar hzero).2
  have hf := field_apply (net.affineChart xStar y)
  set a := (net.affineChart xStar y) 0
  set b := (net.affineChart xStar y) 1
  have ha_pos : 0 < a := (hy 0).1
  have hb_pos : 0 < b := (hy 1).1
  have h0 : 1 - 5 * a + 5 * b ^ 2 - a ^ 3 = 0 := by rw [← hf.1]; exact hss 0
  have h1 : 1 - 5 * b + 5 * a ^ 2 - b ^ 3 = 0 := by rw [← hf.2]; exact hss 1
  -- Subtracting gives `(b - a) * (5 + 5*(a + b) + a^2 + a*b + b^2) = 0`, forcing `a = b`!
  have hdiff : (b - a) * (5 + 5 * (a + b) + a ^ 2 + a * b + b ^ 2) = 0 := by nlinarith
  have hpos_fac : 0 < 5 + 5 * (a + b) + a ^ 2 + a * b + b ^ 2 := by nlinarith
  have hab : a = b := by nlinarith
  rw [← hab] at h0 ⊢
  -- Factor `1 - 5*a + 5*a^2 - a^3 = (1 - a) * (a^2 - 4*a + 1) = 0`
  have hfac : (1 - a) * (a ^ 2 - 4 * a + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with ha1 | hquad
  · have : a = 1 := by linarith
    rw [this]; norm_num
  · -- When `a^2 = 4*a - 1`, `det = (-5 - 3*a^2)^2 - (10*a)^2 = (2*a + 2)*(22*a - 8) > 0`!
    have hdet_eq : (-5 - 3 * a ^ 2) * (-5 - 3 * a ^ 2) - 10 * a * (10 * a) =
        (5 + 3 * a ^ 2 - 10 * a) * (5 + 3 * a ^ 2 + 10 * a) := by ring
    rw [hdet_eq]
    have h1pos : 0 < 5 + 3 * a ^ 2 - 10 * a := by nlinarith
    have h2pos : 0 < 5 + 3 * a ^ 2 + 10 * a := by nlinarith
    exact (mul_pos h1pos h2pos).ne'

/-- **Headline Non-Vacuity Theorem (Closing `M9`, `S19`, `M13` on a non-triangular 2D CRN)**:
the coupled non-triangular 2-species mass-action CRN `(net, rates)` unconditionally has:
1. `analyticDegree = +1` and `localDegreeOn = +1` on `(0, 10)^2`,
2. **odd** number of positive steady states in `(0, 10)^2`,
3. **at least 3 distinct positive steady states** in `(0, 10)^2` (and hence `HasMultistationarityCapacity`). -/
theorem degree_odd_and_three_positiveSteadyStates :
    analyticDegree (net.steadyStateMap rates xStar) (net.boxClassRegion xStar boxU) 0 = 1 ∧
    localDegreeOn (net.steadyStateMap rates xStar) 0 (net.boxClassRegion xStar boxU)
      (net.boxDissipative_regular_zeros_finite rates no_steadyState_on_boxFrontier
        all_box_zeros_regular) = 1 ∧
    Odd (net.boxDissipative_regular_zeros_finite rates no_steadyState_on_boxFrontier
      all_box_zeros_regular).toFinset.card ∧
    3 ≤ (net.boxDissipative_regular_zeros_finite rates no_steadyState_on_boxFrontier
      all_box_zeros_regular).toFinset.card ∧
    net.HasMultistationarityCapacity := by
  have hx₀_box : ∀ s : Fin 2, 0 < xStar s ∧ xStar s < boxU s := fun s => by
    fin_cases s <;> norm_num [xStar, boxU]
  have hdeg_real := net.boxDissipative_analyticDegree_eq_neg_one_pow rates hx₀_box
    box_inward_upper no_steadyState_on_boxFrontier
  have hdeg_int := net.boxDissipative_localDegreeOn_eq_neg_one_pow rates hx₀_box
    box_inward_upper no_steadyState_on_boxFrontier all_box_zeros_regular
  have hodd := net.boxDissipative_card_zeros_odd rates hx₀_box
    box_inward_upper no_steadyState_on_boxFrontier all_box_zeros_regular
  have hzero0 : net.steadyStateMap rates xStar 0 = 0 := by
    simp only [Network.steadyStateMap, Network.reducedField, Network.affineChart,
      map_zero, add_zero]
    rw [show net.massActionVectorField rates xStar = 0 from funext xStar_steadyState, map_zero]
  have hmem0 : (0 : Network.ClassCoord net) ∈ net.boxClassRegion xStar boxU := by
    intro s; simpa [Network.affineChart] using hx₀_box s
  have hp2R : (-1 : ℝ) ^ net.stoichRank = 1 := by rw [stoichRank_eq_two]; norm_num
  have hp2Z : (-1 : ℤ) ^ net.stoichRank = 1 := by rw [stoichRank_eq_two]; norm_num
  have hopp : (-1 : ℝ) ^ net.stoichRank * (net.reducedJacobian rates xStar 0).det < 0 := by
    rw [hp2R, reducedJacobian_det_eq_ambient_det]
    have haff : net.affineChart xStar 0 = xStar := by simp [Network.affineChart]
    rw [haff, jacobian_det_xStar]
    norm_num
  obtain ⟨hcard3, x₁, x₂, _x₃, h12, _, _, hc1, hp1, hs1, hc2, hp2, hs2, _, _, _⟩ :=
    net.boxDissipative_three_positiveSteadyStates_of_opposite_det_sign rates hx₀_box
      box_inward_upper no_steadyState_on_boxFrontier all_box_zeros_regular hmem0 hzero0 hopp
  rw [hp2R] at hdeg_real
  rw [hp2Z] at hdeg_int
  exact ⟨hdeg_real, hdeg_int, hodd, hcard3, ⟨rates, xStar, x₁, x₂, ⟨hc1, hp1⟩, ⟨hc2, hp2⟩, hs1, hs2, h12⟩⟩

end NonTriangular2DExample

end CRNT
