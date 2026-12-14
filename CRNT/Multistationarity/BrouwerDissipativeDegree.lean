import CRNT.Equilibria.BrouwerSteadyState
import CRNT.Equilibria.CompatibilityClassGeometry
import CRNT.Geometry.ConservativeCompatibility
import CRNT.Multistationarity.DissipativeDegree1D
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Unconditional arbitrary-dimension Brouwer steady-state existence and triangular dissipative degree

This module advances leaves **M9** (Brouwer degree and steady-state existence) and **S19** (odd
parity of steady states) beyond rank one to arbitrary dimension:

## Part 1: Unconditional arbitrary-dimension Brouwer steady-state existence for CRNs

* `CRNT.Network.massActionVectorField_lower_bound_of_bounded`: on any bounded subset of the
  nonnegative orthant, there is a uniform constant `M ≥ 0` such that every coordinate of the
  mass-action vector field satisfies `F(x)_s ≥ -M * x_s` (because every negative term comes from
  a reaction consuming species `s` and hence carries a factor `x_s`).
* `CRNT.Network.exists_step_mapsTo_nonnegativeCompatibilityClass`: for any bounded nonnegative
  stoichiometric compatibility class `K`, there exists a step size `h > 0` such that the forward
  Euler map `x ↦ x + h • F(x)` maps `K` into itself.
* `CRNT.Network.exists_nonnegativeSteadyState_of_compact_nonnegativeClass`: **unconditional
  arbitrary-dimension Brouwer existence** of a nonnegative mass-action steady state in every
  nonempty compact nonnegative stoichiometric compatibility class.
* `CRNT.Network.exists_nonnegativeSteadyState_of_conservative`: **unconditional existence** of a
  nonnegative steady state in every nonempty nonnegative stoichiometric compatibility class of
  any conservative CRN, for all positive rate constants.
* `CRNT.Network.exists_positiveSteadyState_of_compact_noBoundary` and
  `CRNT.Network.exists_positiveSteadyState_of_conservative_noBoundary`: when boundary steady states
  are excluded from the class, the Brouwer steady state is strictly positive.
* `CRNT.Network.exists_nonnegativeSteadyState_of_boxDissipative` and
  `CRNT.Network.exists_positiveSteadyState_of_boxDissipative_inward`: arbitrary-dimension Brouwer
  existence for any CRN with a box-dissipative upper boundary (`x_s = U_s → F(x)_s ≤ 0`), using
  the mean value theorem on the `C^∞` mass-action vector field to obtain forward-invariance of
  the compact convex box-class.

## Part 2: Arbitrary-dimension triangular / cascade dissipative Brouwer degree `(-1)^n` & odd parity

For any `n`-dimensional lower-triangular (cascade / feed-forward / decoupled) differentiable
system `F : (Fin n → ℝ) → (Fin n → ℝ)` on a compact box `∏ i, [a i, b i]` whose 1D diagonal
slices are dissipative (`F(x[i ↦ a i])_i > 0`, `F(x[i ↦ b i])_i < 0`) and regular at all zeros:

* `CRNT.TriangularDegree.TriangularDissipativeSystem.zeros_finite`: the zero set in the box is
  unconditionally finite.
* `CRNT.TriangularDegree.TriangularDissipativeSystem.signedCount_eq_neg_one_pow`: the Brouwer
  signed zero count (weighted by the sign of the triangular Jacobian determinant `∏ i, dF x i`)
  is unconditionally `(-1 : ℤ) ^ n`, with no supplied class-degree hypothesis.
* `CRNT.TriangularDegree.TriangularDissipativeSystem.card_zeros_odd`: the number of zeros in the
  box is unconditionally odd for all `n : ℕ`.
* `CRNT.TriangularDegree.TriangularDissipativeSystem.exists_zero`: existence of an interior zero.
* `CRNT.TriangularDegree.TriangularDissipativeSystem.three_zeros_of_opposite_sign`: if any zero
  has Jacobian determinant sign opposite to `(-1)^n`, there are at least 3 distinct zeros.
* `CRNT.TriangularDegree.TriangularDissipativeSystem.homotopy_invariant`: any two `n`-dimensional
  triangular dissipative systems have the same signed degree `(-1)^n`, even across singular
  intermediate slices.
-/

open Filter Set Topology
open scoped BigOperators

namespace CRNT

/-! ## Part 1: Arbitrary-dimension Brouwer steady-state existence for mass-action CRNs -/

namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-- On a nonnegative box `∀ s, 0 ≤ x s ∧ x s ≤ B` (with `0 ≤ B`), if `src s ≥ 1` then the
mass-action monomial `∏ t, x t ^ src t` is bounded by `(max 1 B)^(∑ t, src t) * x s`. -/
private theorem monomial_le_mul_coord {x : Concentration S} {B : ℝ}
    (hx : x.Nonnegative) (hB : ∀ t : S, x t ≤ B)
    (c : Complex S) (s : S) (hs : 1 ≤ c s) :
    (∏ t : S, x t ^ c t) ≤ (max 1 B) ^ (∑ t : S, c t) * x s := by
  have hM1 : (1 : ℝ) ≤ max 1 B := le_max_left 1 B
  have hMB : B ≤ max 1 B := le_max_right 1 B
  have hM0 : (0 : ℝ) ≤ max 1 B := by linarith
  have hxt : ∀ t : S, x t ≤ max 1 B := fun t => (hB t).trans hMB
  rw [← Finset.mul_prod_erase Finset.univ (fun t => x t ^ c t) (Finset.mem_univ s)]
  have hcs : c s = (c s - 1) + 1 := (Nat.sub_add_cancel hs).symm
  have hpow_s : x s ^ c s = x s * x s ^ (c s - 1) := by
    conv_lhs => rw [hcs, pow_succ, mul_comm]
  rw [hpow_s, mul_assoc]
  have hprod_erase : (∏ t ∈ Finset.univ.erase s, x t ^ c t) ≤
      ∏ t ∈ Finset.univ.erase s, (max 1 B) ^ c t := by
    induction Finset.univ.erase s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (pow_le_pow_left₀ (hx a) (hxt a) _) ih
        (Finset.prod_nonneg fun u _ => pow_nonneg (hx u) _)
        (pow_nonneg hM0 _)
  have hpow_s' : x s ^ (c s - 1) ≤ (max 1 B) ^ (c s - 1) :=
    pow_le_pow_left₀ (hx s) (hxt s) _
  have hmul_le : x s ^ (c s - 1) * (∏ t ∈ Finset.univ.erase s, x t ^ c t) ≤
      (max 1 B) ^ (c s - 1) * (∏ t ∈ Finset.univ.erase s, (max 1 B) ^ c t) :=
    mul_le_mul hpow_s' hprod_erase
      (Finset.prod_nonneg fun t _ => pow_nonneg (hx t) _)
      (pow_nonneg hM0 _)
  have hprod_eq : (max 1 B) ^ (c s - 1) * (∏ t ∈ Finset.univ.erase s, (max 1 B) ^ c t) =
      (max 1 B) ^ ((c s - 1) + ∑ t ∈ Finset.univ.erase s, c t) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hsum_le : (c s - 1) + ∑ t ∈ Finset.univ.erase s, c t ≤ ∑ t : S, c t := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ s)]
    omega
  have hpow_mono : (max 1 B) ^ ((c s - 1) + ∑ t ∈ Finset.univ.erase s, c t) ≤
      (max 1 B) ^ (∑ t : S, c t) :=
    pow_le_pow_right₀ hM1 hsum_le
  have hcomb : x s ^ (c s - 1) * (∏ t ∈ Finset.univ.erase s, x t ^ c t) ≤
      (max 1 B) ^ (∑ t : S, c t) := hmul_le.trans (hprod_eq ▸ hpow_mono)
  calc x s * (x s ^ (c s - 1) * ∏ t ∈ Finset.univ.erase s, x t ^ c t)
      ≤ x s * (max 1 B) ^ (∑ t : S, c t) :=
        mul_le_mul_of_nonneg_left hcomb (hx s)
    _ = (max 1 B) ^ (∑ t : S, c t) * x s := mul_comm _ _

/-- **Uniform linear lower bound on the mass-action vector field on bounded nonnegative sets.**
On any subset `K` of the nonnegative orthant with uniform coordinate bound `B`, there exists
`M ≥ 0` such that `F(x)_s ≥ -M * x_s` for every `x ∈ K` and every species `s`. -/
theorem massActionVectorField_lower_bound_of_bounded
    (N : Network S) (κ : N.RateConstants) {K : Set (Concentration S)} {B : ℝ}
    (hnonneg : ∀ x ∈ K, x.Nonnegative) (hB : ∀ x ∈ K, ∀ s : S, x s ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ s : S, -(M * x s) ≤ N.massActionVectorField κ x s := by
  let M : ℝ := ∑ r : N.R, ∑ s : S,
    κ.k r * ((N.reaction r).source s : ℝ) * (max 1 B) ^ (∑ t : S, (N.reaction r).source t)
  have hM0 : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro r _
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (mul_nonneg (κ.positive r).le (Nat.cast_nonneg _))
      (pow_nonneg (le_trans zero_le_one (le_max_left 1 B)) _)
  refine ⟨M, hM0, fun x hx s => ?_⟩
  rw [Network.massActionVectorField_apply]
  have hterm : ∀ r : N.R,
      -(κ.k r * ((N.reaction r).source s : ℝ) *
          (max 1 B) ^ (∑ t : S, (N.reaction r).source t) * x s) ≤
        N.massActionRate κ r x * N.reactionVector r s := by
    intro r
    rw [Network.massActionRate, Complex.massActionMonomial, Network.reactionVector_apply]
    have hrate_nonneg : 0 ≤ κ.k r * ∏ t : S, x t ^ (N.reaction r).source t :=
      mul_nonneg (κ.positive r).le (Finset.prod_nonneg fun t _ => pow_nonneg (hnonneg x hx t) _)
    by_cases hsrc : (N.reaction r).source s = 0
    · rw [hsrc]
      simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, sub_zero]
      exact mul_nonneg hrate_nonneg (Nat.cast_nonneg _)
    · have hge1 : 1 ≤ (N.reaction r).source s := Nat.pos_of_ne_zero hsrc
      have hmon := monomial_le_mul_coord (hnonneg x hx) (hB x hx) (N.reaction r).source s hge1
      have hprod_nonneg : 0 ≤ κ.k r * (∏ t : S, x t ^ (N.reaction r).source t) *
          ((N.reaction r).target s : ℝ) :=
        mul_nonneg hrate_nonneg (Nat.cast_nonneg _)
      have hsub_le : κ.k r * (∏ t : S, x t ^ (N.reaction r).source t) *
          ((N.reaction r).source s : ℝ) ≤
          κ.k r * ((N.reaction r).source s : ℝ) *
            (max 1 B) ^ (∑ t : S, (N.reaction r).source t) * x s := by
        have h1 : κ.k r * ((N.reaction r).source s : ℝ) *
            (∏ t : S, x t ^ (N.reaction r).source t) ≤
            κ.k r * ((N.reaction r).source s : ℝ) *
              ((max 1 B) ^ (∑ t : S, (N.reaction r).source t) * x s) :=
          mul_le_mul_of_nonneg_left hmon (mul_nonneg (κ.positive r).le (Nat.cast_nonneg _))
        linarith
      linarith
  have hsum_rxn : ∑ r : N.R,
      -(κ.k r * ((N.reaction r).source s : ℝ) *
          (max 1 B) ^ (∑ t : S, (N.reaction r).source t) * x s) ≤
      ∑ r : N.R, N.massActionRate κ r x * N.reactionVector r s :=
    Finset.sum_le_sum fun r _ => hterm r
  have hsingle : ∀ r : N.R,
      κ.k r * ((N.reaction r).source s : ℝ) *
          (max 1 B) ^ (∑ t : S, (N.reaction r).source t) ≤
        ∑ s' : S, κ.k r * ((N.reaction r).source s' : ℝ) *
          (max 1 B) ^ (∑ t : S, (N.reaction r).source t) := fun r =>
    Finset.single_le_sum
      (fun s' _ => mul_nonneg (mul_nonneg (κ.positive r).le (Nat.cast_nonneg _))
        (pow_nonneg (le_trans zero_le_one (le_max_left 1 B)) _))
      (Finset.mem_univ s)
  have hM_ge : ∑ r : N.R,
      κ.k r * ((N.reaction r).source s : ℝ) *
        (max 1 B) ^ (∑ t : S, (N.reaction r).source t) ≤ M :=
    Finset.sum_le_sum fun r _ => hsingle r
  have hMx : (∑ r : N.R,
      κ.k r * ((N.reaction r).source s : ℝ) *
        (max 1 B) ^ (∑ t : S, (N.reaction r).source t) * x s) ≤ M * x s := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hM_ge (hnonneg x hx s)
  rw [Finset.sum_neg_distrib] at hsum_rxn
  linarith

/-- Every mass-action vector field value lies in the stoichiometric subspace. -/
private theorem massActionVectorField_mem_stoichSubspace
    (N : Network S) (κ : N.RateConstants) (x : Concentration S) :
    N.massActionVectorField κ x ∈ N.stoichSubspace := by
  have heq : N.massActionVectorField κ x =
      ∑ r : N.R, N.massActionRate κ r x • N.reactionVector r := by
    ext s
    rw [Network.massActionVectorField_apply, Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (N.reactionVector_mem_stoichSubspace r)

/-- **Forward Euler self-map on any bounded nonnegative stoichiometric compatibility class.**
There exists a step size `h > 0` such that `x ↦ x + h • F(x)` preserves
`N.nonnegativeCompatibilityClass x₀`. -/
theorem exists_step_mapsTo_nonnegativeCompatibilityClass
    (N : Network S) (κ : N.RateConstants) (x₀ : Concentration S)
    (hbdd : Bornology.IsBounded (N.nonnegativeCompatibilityClass x₀)) :
    ∃ h : ℝ, 0 < h ∧
      Set.MapsTo (fun x => x + h • N.massActionVectorField κ x)
        (N.nonnegativeCompatibilityClass x₀) (N.nonnegativeCompatibilityClass x₀) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hcoord : ∀ x ∈ N.nonnegativeCompatibilityClass x₀, ∀ s : S, x s ≤ B := by
    intro x hx s
    have hnorm := hB x hx
    have hle : ‖x s‖ ≤ ‖x‖ := norm_le_pi_norm x s
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 s)] at hle
    exact hle.trans hnorm
  obtain ⟨M, hM0, hlower⟩ :=
    N.massActionVectorField_lower_bound_of_bounded κ
      (K := N.nonnegativeCompatibilityClass x₀) (fun _ hx => hx.2) hcoord
  let h : ℝ := 1 / (M + 1)
  have hh_pos : 0 < h := one_div_pos.mpr (by linarith)
  have hhM : h * M ≤ 1 := by
    dsimp [h]
    rw [one_div_mul_eq_div, div_le_one (by linarith)]
    linarith
  refine ⟨h, hh_pos, fun x hx => ?_⟩
  refine ⟨?_, ?_⟩
  · -- Stoichiometric compatibility: `(x + h • F x) - x₀ = (x - x₀) + h • F x ∈ stoichSubspace`
    change (x + h • N.massActionVectorField κ x) - x₀ ∈ N.stoichSubspace
    have hsub : (x + h • N.massActionVectorField κ x) - x₀ =
        (x - x₀) + h • N.massActionVectorField κ x := by abel
    rw [hsub]
    exact Submodule.add_mem _ hx.1
      (Submodule.smul_mem _ h (N.massActionVectorField_mem_stoichSubspace κ x))
  · -- Nonnegativity: `x s + h * F(x)_s ≥ (1 - h * M) * x s ≥ 0`
    intro s
    have hlow := hlower x hx s
    have hxs := hx.2 s
    change 0 ≤ x s + h * N.massActionVectorField κ x s
    have h1 : -(h * M * x s) ≤ h * N.massActionVectorField κ x s := by
      have := mul_le_mul_of_nonneg_left hlow hh_pos.le
      linarith
    have h2 : 0 ≤ (1 - h * M) * x s := mul_nonneg (by linarith) hxs
    linarith

/-- **Unconditional arbitrary-dimension Brouwer steady-state existence on compact classes.**
Every nonempty compact nonnegative stoichiometric compatibility class contains at least one
nonnegative mass-action steady state, for any network and any positive rate constants. -/
theorem exists_nonnegativeSteadyState_of_compact_nonnegativeClass
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Nonnegative)
    (hcomp : IsCompact (N.nonnegativeCompatibilityClass x₀)) :
    ∃ x ∈ N.nonnegativeCompatibilityClass x₀, N.IsMassActionSteadyState κ x := by
  have hne : (N.nonnegativeCompatibilityClass x₀).Nonempty :=
    ⟨x₀, show x₀ - x₀ ∈ N.stoichSubspace by simp, hx₀⟩
  have hconv : Convex ℝ (N.nonnegativeCompatibilityClass x₀) :=
    N.nonnegativeCompatibilityClass_isConvex x₀
  obtain ⟨h, hh_pos, hmaps⟩ :=
    N.exists_step_mapsTo_nonnegativeCompatibilityClass κ x₀ hcomp.isBounded
  let v : Concentration S → Concentration S := fun x => -(h • N.massActionVectorField κ x)
  have hv_cont : ContinuousOn v (N.nonnegativeCompatibilityClass x₀) :=
    (((N.massActionVectorField_contDiff κ (n := 1)).continuous.const_smul h).neg).continuousOn
  have hv_maps : Set.MapsTo (fun x => x - v x)
      (N.nonnegativeCompatibilityClass x₀) (N.nonnegativeCompatibilityClass x₀) := by
    intro x hx
    change x - v x ∈ N.nonnegativeCompatibilityClass x₀
    have hrew : x - v x = x + h • N.massActionVectorField κ x := by
      simp [v, sub_neg_eq_add]
    rw [hrew]
    exact hmaps hx
  obtain ⟨x, hxK, hvx⟩ := CRNT.Analysis.exists_zero_of_displacement_mapsTo_concentration
    hne hconv hcomp v hv_cont hv_maps
  refine ⟨x, hxK, fun s => ?_⟩
  have hs : -(h * N.massActionVectorField κ x s) = 0 := by
    simpa [v, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvx s
  have hmul : h * N.massActionVectorField κ x s = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hh_pos.ne'

/-- **Unconditional arbitrary-dimension Brouwer steady-state existence for conservative CRNs.**
In every conservative chemical reaction network, every nonempty nonnegative stoichiometric
compatibility class contains a nonnegative mass-action steady state. -/
theorem exists_nonnegativeSteadyState_of_conservative
    (N : Network S) (hcons : N.IsConservative) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Nonnegative) :
    ∃ x ∈ N.nonnegativeCompatibilityClass x₀, N.IsMassActionSteadyState κ x := by
  obtain ⟨w, hw⟩ := hcons
  exact N.exists_nonnegativeSteadyState_of_compact_nonnegativeClass κ hx₀
    (N.isCompact_nonnegativeCompatibilityClass_of_strictPSemiflow hw hx₀)

/-- **Unconditional positive steady-state existence on compact boundary-free classes.**
If a nonempty compact nonnegative stoichiometric compatibility class contains no boundary
steady states, it contains a strictly positive mass-action steady state. -/
theorem exists_positiveSteadyState_of_compact_noBoundary
    (N : Network S) (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Nonnegative)
    (hcomp : IsCompact (N.nonnegativeCompatibilityClass x₀))
    (hnoBdry : ∀ x ∈ N.nonnegativeCompatibilityClass x₀,
      N.IsMassActionSteadyState κ x → x.Positive) :
    ∃ x ∈ N.positiveCompatibilityClass x₀, N.IsMassActionSteadyState κ x := by
  obtain ⟨x, hxK, hss⟩ := N.exists_nonnegativeSteadyState_of_compact_nonnegativeClass κ hx₀ hcomp
  exact ⟨x, ⟨hxK.1, hnoBdry x hxK hss⟩, hss⟩

/-- **Unconditional positive steady-state existence for conservative boundary-free classes.** -/
theorem exists_positiveSteadyState_of_conservative_noBoundary
    (N : Network S) (hcons : N.IsConservative) (κ : N.RateConstants)
    {x₀ : Concentration S} (hx₀ : x₀.Nonnegative)
    (hnoBdry : ∀ x ∈ N.nonnegativeCompatibilityClass x₀,
      N.IsMassActionSteadyState κ x → x.Positive) :
    ∃ x ∈ N.positiveCompatibilityClass x₀, N.IsMassActionSteadyState κ x := by
  obtain ⟨w, hw⟩ := hcons
  exact N.exists_positiveSteadyState_of_compact_noBoundary κ hx₀
    (N.isCompact_nonnegativeCompatibilityClass_of_strictPSemiflow hw hx₀) hnoBdry

/-- **Arbitrary-dimension Brouwer steady-state existence for box-dissipative CRNs.**
If `Box = {x | ∀ s, 0 ≤ x s ∧ x s ≤ U s}` is a compact coordinate box containing `x₀` and the
mass-action field points inward on every upper face of `Box` (`x ∈ Box → x s = U s → F(x)_s ≤ 0`),
then `K = N.nonnegativeCompatibilityClass x₀ ∩ {x | ∀ s, x s ≤ U s}` contains a nonnegative
mass-action steady state. -/
theorem exists_nonnegativeSteadyState_of_boxDissipative
    (N : Network S) (κ : N.RateConstants) {x₀ U : Concentration S}
    (hx₀_nonneg : x₀.Nonnegative) (hx₀_le : ∀ s : S, x₀ s ≤ U s)
    (hupper : ∀ x : Concentration S, (∀ t : S, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s : S, x s = U s → N.massActionVectorField κ x s ≤ 0) :
    ∃ x ∈ N.nonnegativeCompatibilityClass x₀,
      (∀ s : S, x s ≤ U s) ∧ N.IsMassActionSteadyState κ x := by
  let Box : Set (Concentration S) := {x | ∀ s : S, 0 ≤ x s ∧ x s ≤ U s}
  let K : Set (Concentration S) := N.nonnegativeCompatibilityClass x₀ ∩ {x | ∀ s : S, x s ≤ U s}
  have hK_sub_Box : K ⊆ Box := fun x hx s => ⟨hx.1.2 s, hx.2 s⟩
  have hBox_eq : Box = Set.pi Set.univ (fun s => Set.Icc (0 : ℝ) (U s)) := by
    ext x
    simp only [Box, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hBox_compact : IsCompact Box := by
    rw [hBox_eq]
    exact isCompact_univ_pi fun s => isCompact_Icc
  have hK_closed : IsClosed K := by
    refine (N.isClosed_nonnegativeCompatibilityClass x₀).inter ?_
    have : {x : Concentration S | ∀ s : S, x s ≤ U s} = ⋂ s : S, {x | x s ≤ U s} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun s => isClosed_le (continuous_apply s) continuous_const
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed hK_sub_Box
  have hK_ne : K.Nonempty := ⟨x₀, ⟨show x₀ - x₀ ∈ N.stoichSubspace by simp, hx₀_nonneg⟩, hx₀_le⟩
  have hK_conv : Convex ℝ K := by
    refine (N.nonnegativeCompatibilityClass_isConvex x₀).inter ?_
    intro x hx y hy a b ha hb hab s
    change a * x s + b * y s ≤ U s
    have h1 : a * x s ≤ a * U s := mul_le_mul_of_nonneg_left (hx s) ha
    have h2 : b * y s ≤ b * U s := mul_le_mul_of_nonneg_left (hy s) hb
    linarith [show a * U s + b * U s = U s by rw [← add_mul, hab, one_mul]]
  -- Uniform coordinate upper bound `B = ∑ s, U s` on `Box`
  let B : ℝ := ∑ s : S, U s
  have hU_nonneg : ∀ s : S, 0 ≤ U s := fun s => (hx₀_nonneg s).trans (hx₀_le s)
  have hcoord : ∀ x ∈ K, ∀ s : S, x s ≤ B := fun x hx s =>
    (hx.2 s).trans (Finset.single_le_sum (fun t _ => hU_nonneg t) (Finset.mem_univ s))
  obtain ⟨M, hM0, hlower⟩ :=
    N.massActionVectorField_lower_bound_of_bounded κ (K := K) (fun _ hx => hx.1.2) hcoord
  -- Uniform Lipschitz constant `L` of `N.massActionVectorField κ` on compact `Box`
  have hC1 : ContDiff ℝ 1 (N.massActionVectorField κ) := N.massActionVectorField_contDiff κ
  have hderiv_cont : Continuous (fun x => ‖fderiv ℝ (N.massActionVectorField κ) x‖) :=
    (hC1.continuous_fderiv one_ne_zero).norm
  have hBox_ne : Box.Nonempty := ⟨x₀, fun s => ⟨hx₀_nonneg s, hx₀_le s⟩⟩
  obtain ⟨x_max, _, hx_max⟩ := hBox_compact.exists_isMaxOn hBox_ne hderiv_cont.continuousOn
  let L : ℝ := ‖fderiv ℝ (N.massActionVectorField κ) x_max‖
  have hL0 : 0 ≤ L := norm_nonneg _
  have hBox_conv : Convex ℝ Box := by
    rw [hBox_eq]
    exact convex_pi fun s _ => convex_Icc (0 : ℝ) (U s)
  have hlip : ∀ x ∈ Box, ∀ y ∈ Box,
      ‖N.massActionVectorField κ x - N.massActionVectorField κ y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hdiff : ∀ z ∈ Box, DifferentiableAt ℝ (N.massActionVectorField κ) z :=
      fun z _ => (hC1.differentiable one_ne_zero).differentiableAt
    have hbound : ∀ z ∈ Box, ‖fderiv ℝ (N.massActionVectorField κ) z‖ ≤ L :=
      fun z hz => hx_max hz
    simpa [dist_eq_norm] using
      hBox_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx
  -- Choose step size `h = 1 / (M + L + 1)`
  let h : ℝ := 1 / (M + L + 1)
  have hh_pos : 0 < h := one_div_pos.mpr (by linarith)
  have hhM : h * M ≤ 1 := by
    dsimp [h]; rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
  have hhL : h * L ≤ 1 := by
    dsimp [h]; rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
  -- Forward Euler maps `K` into `K`
  have hmaps : Set.MapsTo (fun x => x + h • N.massActionVectorField κ x) K K := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (x + h • N.massActionVectorField κ x) - x₀ ∈ N.stoichSubspace
      have hsub : (x + h • N.massActionVectorField κ x) - x₀ =
          (x - x₀) + h • N.massActionVectorField κ x := by abel
      rw [hsub]
      exact Submodule.add_mem _ hx.1.1
        (Submodule.smul_mem _ h (N.massActionVectorField_mem_stoichSubspace κ x))
    · intro s
      have hlow := hlower x hx s
      have hxs := hx.1.2 s
      change 0 ≤ x s + h * N.massActionVectorField κ x s
      have h1 : -(h * M * x s) ≤ h * N.massActionVectorField κ x s := by
        have := mul_le_mul_of_nonneg_left hlow hh_pos.le
        linarith
      have h2 : 0 ≤ (1 - h * M) * x s := mul_nonneg (by linarith) hxs
      linarith
    · intro s
      -- Compare `x` with `y = Function.update x s (U s) ∈ Box`
      let y : Concentration S := Function.update x s (U s)
      have hy_Box : y ∈ Box := by
        intro t
        by_cases ht : t = s
        · subst ht; simp [y, hU_nonneg]
        · simp [y, ht, (hK_sub_Box hx t).1, (hK_sub_Box hx t).2]
      have hys : y s = U s := by simp [y]
      have hFy_le : N.massActionVectorField κ y s ≤ 0 := hupper y hy_Box s hys
      have hnorm_xy : ‖x - y‖ ≤ U s - x s := by
        rw [pi_norm_le_iff_of_nonneg (by linarith [hx.2 s])]
        intro t
        by_cases ht : t = s
        · subst ht
          simp only [Pi.sub_apply, hys, Real.norm_eq_abs, abs_sub_comm]
          rw [abs_of_nonneg (by linarith [hx.2 t])]
        · simp [y, ht, Pi.sub_apply, sub_self, norm_zero, sub_nonneg.mpr (hx.2 s)]
      have hdiff_s : N.massActionVectorField κ x s - N.massActionVectorField κ y s ≤
          L * (U s - x s) := by
        have h1 : N.massActionVectorField κ x s - N.massActionVectorField κ y s ≤
            ‖N.massActionVectorField κ x - N.massActionVectorField κ y‖ := by
          calc N.massActionVectorField κ x s - N.massActionVectorField κ y s
              ≤ |(N.massActionVectorField κ x - N.massActionVectorField κ y) s| := le_abs_self _
            _ = ‖(N.massActionVectorField κ x - N.massActionVectorField κ y) s‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖N.massActionVectorField κ x - N.massActionVectorField κ y‖ :=
                norm_le_pi_norm _ s
        exact h1.trans ((hlip x (hK_sub_Box hx) y hy_Box).trans
          (mul_le_mul_of_nonneg_left hnorm_xy hL0))
      have hFx_le : N.massActionVectorField κ x s ≤ L * (U s - x s) := by linarith
      change x s + h * N.massActionVectorField κ x s ≤ U s
      have hstep : h * N.massActionVectorField κ x s ≤ h * L * (U s - x s) := by
        have := mul_le_mul_of_nonneg_left hFx_le hh_pos.le
        linarith
      have hrem : h * L * (U s - x s) ≤ U s - x s := by
        have := mul_le_mul_of_nonneg_right hhL (sub_nonneg.mpr (hx.2 s))
        linarith
      linarith
  -- Apply Brouwer's fixed-point theorem to `v = -h • F`
  let v : Concentration S → Concentration S := fun x => -(h • N.massActionVectorField κ x)
  have hv_cont : ContinuousOn v K :=
    (((N.massActionVectorField_contDiff κ (n := 1)).continuous.const_smul h).neg).continuousOn
  have hv_maps : Set.MapsTo (fun x => x - v x) K K := by
    intro x hx
    change x - v x ∈ K
    have hrew : x - v x = x + h • N.massActionVectorField κ x := by
      simp [v, sub_neg_eq_add]
    rw [hrew]
    exact hmaps hx
  obtain ⟨x, hxK, hvx⟩ := CRNT.Analysis.exists_zero_of_displacement_mapsTo_concentration
    hK_ne hK_conv hK_compact v hv_cont hv_maps
  refine ⟨x, hxK.1, hxK.2, fun s => ?_⟩
  have hs : -(h * N.massActionVectorField κ x s) = 0 := by
    simpa [v, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvx s
  exact (mul_eq_zero.mp (by linarith : h * N.massActionVectorField κ x s = 0)).resolve_left
    hh_pos.ne'

/-- **Unconditional positive steady-state existence for box-dissipative inward-boundary CRNs.**
When the mass-action field is strictly inward on the zero faces (`x s = 0 → 0 < F(x)_s`, e.g.,
for any fully open network) and inward on the upper box faces (`x s = U s → F(x)_s ≤ 0`), there
exists a strictly positive mass-action steady state in the class. -/
theorem exists_positiveSteadyState_of_boxDissipative_inward
    (N : Network S) (κ : N.RateConstants) {x₀ U : Concentration S}
    (hx₀_nonneg : x₀.Nonnegative) (hx₀_le : ∀ s : S, x₀ s ≤ U s)
    (hlower_strict : ∀ x : Concentration S, x.Nonnegative →
      ∀ s : S, x s = 0 → 0 < N.massActionVectorField κ x s)
    (hupper : ∀ x : Concentration S, (∀ t : S, 0 ≤ x t ∧ x t ≤ U t) →
      ∀ s : S, x s = U s → N.massActionVectorField κ x s ≤ 0) :
    ∃ x ∈ N.positiveCompatibilityClass x₀,
      (∀ s : S, x s ≤ U s) ∧ N.IsMassActionSteadyState κ x := by
  obtain ⟨x, hxK, hxU, hss⟩ :=
    N.exists_nonnegativeSteadyState_of_boxDissipative κ hx₀_nonneg hx₀_le hupper
  have hx_pos : x.Positive := by
    intro s
    rcases eq_or_lt_of_le (hxK.2 s) with h0 | hpos
    · exfalso
      have hgt := hlower_strict x hxK.2 s h0.symm
      rw [hss s] at hgt
      exact lt_irrefl 0 hgt
    · exact hpos
  exact ⟨x, ⟨hxK.1, hx_pos⟩, hxU, hss⟩

end Network

/-! ## Part 2: Arbitrary-dimension triangular / cascade dissipative Brouwer degree `(-1)^n` & odd parity -/

namespace TriangularDegree

/-- The closed `n`-dimensional box `∏ i, [a i, b i]`. -/
def box {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)}

/-- An `n`-dimensional lower-triangular (cascade / feed-forward) dissipative differentiable system
on a compact box `∏ i, [a i, b i]`. Each component `F x i` depends only on `x j` for `j ≤ i`,
is differentiable along its diagonal coordinate `x i` with derivative `dF x i`, is regular at all
zeros in the box (`dF x i ≠ 0`), and satisfies the dissipative boundary conditions
`F(x[i ↦ a i])_i > 0` and `F(x[i ↦ b i])_i < 0`. -/
structure TriangularDissipativeSystem (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  hab : ∀ i : Fin n, a i < b i
  F : (Fin n → ℝ) → (Fin n → ℝ)
  dF : (Fin n → ℝ) → (Fin n → ℝ)
  triangular : ∀ x y : Fin n → ℝ, ∀ i : Fin n,
    (∀ j : Fin n, j ≤ i → x j = y j) → F x i = F y i
  dF_triangular : ∀ x y : Fin n → ℝ, ∀ i : Fin n,
    (∀ j : Fin n, j ≤ i → x j = y j) → dF x i = dF y i
  hasDerivAt_diag : ∀ x ∈ box a b, ∀ i : Fin n,
    HasDerivAt (fun t => F (Function.update x i t) i) (dF x i) (x i)
  dissipative_left : ∀ x ∈ box a b, ∀ i : Fin n,
    0 < F (Function.update x i (a i)) i
  dissipative_right : ∀ x ∈ box a b, ∀ i : Fin n,
    F (Function.update x i (b i)) i < 0
  regular : ∀ x ∈ box a b, (∀ i : Fin n, F x i = 0) → ∀ i : Fin n, dF x i ≠ 0

namespace TriangularDissipativeSystem

/-- The set of zeros of a triangular dissipative system in its box. -/
def zeroSet {n : ℕ} (sys : TriangularDissipativeSystem n) : Set (Fin n → ℝ) :=
  {x ∈ box sys.a sys.b | ∀ i : Fin n, sys.F x i = 0}

/-- The signed orientation of the triangular Jacobian determinant `∏ i, dF x i` at `x`:
`+1` if `0 < ∏ i, dF x i` and `-1` otherwise. -/
noncomputable def detSign {n : ℕ} (sys : TriangularDissipativeSystem n) (x : Fin n → ℝ) : ℤ :=
  if 0 < ∏ i : Fin n, sys.dF x i then 1 else -1

/-- For `n + 1`, restrict a triangular dissipative system to its first `n` coordinates by padding
the last coordinate with `a (Fin.last n)`. -/
def init {n : ℕ} (sys : TriangularDissipativeSystem (n + 1)) :
    TriangularDissipativeSystem n where
  a := fun i => sys.a i.castSucc
  b := fun i => sys.b i.castSucc
  hab := fun i => sys.hab i.castSucc
  F := fun y i => sys.F (Fin.snoc y (sys.a (Fin.last n))) i.castSucc
  dF := fun y i => sys.dF (Fin.snoc y (sys.a (Fin.last n))) i.castSucc
  triangular := fun y₁ y₂ i h => by
    apply sys.triangular
    intro j hj
    cases j using Fin.lastCases with
    | last =>
      exfalso
      exact not_lt.mpr hj (Fin.castSucc_lt_last i)
    | cast j' =>
      simpa [Fin.snoc_castSucc] using h j' (Fin.castSucc_le_castSucc_iff.mp hj)
  dF_triangular := fun y₁ y₂ i h => by
    apply sys.dF_triangular
    intro j hj
    cases j using Fin.lastCases with
    | last =>
      exfalso
      exact not_lt.mpr hj (Fin.castSucc_lt_last i)
    | cast j' =>
      simpa [Fin.snoc_castSucc] using h j' (Fin.castSucc_le_castSucc_iff.mp hj)
  hasDerivAt_diag := fun y hy i => by
    have hsnoc_mem : Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n)) ∈ box sys.a sys.b := by
      intro j
      cases j using Fin.lastCases with
      | last =>
        exact ⟨by simp [Fin.snoc_last], by simp [Fin.snoc_last, (sys.hab (Fin.last n)).le]⟩
      | cast j' =>
        simpa [Fin.snoc_castSucc] using hy j'
    have hupd : ∀ t : ℝ,
        Fin.snoc (α := fun _ => ℝ) (Function.update y i t) (sys.a (Fin.last n)) =
          Function.update (Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n))) i.castSucc t := by
      intro t
      ext j
      cases j using Fin.lastCases with
      | last =>
        simp [Fin.snoc_last, Function.update, (Fin.castSucc_ne_last i).symm]
      | cast j' =>
        by_cases hji : j' = i
        · subst hji; simp [Fin.snoc_castSucc]
        · have hne : j'.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective _ h)
          simp [Fin.snoc_castSucc, Function.update, hji, hne]
    have hderiv := sys.hasDerivAt_diag (Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n))) hsnoc_mem i.castSucc
    simp only [Fin.snoc_castSucc] at hderiv
    simpa only [hupd] using hderiv
  dissipative_left := fun y hy i => by
    have hsnoc_mem : Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n)) ∈ box sys.a sys.b := by
      intro j
      cases j using Fin.lastCases with
      | last => exact ⟨by simp [Fin.snoc_last], by simp [Fin.snoc_last, (sys.hab (Fin.last n)).le]⟩
      | cast j' => simpa [Fin.snoc_castSucc] using hy j'
    have hupd : Fin.snoc (α := fun _ => ℝ) (Function.update y i (sys.a i.castSucc)) (sys.a (Fin.last n)) =
        Function.update (Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n))) i.castSucc (sys.a i.castSucc) := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [Fin.snoc_last, Function.update, (Fin.castSucc_ne_last i).symm]
      | cast j' =>
        by_cases hji : j' = i
        · subst hji; simp [Fin.snoc_castSucc]
        · have hne : j'.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective _ h)
          simp [Fin.snoc_castSucc, Function.update, hji, hne]
    rw [hupd]
    exact sys.dissipative_left _ hsnoc_mem i.castSucc
  dissipative_right := fun y hy i => by
    have hsnoc_mem : Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n)) ∈ box sys.a sys.b := by
      intro j
      cases j using Fin.lastCases with
      | last => exact ⟨by simp [Fin.snoc_last], by simp [Fin.snoc_last, (sys.hab (Fin.last n)).le]⟩
      | cast j' => simpa [Fin.snoc_castSucc] using hy j'
    have hupd : Fin.snoc (α := fun _ => ℝ) (Function.update y i (sys.b i.castSucc)) (sys.a (Fin.last n)) =
        Function.update (Fin.snoc (α := fun _ => ℝ) y (sys.a (Fin.last n))) i.castSucc (sys.b i.castSucc) := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [Fin.snoc_last, Function.update, (Fin.castSucc_ne_last i).symm]
      | cast j' =>
        by_cases hji : j' = i
        · subst hji; simp [Fin.snoc_castSucc]
        · have hne : j'.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective _ h)
          simp [Fin.snoc_castSucc, Function.update, hji, hne]
    rw [hupd]
    exact sys.dissipative_right _ hsnoc_mem i.castSucc
  regular := fun y hy hy0 i => by
    -- Find a zero `t* ∈ [a_last, b_last]` of the 1D last-coordinate slice at `y` by IVT
    let g : ℝ → ℝ := fun t => sys.F (Fin.snoc (α := fun _ => ℝ) y t) (Fin.last n)
    have hsnoc_mem : ∀ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)),
        Fin.snoc (α := fun _ => ℝ) y t ∈ box sys.a sys.b := by
      intro t ht j
      cases j using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using ht
      | cast j' => simpa [Fin.snoc_castSucc] using hy j'
    have hupd_last : ∀ s t : ℝ,
        Function.update (Fin.snoc (α := fun _ => ℝ) y s) (Fin.last n) t =
          Fin.snoc (α := fun _ => ℝ) y t := by
      intro s t
      ext j
      cases j using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j' => simp [Fin.snoc_castSucc, Function.update, Fin.castSucc_ne_last]
    have hg_deriv : ∀ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)),
        HasDerivAt g (sys.dF (Fin.snoc y t) (Fin.last n)) t := by
      intro t ht
      have hd := sys.hasDerivAt_diag (Fin.snoc y t) (hsnoc_mem t ht) (Fin.last n)
      simpa only [Fin.snoc_last, hupd_last, g] using hd
    have hg_cont : ContinuousOn g (Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n))) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    have hga : 0 < g (sys.a (Fin.last n)) := by
      have h1 := sys.dissipative_left (Fin.snoc y (sys.a (Fin.last n)))
        (hsnoc_mem _ ⟨le_rfl, (sys.hab _).le⟩) (Fin.last n)
      simpa only [hupd_last, g] using h1
    have hgb : g (sys.b (Fin.last n)) < 0 := by
      have h1 := sys.dissipative_right (Fin.snoc y (sys.a (Fin.last n)))
        (hsnoc_mem _ ⟨le_rfl, (sys.hab _).le⟩) (Fin.last n)
      simpa only [hupd_last, g] using h1
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g (sys.b (Fin.last n))) (g (sys.a (Fin.last n))) :=
      ⟨hgb.le, hga.le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ :=
      intermediate_value_Icc' (sys.hab (Fin.last n)).le hg_cont hzero_mem
    have hfull_zero : ∀ j : Fin (n + 1), sys.F (Fin.snoc y t₀) j = 0 := by
      intro j
      cases j using Fin.lastCases with
      | last => exact ht₀_zero
      | cast j' =>
        have htri : sys.F (Fin.snoc y t₀) j'.castSucc =
            sys.F (Fin.snoc y (sys.a (Fin.last n))) j'.castSucc := by
          apply sys.triangular
          intro k hk
          cases k using Fin.lastCases with
          | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last j')
          | cast k' => simp [Fin.snoc_castSucc]
        rw [htri]
        exact hy0 j'
    have hreg_full := sys.regular (Fin.snoc y t₀) (hsnoc_mem t₀ ht₀_mem) hfull_zero i.castSucc
    have hdF_eq : sys.dF (Fin.snoc y t₀) i.castSucc =
        sys.dF (Fin.snoc y (sys.a (Fin.last n))) i.castSucc := by
      apply sys.dF_triangular
      intro k hk
      cases k using Fin.lastCases with
      | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last i)
      | cast k' => simp [Fin.snoc_castSucc]
    rwa [← hdF_eq]

/-- For a fixed zero `y` of `sys.init`, the 1D last-coordinate slice
`t ↦ sys.F (Fin.snoc y t) (Fin.last n)` has finite regular zeros on `[a_last, b_last]` and
signed count `-1`. -/
private theorem slice_finite_and_signedCount {n : ℕ}
    (sys : TriangularDissipativeSystem (n + 1)) {y : Fin n → ℝ} (hy : y ∈ sys.init.zeroSet) :
    {t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)) |
      sys.F (Fin.snoc y t) (Fin.last n) = 0}.Finite ∧
    ∀ (Z : Finset ℝ),
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)) ∧
        sys.F (Fin.snoc y t) (Fin.last n) = 0) →
      (∑ t ∈ Z, (if 0 < sys.dF (Fin.snoc y t) (Fin.last n) then (1 : ℤ) else -1)) = -1 := by
  have hsnoc_mem : ∀ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)),
      Fin.snoc (α := fun _ => ℝ) y t ∈ box sys.a sys.b := by
    intro t ht j
    cases j using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using ht
    | cast j' => exact by simpa [Fin.snoc_castSucc, init] using hy.1 j'
  have hupd_last : ∀ s t : ℝ,
      Function.update (Fin.snoc (α := fun _ => ℝ) y s) (Fin.last n) t =
        Fin.snoc (α := fun _ => ℝ) y t := by
    intro s t
    ext j
    cases j using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j' => simp [Fin.snoc_castSucc, Function.update, Fin.castSucc_ne_last]
  have hderiv : ∀ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)),
      HasDerivAt (fun s => sys.F (Fin.snoc y s) (Fin.last n))
        (sys.dF (Fin.snoc y t) (Fin.last n)) t := by
    intro t ht
    have hd := sys.hasDerivAt_diag (Fin.snoc y t) (hsnoc_mem t ht) (Fin.last n)
    simpa only [Fin.snoc_last, hupd_last] using hd
  have hreg : ∀ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)),
      sys.F (Fin.snoc y t) (Fin.last n) = 0 → sys.dF (Fin.snoc y t) (Fin.last n) ≠ 0 := by
    intro t ht ht0
    have hfull : ∀ j : Fin (n + 1), sys.F (Fin.snoc y t) j = 0 := by
      intro j
      cases j using Fin.lastCases with
      | last => exact ht0
      | cast j' =>
        have htri : sys.F (Fin.snoc y t) j'.castSucc =
            sys.F (Fin.snoc y (sys.a (Fin.last n))) j'.castSucc := by
          apply sys.triangular
          intro k hk
          cases k using Fin.lastCases with
          | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last j')
          | cast k' => simp [Fin.snoc_castSucc]
        rw [htri]
        exact hy.2 j'
    exact sys.regular (Fin.snoc y t) (hsnoc_mem t ht) hfull (Fin.last n)
  have ha : 0 < sys.F (Fin.snoc y (sys.a (Fin.last n))) (Fin.last n) := by
    have h1 := sys.dissipative_left (Fin.snoc y (sys.a (Fin.last n)))
      (hsnoc_mem _ ⟨le_rfl, (sys.hab _).le⟩) (Fin.last n)
    simpa only [hupd_last] using h1
  have hb : sys.F (Fin.snoc y (sys.b (Fin.last n))) (Fin.last n) < 0 := by
    have h1 := sys.dissipative_right (Fin.snoc y (sys.a (Fin.last n)))
      (hsnoc_mem _ ⟨le_rfl, (sys.hab _).le⟩) (Fin.last n)
    simpa only [hupd_last] using h1
  refine ⟨CRNT.Degree1D.regular_zeros_finite hderiv hreg, fun Z hZ => ?_⟩
  exact CRNT.Degree1D.dissipative_signedCount_eq_neg_one (sys.hab (Fin.last n)) hderiv ha hb hreg Z hZ

/-- **Unconditional finiteness of zeros in any dimension `n`.** -/
theorem zeros_finite : ∀ {n : ℕ} (sys : TriangularDissipativeSystem n), sys.zeroSet.Finite
  | 0, sys => Set.toFinite _
  | n + 1, sys => by
    classical
    have hfin_init : sys.init.zeroSet.Finite := zeros_finite sys.init
    have hsub : sys.zeroSet ⊆
        ⋃ y ∈ sys.init.zeroSet,
          (fun t => Fin.snoc y t) ''
            {t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)) |
              sys.F (Fin.snoc y t) (Fin.last n) = 0} := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨Fin.init x, ?_, ?_⟩
      · refine ⟨fun i => hx.1 i.castSucc, fun i => ?_⟩
        change sys.F (Fin.snoc (Fin.init x) (sys.a (Fin.last n))) i.castSucc = 0
        have htri : sys.F (Fin.snoc (Fin.init x) (sys.a (Fin.last n))) i.castSucc =
            sys.F x i.castSucc := by
          apply sys.triangular
          intro k hk
          cases k using Fin.lastCases with
          | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last i)
          | cast k' => simp [Fin.snoc_castSucc, Fin.init]
        rw [htri]
        exact hx.2 i.castSucc
      · refine ⟨x (Fin.last n), ⟨hx.1 (Fin.last n), ?_⟩, Fin.snoc_init_self x⟩
        rw [Fin.snoc_init_self]
        exact hx.2 (Fin.last n)
    exact (hfin_init.biUnion fun y hy =>
      (sys.slice_finite_and_signedCount hy).1.image _).subset hsub

/-- Helper: sign of a product of two nonzero real numbers. -/
private theorem if_pos_mul_eq {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (if 0 < u * v then (1 : ℤ) else -1) =
      (if 0 < u then (1 : ℤ) else -1) * (if 0 < v then (1 : ℤ) else -1) := by
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · have : 0 < u * v := mul_pos_of_neg_of_neg hu' hv'
    simp [this, not_lt.mpr hu'.le, not_lt.mpr hv'.le]
  · have : ¬ 0 < u * v := not_lt.mpr (mul_neg_of_neg_of_pos hu' hv').le
    simp [this, not_lt.mpr hu'.le, hv']
  · have : ¬ 0 < u * v := not_lt.mpr (mul_neg_of_pos_of_neg hu' hv').le
    simp [this, hu', not_lt.mpr hv'.le]
  · have : 0 < u * v := mul_pos hu' hv'
    simp [this, hu', hv']

/-- **Unconditional `n`-dimensional triangular dissipative Brouwer degree `= (-1)^n`.**
For any `n`-dimensional lower-triangular dissipative regular system on a box, the signed count
of zeros weighted by the sign of the triangular Jacobian determinant `∏ i, dF x i` equals
`(-1 : ℤ) ^ n`, with no supplied class-degree hypothesis. -/
theorem signedCount_eq_neg_one_pow :
    ∀ {n : ℕ} (sys : TriangularDissipativeSystem n) (Z : Finset (Fin n → ℝ)),
      (∀ x, x ∈ Z ↔ x ∈ sys.zeroSet) →
      (∑ x ∈ Z, sys.detSign x) = (-1 : ℤ) ^ n
  | 0, sys, Z, hZ => by
    have hZ_eq : Z = {Fin.elim0} := by
      ext x
      rw [hZ, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact i.elim0
      · intro hx; subst hx; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [hZ_eq, Finset.sum_singleton]
    simp [detSign]
  | n + 1, sys, Z, hZ => by
    classical
    let Z_init : Finset (Fin n → ℝ) := (zeros_finite sys.init).toFinset
    have hZ_init : ∀ y, y ∈ Z_init ↔ y ∈ sys.init.zeroSet := fun y =>
      Set.Finite.mem_toFinset _
    -- Fiber of `Z` over each `y ∈ Z_init`
    let fiber : (Fin n → ℝ) → Finset ℝ := fun y =>
      (Z.filter fun x => Fin.init x = y).image (fun x => x (Fin.last n))
    have hfiber_iff : ∀ y ∈ Z_init, ∀ t : ℝ,
        t ∈ fiber y ↔ t ∈ Set.Icc (sys.a (Fin.last n)) (sys.b (Fin.last n)) ∧
          sys.F (Fin.snoc y t) (Fin.last n) = 0 := by
      intro y hy t
      have hy0 : y ∈ sys.init.zeroSet := (hZ_init y).mp hy
      simp only [fiber, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxZ, hinit⟩, rfl⟩
        have hx0 := (hZ x).mp hxZ
        have hsnoc : Fin.snoc y (x (Fin.last n)) = x := by
          rw [← hinit, Fin.snoc_init_self]
        rw [hsnoc]
        exact ⟨hx0.1 (Fin.last n), hx0.2 (Fin.last n)⟩
      · rintro ⟨ht_mem, ht0⟩
        refine ⟨Fin.snoc (α := fun _ => ℝ) y t, ⟨(hZ _).mpr ⟨?_, ?_⟩, by simp [Fin.init_snoc]⟩,
          by simp [Fin.snoc_last]⟩
        · intro j
          cases j using Fin.lastCases with
          | last => simpa [Fin.snoc_last] using ht_mem
          | cast j' => simpa [Fin.snoc_castSucc, init] using hy0.1 j'
        · intro j
          cases j using Fin.lastCases with
          | last => exact ht0
          | cast j' =>
            have htri : sys.F (Fin.snoc y t) j'.castSucc =
                sys.F (Fin.snoc y (sys.a (Fin.last n))) j'.castSucc := by
              apply sys.triangular
              intro k hk
              cases k using Fin.lastCases with
              | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last j')
              | cast k' => simp [Fin.snoc_castSucc]
            rw [htri]
            exact hy0.2 j'
    -- Partition `Z` by `Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)`
    have hmaps : ∀ x ∈ Z, Fin.init x ∈ Z_init := by
      intro x hx
      have hx0 := (hZ x).mp hx
      rw [hZ_init]
      refine ⟨fun i => hx0.1 i.castSucc, fun i => ?_⟩
      change sys.F (Fin.snoc (Fin.init x) (sys.a (Fin.last n))) i.castSucc = 0
      have htri : sys.F (Fin.snoc (Fin.init x) (sys.a (Fin.last n))) i.castSucc =
          sys.F x i.castSucc := by
        apply sys.triangular
        intro k hk
        cases k using Fin.lastCases with
        | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last i)
        | cast k' => simp [Fin.snoc_castSucc, Fin.init]
      rw [htri]
      exact hx0.2 i.castSucc
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber_sum : ∀ y ∈ Z_init,
        (∑ x ∈ Z.filter (fun x => Fin.init x = y), sys.detSign x) =
          sys.init.detSign y * (-1 : ℤ) := by
      intro y hy
      have hy0 : y ∈ sys.init.zeroSet := (hZ_init y).mp hy
      have hbij : (∑ x ∈ Z.filter (fun x => Fin.init x = y), sys.detSign x) =
          ∑ t ∈ fiber y, sys.detSign (Fin.snoc y t) := by
        refine Finset.sum_bij (fun x _ => x (Fin.last n)) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h1, h2, heq]
        · intro t ht
          rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · intro x hx
          have hinit := (Finset.mem_filter.mp hx).2
          rw [← hinit, Fin.snoc_init_self]
      rw [hbij]
      have hprod_split : ∀ t ∈ fiber y,
          sys.detSign (Fin.snoc y t) =
            sys.init.detSign y *
              (if 0 < sys.dF (Fin.snoc y t) (Fin.last n) then (1 : ℤ) else -1) := by
        intro t ht
        have htm := (hfiber_iff y hy t).mp ht
        have hsnoc0 : Fin.snoc y t ∈ sys.zeroSet := by
          refine ⟨fun j => ?_, fun j => ?_⟩
          · cases j using Fin.lastCases with
            | last => simpa [Fin.snoc_last] using htm.1
            | cast j' => simpa [Fin.snoc_castSucc, init] using hy0.1 j'
          · cases j using Fin.lastCases with
            | last => exact htm.2
            | cast j' =>
              have htri : sys.F (Fin.snoc y t) j'.castSucc =
                  sys.F (Fin.snoc y (sys.a (Fin.last n))) j'.castSucc := by
                apply sys.triangular
                intro k hk
                cases k using Fin.lastCases with
                | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last j')
                | cast k' => simp [Fin.snoc_castSucc]
              rw [htri]
              exact hy0.2 j'
        have hprod_eq : (∏ i : Fin (n + 1), sys.dF (Fin.snoc y t) i) =
            (∏ i : Fin n, sys.init.dF y i) * sys.dF (Fin.snoc y t) (Fin.last n) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          apply sys.dF_triangular
          intro k hk
          cases k using Fin.lastCases with
          | last => exfalso; exact not_lt.mpr hk (Fin.castSucc_lt_last i)
          | cast k' => simp [Fin.snoc_castSucc]
        have hu_ne : (∏ i : Fin n, sys.init.dF y i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => sys.init.regular y hy0.1 hy0.2 i
        have hv_ne : sys.dF (Fin.snoc y t) (Fin.last n) ≠ 0 :=
          sys.regular (Fin.snoc y t) hsnoc0.1 hsnoc0.2 (Fin.last n)
        simp only [detSign, hprod_eq]
        exact if_pos_mul_eq hu_ne hv_ne
      rw [Finset.sum_congr rfl hprod_split, ← Finset.mul_sum]
      rw [(sys.slice_finite_and_signedCount hy0).2 (fiber y) (hfiber_iff y hy)]
    rw [Finset.sum_congr rfl hfiber_sum, ← Finset.sum_mul]
    rw [signedCount_eq_neg_one_pow sys.init Z_init hZ_init, pow_succ]

/-- **Unconditional `n`-dimensional odd parity of zeros.**
For every `n`-dimensional triangular dissipative regular system on a box, the number of zeros
is unconditionally odd. -/
theorem card_zeros_odd {n : ℕ} (sys : TriangularDissipativeSystem n)
    (Z : Finset (Fin n → ℝ)) (hZ : ∀ x, x ∈ Z ↔ x ∈ sys.zeroSet) :
    Odd Z.card := by
  classical
  have hdeg := sys.signedCount_eq_neg_one_pow Z hZ
  set P := Z.filter (fun x => 0 < ∏ i : Fin n, sys.dF x i)
  set N := Z.filter (fun x => ¬ 0 < ∏ i : Fin n, sys.dF x i)
  have hsum : (∑ x ∈ Z, sys.detSign x) = (P.card : ℤ) - (N.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun x => 0 < ∏ i : Fin n, sys.dF x i)]
    have hP : (∑ x ∈ P, sys.detSign x) = (P.card : ℤ) := by
      have : (∑ x ∈ P, sys.detSign x) = ∑ _x ∈ P, (1 : ℤ) :=
        Finset.sum_congr rfl fun x hx => by simp [detSign, (Finset.mem_filter.mp hx).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN : (∑ x ∈ N, sys.detSign x) = -(N.card : ℤ) := by
      have : (∑ x ∈ N, sys.detSign x) = ∑ _x ∈ N, (-1 : ℤ) :=
        Finset.sum_congr rfl fun x hx => by simp [detSign, (Finset.mem_filter.mp hx).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    dsimp [P, N] at hP hN ⊢
    linarith
  have hcard : Z.card = P.card + N.card := (Finset.card_filter_add_card_filter_not _).symm
  have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_succ, pow_mul]; norm_num
  rcases hpow with h1 | hm1
  · refine ⟨N.card, ?_⟩; omega
  · refine ⟨P.card, ?_⟩; omega

/-- **Existence of an interior zero in any dimension `n`.** -/
theorem exists_zero {n : ℕ} (sys : TriangularDissipativeSystem n) :
    ∃ x ∈ sys.zeroSet, ∀ i : Fin n, sys.a i < x i ∧ x i < sys.b i := by
  classical
  let Z : Finset (Fin n → ℝ) := (zeros_finite sys).toFinset
  have hZ : ∀ x, x ∈ Z ↔ x ∈ sys.zeroSet := fun x => Set.Finite.mem_toFinset _
  have hodd := sys.card_zeros_odd Z hZ
  have hne : Z.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd
  obtain ⟨x, hxZ⟩ := hne
  have hx0 := (hZ x).mp hxZ
  refine ⟨x, hx0, fun i => ?_⟩
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (hx0.1 i).1 with ha | hlt
    · exfalso
      have hpos := sys.dissipative_left x hx0.1 i
      have hupd : Function.update x i (sys.a i) = x := by
        rw [ha]; exact Function.update_eq_self i x
      rw [hupd, hx0.2 i] at hpos
      exact lt_irrefl 0 hpos
    · exact hlt
  · rcases eq_or_lt_of_le (hx0.1 i).2 with hb | hlt
    · exfalso
      have hneg := sys.dissipative_right x hx0.1 i
      have hupd : Function.update x i (sys.b i) = x := by
        rw [← hb]; exact Function.update_eq_self i x
      rw [hupd, hx0.2 i] at hneg
      exact lt_irrefl 0 hneg
    · exact hlt

/-- **Unconditional `n`-dimensional multistationarity from a single opposite-sign zero.**
If a triangular dissipative system has a zero `x₀` whose Jacobian determinant has sign opposite
to `(-1)^n`, then the system has at least **3** distinct zeros in the box. -/
theorem three_zeros_of_opposite_sign {n : ℕ} (sys : TriangularDissipativeSystem n)
    (Z : Finset (Fin n → ℝ)) (hZ : ∀ x, x ∈ Z ↔ x ∈ sys.zeroSet)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Z) (hopp : sys.detSign x₀ = -((-1 : ℤ) ^ n)) :
    3 ≤ Z.card := by
  classical
  have hdeg := sys.signedCount_eq_neg_one_pow Z hZ
  set P := Z.filter (fun x => 0 < ∏ i : Fin n, sys.dF x i)
  set N := Z.filter (fun x => ¬ 0 < ∏ i : Fin n, sys.dF x i)
  have hsum : (∑ x ∈ Z, sys.detSign x) = (P.card : ℤ) - (N.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun x => 0 < ∏ i : Fin n, sys.dF x i)]
    have hP : (∑ x ∈ P, sys.detSign x) = (P.card : ℤ) := by
      have : (∑ x ∈ P, sys.detSign x) = ∑ _x ∈ P, (1 : ℤ) :=
        Finset.sum_congr rfl fun x hx => by simp [detSign, (Finset.mem_filter.mp hx).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN : (∑ x ∈ N, sys.detSign x) = -(N.card : ℤ) := by
      have : (∑ x ∈ N, sys.detSign x) = ∑ _x ∈ N, (-1 : ℤ) :=
        Finset.sum_congr rfl fun x hx => by simp [detSign, (Finset.mem_filter.mp hx).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    dsimp [P, N] at hP hN ⊢
    linarith
  have hcard : Z.card = P.card + N.card := (Finset.card_filter_add_card_filter_not _).symm
  have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_succ, pow_mul]; norm_num
  rcases hpow with h1 | hm1
  · have hxN : x₀ ∈ N := by
      refine Finset.mem_filter.mpr ⟨hx₀, ?_⟩
      intro hpos
      simp [detSign, hpos, h1] at hopp
    have hN_pos : 1 ≤ N.card := Finset.one_le_card.mpr ⟨x₀, hxN⟩
    omega
  · have hxP : x₀ ∈ P := by
      refine Finset.mem_filter.mpr ⟨hx₀, ?_⟩
      by_contra hnpos
      simp [detSign, hnpos, hm1] at hopp
    have hP_pos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨x₀, hxP⟩
    omega

/-- **Singular-slice-free homotopy invariance of `n`-dimensional triangular dissipative degree.**
Any two `n`-dimensional triangular dissipative systems have the same signed degree `(-1)^n`. -/
theorem homotopy_invariant {n : ℕ}
    (sys₀ sys₁ : TriangularDissipativeSystem n)
    (Z₀ Z₁ : Finset (Fin n → ℝ))
    (hZ₀ : ∀ x, x ∈ Z₀ ↔ x ∈ sys₀.zeroSet)
    (hZ₁ : ∀ x, x ∈ Z₁ ↔ x ∈ sys₁.zeroSet) :
    (∑ x ∈ Z₀, sys₀.detSign x) = (∑ x ∈ Z₁, sys₁.detSign x) := by
  rw [sys₀.signedCount_eq_neg_one_pow Z₀ hZ₀, sys₁.signedCount_eq_neg_one_pow Z₁ hZ₁]

end TriangularDissipativeSystem

/-! ### Concrete 2D cascade non-vacuity example with 3 zeros -/

namespace Cascade2DExample

/-- Concrete 2D lower-triangular dissipative system on `[0, 4] × [0, 6]`:
`F₀(x₀, x₁) = -(x₀ - 1)(x₀ - 2)(x₀ - 3)`, `F₁(x₀, x₁) = (x₀ + 1) - x₁`,
with three regular interior zeros `(1, 2)`, `(2, 3)`, `(3, 4)` and opposite-sign zero `(2, 3)`. -/
def sys : TriangularDissipativeSystem 2 where
  a := ![0, 0]
  b := ![4, 6]
  hab := fun i => by fin_cases i <;> norm_num
  F := fun x => ![-(x 0 - 1) * (x 0 - 2) * (x 0 - 3), (x 0 + 1) - x 1]
  dF := fun x => ![
    -((x 0 - 2) * (x 0 - 3) + (x 0 - 1) * (x 0 - 3) + (x 0 - 1) * (x 0 - 2)),
    -1]
  triangular := fun x y i h => by
    fin_cases i
    · have h0 : x 0 = y 0 := h 0 (le_refl 0)
      simp [h0]
    · have h0 : x 0 = y 0 := h 0 (by decide)
      have h1 : x 1 = y 1 := h 1 (le_refl 1)
      simp [h0, h1]
  dF_triangular := fun x y i h => by
    fin_cases i
    · have h0 : x 0 = y 0 := h 0 (le_refl 0)
      simp [h0]
    · simp
  hasDerivAt_diag := fun x _ i => by
    fin_cases i
    · dsimp only
      have hfun : (fun t : ℝ =>
          (![-(Function.update x 0 t 0 - 1) * (Function.update x 0 t 0 - 2) *
              (Function.update x 0 t 0 - 3),
            Function.update x 0 t 0 + 1 - Function.update x 0 t 1] : Fin 2 → ℝ) 0) =
          fun t => -(t - 1) * (t - 2) * (t - 3) := by
        ext t; simp
      change HasDerivAt (fun t : ℝ =>
          (![-(Function.update x 0 t 0 - 1) * (Function.update x 0 t 0 - 2) *
              (Function.update x 0 t 0 - 3),
            Function.update x 0 t 0 + 1 - Function.update x 0 t 1] : Fin 2 → ℝ) 0)
        (-((x 0 - 2) * (x 0 - 3) + (x 0 - 1) * (x 0 - 3) + (x 0 - 1) * (x 0 - 2))) (x 0)
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ => t - 2) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const 2
      have h3 : HasDerivAt (fun t : ℝ => t - 3) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const 3
      have hd := ((h1.neg.mul h2).mul h3)
      convert hd using 1
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
    · dsimp only
      have hfun : (fun t : ℝ =>
          (![-(Function.update x 1 t 0 - 1) * (Function.update x 1 t 0 - 2) *
              (Function.update x 1 t 0 - 3),
            Function.update x 1 t 0 + 1 - Function.update x 1 t 1] : Fin 2 → ℝ) 1) =
          fun t => (x 0 + 1) - t := by
        ext t; simp
      change HasDerivAt (fun t : ℝ =>
          (![-(Function.update x 1 t 0 - 1) * (Function.update x 1 t 0 - 2) *
              (Function.update x 1 t 0 - 3),
            Function.update x 1 t 0 + 1 - Function.update x 1 t 1] : Fin 2 → ℝ) 1)
        (-1) (x 1)
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (x 0 + 1) - t) (0 - 1) (x 1) :=
        (hasDerivAt_const (x 1) (x 0 + 1)).sub (hasDerivAt_id (x 1))
      convert hd using 1
      norm_num
  dissipative_left := fun x hx i => by
    fin_cases i
    · simp
    · have hx0 : 0 ≤ x 0 := (hx 0).1
      simp; linarith
  dissipative_right := fun x hx i => by
    fin_cases i
    · simp; norm_num
    · have hx0 : x 0 ≤ 4 := (hx 0).2
      simp; linarith
  regular := fun x _ h0 i => by
    have h00 : -(x 0 - 1) * (x 0 - 2) * (x 0 - 3) = 0 := by simpa using h0 0
    have hcases : x 0 = 1 ∨ x 0 = 2 ∨ x 0 = 3 := by
      rcases mul_eq_zero.mp h00 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linarith
        · right; left; linarith
      · right; right; linarith
    fin_cases i
    · rcases hcases with hx | hx | hx <;> (simp [hx]; norm_num)
    · simp

/-- The middle zero `x₀ = (2, 3)` lies in `sys.zeroSet` and has opposite sign `detSign = -1`. -/
theorem middle_zero_opposite_sign :
    (![(2 : ℝ), 3] : Fin 2 → ℝ) ∈ sys.zeroSet ∧
    sys.detSign ![(2 : ℝ), 3] = -((-1 : ℤ) ^ 2) := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · fin_cases i
    · simp [sys]; norm_num
    · simp [sys]; norm_num
  · fin_cases i
    · simp [sys]
    · simp [sys]; norm_num
  · simp [TriangularDissipativeSystem.detSign, sys, Fin.prod_univ_two]
    norm_num

/-- **Non-vacuity**: `Cascade2DExample.sys` has exact signed degree `(-1)^2 = 1`, an odd number
of zeros, and at least 3 distinct zeros via `three_zeros_of_opposite_sign`. -/
theorem degree_odd_and_three_zeros :
    ∃ Z : Finset (Fin 2 → ℝ), (∀ x, x ∈ Z ↔ x ∈ sys.zeroSet) ∧
      (∑ x ∈ Z, sys.detSign x) = 1 ∧ Odd Z.card ∧ 3 ≤ Z.card := by
  classical
  let Z : Finset (Fin 2 → ℝ) := sys.zeros_finite.toFinset
  have hZ : ∀ x, x ∈ Z ↔ x ∈ sys.zeroSet := fun x => Set.Finite.mem_toFinset _
  have hmid := middle_zero_opposite_sign
  refine ⟨Z, hZ, ?_, sys.card_zeros_odd Z hZ,
    sys.three_zeros_of_opposite_sign Z hZ ((hZ _).mpr hmid.1) hmid.2⟩
  simpa using sys.signedCount_eq_neg_one_pow Z hZ

end Cascade2DExample

end TriangularDegree

end CRNT
