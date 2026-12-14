import CRNT.Dynamics.PeriodicBanachSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fredholm theory for the periodic Hopf linear operator `L u = ω₀ u' - A₀ u`

Given a real linear operator `A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` and frequency `ω₀ > 0`
satisfying the Hopf non-resonance spectral hypothesis (`HopfSpectralData`):
- right real/imaginary eigenvector pair `a, b` with `A₀ a = -ω₀ b`, `A₀ b = ω₀ a`;
- biorthogonal dual left eigenvector pair `p, q` with `A₀ᵀ p = ω₀ q`, `A₀ᵀ q = -ω₀ p`;
- non-resonance on the complementary invariant subspace `E₁ = ker ⟨p, ·⟩ ∩ ker ⟨q, ·⟩`:
  `I - exp((2π / ω₀) A₀)` is injective (hence invertible) on `E₁`.

We prove:
1. `L φ₁ = 0`, `L φ₂ = 0`, and `im L ⊆ Y₁ := ker ℓ₁ ∩ ker ℓ₂` where `ℓ₁, ℓ₂` are the
   normalized `L²([0, 2π])` pairings with the dual periodic solutions `ψ₁, ψ₂`.
2. Explicit bounded variation-of-constants inverse `solveL : Y₁ →L[ℝ] X₁`, yielding a
   continuous linear equivalence `L_equiv : X₁ ≃L[ℝ] Y₁` (Fredholm index 0!).
3. Under the Hopf transversality condition `α₁ := (1/2)(⟨p, A₁ a⟩ + ⟨q, A₁ b⟩) ≠ 0`,
   the Crandall–Rabinowitz linearized operator
   `(δω, δμ, δw) ↦ δω • φ₁' - δμ • A₁ φ₁ + L δw`
   is an explicit continuous linear equivalence `ℝ × ℝ × X₁ ≃L[ℝ] PeriodicC0 n`.
-/

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace CRNT.HopfBanach

/-! ## 1. Hopf spectral data and complementary splitting `ℝⁿ = E₀ ⊕ E₁` -/

/-- Matrix/operator exponential propagator `M(s) = exp((s / ω₀) • A₀)` in `End_ℝ(ℝⁿ)`. -/
noncomputable def propagator {n : ℕ} (A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (ω₀ s : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  NormedSpace.exp ((s / ω₀) • A₀)

/-- Real Hopf non-resonance spectral data for `A₀` at frequency `ω₀ > 0`:
simple eigenvalues `± i ω₀` with biorthogonal right/left real-imaginary eigenvector pairs
`(a, b)` and `(p, q)`, and non-resonance (`I - exp((2π / ω₀) A₀)` injective) on the
complementary invariant subspace `E₁ = {x | ⟨p, x⟩ = 0 ∧ ⟨q, x⟩ = 0}`. -/
structure HopfSpectralData {n : ℕ} (A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (ω₀ : ℝ) where
  ω₀_pos : 0 < ω₀
  a : Fin n → ℝ
  b : Fin n → ℝ
  p : Fin n → ℝ
  q : Fin n → ℝ
  map_a : A₀ a = (-ω₀) • b
  map_b : A₀ b = ω₀ • a
  dot_p_map : ∀ x, PeriodicC0.dot p (A₀ x) = ω₀ * PeriodicC0.dot q x
  dot_q_map : ∀ x, PeriodicC0.dot q (A₀ x) = -ω₀ * PeriodicC0.dot p x
  dot_p_a : PeriodicC0.dot p a = 1
  dot_p_b : PeriodicC0.dot p b = 0
  dot_q_a : PeriodicC0.dot q a = 0
  dot_q_b : PeriodicC0.dot q b = 1
  nonresonant : ∀ x : Fin n → ℝ,
    PeriodicC0.dot p x = 0 → PeriodicC0.dot q x = 0 →
    (ContinuousLinearMap.id ℝ (Fin n → ℝ) - propagator A₀ ω₀ twoPi) x = 0 → x = 0

namespace HopfSpectralData

variable {n : ℕ} {A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {ω₀ : ℝ}
variable (H : HopfSpectralData A₀ ω₀)

/-- Helper: dot product is linear in its second argument. -/
theorem dot_add_right (u x y : Fin n → ℝ) :
    PeriodicC0.dot u (x + y) = PeriodicC0.dot u x + PeriodicC0.dot u y := by
  simp only [PeriodicC0.dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right (u x y : Fin n → ℝ) :
    PeriodicC0.dot u (x - y) = PeriodicC0.dot u x - PeriodicC0.dot u y := by
  simp only [PeriodicC0.dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_right (u : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    PeriodicC0.dot u (c • x) = c * PeriodicC0.dot u x := by
  simp only [PeriodicC0.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem dot_add_left (u v x : Fin n → ℝ) :
    PeriodicC0.dot (u + v) x = PeriodicC0.dot u x + PeriodicC0.dot v x := by
  simp only [PeriodicC0.dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_sub_left (u v x : Fin n → ℝ) :
    PeriodicC0.dot (u - v) x = PeriodicC0.dot u x - PeriodicC0.dot v x := by
  simp only [PeriodicC0.dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_smul_left (c : ℝ) (u x : Fin n → ℝ) :
    PeriodicC0.dot (c • u) x = c * PeriodicC0.dot u x := by
  simp only [PeriodicC0.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem dot_zero_right (u : Fin n → ℝ) : PeriodicC0.dot u 0 = 0 := by
  simp [PeriodicC0.dot]

theorem continuous_dot {α β : ℝ → Fin n → ℝ} (hα : Continuous α) (hβ : Continuous β) :
    Continuous (fun t => PeriodicC0.dot (α t) (β t)) := by
  unfold PeriodicC0.dot
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
  · simp [continuous_const]
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    exact (((continuous_apply i).comp hα).mul ((continuous_apply i).comp hβ)).add ih

/-- Derivative of `t ↦ dot u (γ t)` for constant `u` and differentiable `γ`. -/
theorem hasDerivAt_dot_const_left (u : Fin n → ℝ) {γ : ℝ → Fin n → ℝ} {γ' : Fin n → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => PeriodicC0.dot u (γ s)) (PeriodicC0.dot u γ') t := by
  unfold PeriodicC0.dot
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s => u i * γ s i) (u i * γ' i) t := fun i => by
    have hi : HasDerivAt (fun s => γ s i) (γ' i) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
    exact hi.const_mul (u i)
  simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hcoord i

/-- Derivative of `t ↦ dot (α t) (β t)`. -/
theorem hasDerivAt_dot {α β : ℝ → Fin n → ℝ} {α' β' : Fin n → ℝ} {t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun s => PeriodicC0.dot (α s) (β s))
      (PeriodicC0.dot α' (β t) + PeriodicC0.dot (α t) β') t := by
  unfold PeriodicC0.dot
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun s => α s i * β s i) (α' i * β t i + α t i * β' i) t := fun i => by
    have h1 : HasDerivAt (fun s => α s i) (α' i) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hα
    have h2 : HasDerivAt (fun s => β s i) (β' i) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hβ
    exact h1.mul h2
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hcoord i
  simpa [Finset.sum_add_distrib] using hsum

/-- `dot u (∫ s in a..b, γ s) = ∫ s in a..b, dot u (γ s)` for continuous `γ`. -/
theorem dot_intervalIntegral (u : Fin n → ℝ) {γ : ℝ → Fin n → ℝ} (hγ : Continuous γ) (a b : ℝ) :
    PeriodicC0.dot u (∫ s in a..b, γ s) = ∫ s in a..b, PeriodicC0.dot u (γ s) := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := PeriodicC0.dot u
        map_add' := dot_add_right u
        map_smul' := fun c x => by simp [dot_smul_right] }
      ((n : ℝ) * ‖u‖)
      (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        exact PeriodicC0.abs_dot_le u x)
  exact (L.intervalIntegral_comp_comm (hγ.intervalIntegrable a b)).symm

/-- Spectral projection `Π₀ x = ⟨p, x⟩ a + ⟨q, x⟩ b` onto `E₀ = span{a, b}`. -/
noncomputable def proj0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => PeriodicC0.dot H.p x • H.a + PeriodicC0.dot H.q x • H.b
      map_add' := fun x y => by
        simp only [dot_add_right, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, dot_smul_right, smul_add, smul_smul] }
    ((n : ℝ) * (‖H.p‖ * ‖H.a‖ + ‖H.q‖ * ‖H.b‖))
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖PeriodicC0.dot H.p x • H.a + PeriodicC0.dot H.q x • H.b‖
          ≤ ‖PeriodicC0.dot H.p x • H.a‖ + ‖PeriodicC0.dot H.q x • H.b‖ := norm_add_le _ _
        _ = |PeriodicC0.dot H.p x| * ‖H.a‖ + |PeriodicC0.dot H.q x| * ‖H.b‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ((n : ℝ) * ‖H.p‖ * ‖x‖) * ‖H.a‖ + ((n : ℝ) * ‖H.q‖ * ‖x‖) * ‖H.b‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right (PeriodicC0.abs_dot_le H.p x) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (PeriodicC0.abs_dot_le H.q x) (norm_nonneg _))
        _ = (n : ℝ) * (‖H.p‖ * ‖H.a‖ + ‖H.q‖ * ‖H.b‖) * ‖x‖ := by ring)

/-- Complementary projection `Π₁ = I - Π₀` onto `E₁ = ker ⟨p, ·⟩ ∩ ker ⟨q, ·⟩`. -/
noncomputable def proj1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin n → ℝ) - H.proj0

theorem dot_p_proj1 (x : Fin n → ℝ) : PeriodicC0.dot H.p (H.proj1 x) = 0 := by
  change PeriodicC0.dot H.p (x - (PeriodicC0.dot H.p x • H.a + PeriodicC0.dot H.q x • H.b)) = 0
  rw [dot_sub_right, dot_add_right, dot_smul_right, dot_smul_right, H.dot_p_a, H.dot_p_b]
  ring

theorem dot_q_proj1 (x : Fin n → ℝ) : PeriodicC0.dot H.q (H.proj1 x) = 0 := by
  change PeriodicC0.dot H.q (x - (PeriodicC0.dot H.p x • H.a + PeriodicC0.dot H.q x • H.b)) = 0
  rw [dot_sub_right, dot_add_right, dot_smul_right, dot_smul_right, H.dot_q_a, H.dot_q_b]
  ring

/-- The complementary invariant subspace `E₁ = {x | ⟨p, x⟩ = 0 ∧ ⟨q, x⟩ = 0}`. -/
def E1 : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | PeriodicC0.dot H.p x = 0 ∧ PeriodicC0.dot H.q x = 0}
  zero_mem' := ⟨dot_zero_right H.p, dot_zero_right H.q⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by rw [dot_add_right, hx.1, hy.1, add_zero], by rw [dot_add_right, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun c {x} hx =>
    ⟨by rw [dot_smul_right, hx.1, mul_zero], by rw [dot_smul_right, hx.2, mul_zero]⟩

theorem proj1_mem_E1 (x : Fin n → ℝ) : H.proj1 x ∈ H.E1 :=
  ⟨H.dot_p_proj1 x, H.dot_q_proj1 x⟩

/-! ## 2. Propagator properties and invertibility of `I - M(2π)` on `E₁` -/

theorem propagator_zero : propagator A₀ ω₀ 0 = 1 := by
  simp [propagator]

theorem hasDerivAt_propagator (s : ℝ) :
    HasDerivAt (propagator A₀ ω₀) ((ω₀⁻¹ • A₀) * propagator A₀ ω₀ s) s := by
  have heq : propagator A₀ ω₀ = fun τ : ℝ => NormedSpace.exp (τ • (ω₀⁻¹ • A₀)) := by
    funext τ
    unfold propagator
    rw [div_eq_mul_inv, mul_smul]
  rw [heq]
  exact hasDerivAt_exp_smul_const' (ω₀⁻¹ • A₀) s

theorem propagator_commute_gen (s : ℝ) :
    propagator A₀ ω₀ s * (ω₀⁻¹ • A₀) = (ω₀⁻¹ • A₀) * propagator A₀ ω₀ s := by
  unfold propagator
  have hc : Commute (ω₀⁻¹ • A₀) ((s / ω₀) • A₀) := by
    show (ω₀⁻¹ • A₀) * ((s / ω₀) • A₀) = ((s / ω₀) • A₀) * (ω₀⁻¹ • A₀)
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    exact smul_comm _ _ _
  exact hc.exp_right.symm

theorem propagator_add (s t : ℝ) :
    propagator A₀ ω₀ (s + t) = propagator A₀ ω₀ s * propagator A₀ ω₀ t := by
  let φ : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    fun τ => propagator A₀ ω₀ (s + t - τ) * propagator A₀ ω₀ τ
  have hderiv : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ => by
    have h1 : HasDerivAt (fun u => propagator A₀ ω₀ (s + t - u))
        (-((ω₀⁻¹ • A₀) * propagator A₀ ω₀ (s + t - τ))) τ := by
      have hsub : HasDerivAt (fun u : ℝ => s + t - u) (-1) τ := (hasDerivAt_id' τ).const_sub (s + t)
      have hc := (hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) (s + t - τ)).scomp τ hsub
      simpa [Function.comp_def] using hc
    have h2 := hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) τ
    have hprod := h1.mul h2
    convert hprod using 1
    symm
    apply ContinuousLinearMap.ext
    intro x
    have hcomm := congrArg (fun T => T (propagator A₀ ω₀ τ x))
      (propagator_commute_gen (A₀ := A₀) (ω₀ := ω₀) (s + t - τ))
    change -(ω₀⁻¹ • A₀ (propagator A₀ ω₀ (s + t - τ) (propagator A₀ ω₀ τ x))) +
      propagator A₀ ω₀ (s + t - τ) (ω₀⁻¹ • A₀ (propagator A₀ ω₀ τ x)) = 0
    have hcomm' : propagator A₀ ω₀ (s + t - τ) (ω₀⁻¹ • A₀ (propagator A₀ ω₀ τ x)) =
        ω₀⁻¹ • A₀ (propagator A₀ ω₀ (s + t - τ) (propagator A₀ ω₀ τ x)) := hcomm
    rw [hcomm', neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv) t 0
  dsimp only [φ] at hconst
  rw [add_sub_cancel_right, sub_zero, propagator_zero, mul_one] at hconst
  exact hconst.symm

theorem propagator_neg_mul (s : ℝ) :
    propagator A₀ ω₀ s * propagator A₀ ω₀ (-s) = 1 := by
  rw [← propagator_add, add_neg_cancel, propagator_zero]

theorem continuous_propagator : Continuous (propagator A₀ ω₀) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) s).continuousAt

theorem hasDerivAt_propagator_apply (x : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun τ => propagator A₀ ω₀ τ x) (ω₀⁻¹ • A₀ (propagator A₀ ω₀ s x)) s := by
  have h := (ContinuousLinearMap.apply ℝ (Fin n → ℝ) x).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) s)
  exact h

/-- `propagator A₀ ω₀ s` preserves `E₁` for every `s : ℝ` (elementary conservation of
`⟨p, M(s) x⟩² + ⟨q, M(s) x⟩²`). -/
theorem propagator_mem_E1 (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ H.E1) :
    propagator A₀ ω₀ s x ∈ H.E1 := by
  let f : ℝ → ℝ := fun τ =>
    (PeriodicC0.dot H.p (propagator A₀ ω₀ τ x)) ^ 2 +
    (PeriodicC0.dot H.q (propagator A₀ ω₀ τ x)) ^ 2
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f 0 τ := fun τ => by
    have hM := hasDerivAt_propagator_apply (A₀ := A₀) (ω₀ := ω₀) x τ
    have hp := hasDerivAt_dot_const_left H.p hM
    have hq := hasDerivAt_dot_const_left H.q hM
    have hp_eq : PeriodicC0.dot H.p (ω₀⁻¹ • A₀ (propagator A₀ ω₀ τ x)) =
        PeriodicC0.dot H.q (propagator A₀ ω₀ τ x) := by
      rw [dot_smul_right, H.dot_p_map]
      field_simp [ne_of_gt H.ω₀_pos]
    have hq_eq : PeriodicC0.dot H.q (ω₀⁻¹ • A₀ (propagator A₀ ω₀ τ x)) =
        -PeriodicC0.dot H.p (propagator A₀ ω₀ τ x) := by
      rw [dot_smul_right, H.dot_q_map]
      field_simp [ne_of_gt H.ω₀_pos]
    rw [hp_eq] at hp
    rw [hq_eq] at hq
    have hp2 : HasDerivAt (fun t => (PeriodicC0.dot H.p (propagator A₀ ω₀ t x)) ^ 2)
        (2 * PeriodicC0.dot H.p (propagator A₀ ω₀ τ x) *
          PeriodicC0.dot H.q (propagator A₀ ω₀ τ x)) τ := by
      have h := hp.mul hp
      convert h using 1
      · funext t; change (PeriodicC0.dot H.p (propagator A₀ ω₀ t x)) ^ 2 =
          PeriodicC0.dot H.p (propagator A₀ ω₀ t x) * PeriodicC0.dot H.p (propagator A₀ ω₀ t x); ring
      · ring
    have hq2 : HasDerivAt (fun t => (PeriodicC0.dot H.q (propagator A₀ ω₀ t x)) ^ 2)
        (2 * PeriodicC0.dot H.q (propagator A₀ ω₀ τ x) *
          (-PeriodicC0.dot H.p (propagator A₀ ω₀ τ x))) τ := by
      have h := hq.mul hq
      convert h using 1
      · funext t; change (PeriodicC0.dot H.q (propagator A₀ ω₀ t x)) ^ 2 =
          PeriodicC0.dot H.q (propagator A₀ ω₀ t x) * PeriodicC0.dot H.q (propagator A₀ ω₀ t x); ring
      · ring
    have hsum := hp2.add hq2
    convert hsum using 1
    ring
  have hconst : f s = f 0 := is_const_of_deriv_eq_zero
    (fun τ => (hf_deriv τ).differentiableAt)
    (fun τ => (hf_deriv τ).deriv) s 0
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [propagator_zero]
    simp [hx.1, hx.2]
  rw [hf0] at hconst
  have hp0 : (PeriodicC0.dot H.p (propagator A₀ ω₀ s x)) ^ 2 = 0 := by
    have h1 := sq_nonneg (PeriodicC0.dot H.p (propagator A₀ ω₀ s x))
    have h2 := sq_nonneg (PeriodicC0.dot H.q (propagator A₀ ω₀ s x))
    dsimp only [f] at hconst
    linarith
  have hq0 : (PeriodicC0.dot H.q (propagator A₀ ω₀ s x)) ^ 2 = 0 := by
    have h1 := sq_nonneg (PeriodicC0.dot H.p (propagator A₀ ω₀ s x))
    have h2 := sq_nonneg (PeriodicC0.dot H.q (propagator A₀ ω₀ s x))
    dsimp only [f] at hconst
    linarith
  exact ⟨sq_eq_zero_iff.mp hp0, sq_eq_zero_iff.mp hq0⟩

/-- The restriction of `I - M(2π)` to `E₁` as a linear endomorphism `E₁ →ₗ[ℝ] E₁`. -/
noncomputable def monodromyDiffE1 : H.E1 →ₗ[ℝ] H.E1 where
  toFun v :=
    ⟨(ContinuousLinearMap.id ℝ (Fin n → ℝ) - propagator A₀ ω₀ twoPi) v.1,
      H.E1.sub_mem v.2 (H.propagator_mem_E1 twoPi v.2)⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul _ c u.1)

/-- By finite-dimensionality and non-resonance, `I - M(2π)` is a continuous linear equivalence
on `E₁`. -/
noncomputable def monodromyEquivE1 : H.E1 ≃L[ℝ] H.E1 := by
  have hinj : Function.Injective H.monodromyDiffE1 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    exact H.nonresonant v.1 v.2.1 v.2.2 (congrArg Subtype.val hv)
  have hbij : Function.Bijective H.monodromyDiffE1 :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact (LinearEquiv.ofBijective H.monodromyDiffE1 hbij).toContinuousLinearEquiv

/-! ## 3. Periodic kernel basis `φ₁, φ₂`, dual basis `ψ₁, ψ₂`, and operator `L` -/

/-- First periodic right eigenmode `φ₁(s) = cos s • a - sin s • b` in `PeriodicC0 n`. -/
noncomputable def phi1C0 : PeriodicC0 n :=
  PeriodicC0.ofPeriodic (fun s => Real.cos s • H.a - Real.sin s • H.b)
    ((Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const))
    (fun s => by simp [twoPi, Real.cos_add_two_pi, Real.sin_add_two_pi])

/-- Second periodic right eigenmode `φ₂(s) = sin s • a + cos s • b` in `PeriodicC0 n`. -/
noncomputable def phi2C0 : PeriodicC0 n :=
  PeriodicC0.ofPeriodic (fun s => Real.sin s • H.a + Real.cos s • H.b)
    ((Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const))
    (fun s => by simp [twoPi, Real.cos_add_two_pi, Real.sin_add_two_pi])

theorem hasDerivAt_phi1C0 (s : ℝ) :
    HasDerivAt (PeriodicC0.eval H.phi1C0) (PeriodicC0.eval (-H.phi2C0) s) s := by
  change HasDerivAt (fun τ => Real.cos τ • H.a - Real.sin τ • H.b)
    (-(Real.sin s • H.a + Real.cos s • H.b)) s
  have h1 := (Real.hasDerivAt_cos s).smul_const H.a
  have h2 := (Real.hasDerivAt_sin s).smul_const H.b
  convert h1.sub h2 using 1
  ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem hasDerivAt_phi2C0 (s : ℝ) :
    HasDerivAt (PeriodicC0.eval H.phi2C0) (PeriodicC0.eval H.phi1C0 s) s := by
  change HasDerivAt (fun τ => Real.sin τ • H.a + Real.cos τ • H.b)
    (Real.cos s • H.a - Real.sin s • H.b) s
  have h1 := (Real.hasDerivAt_sin s).smul_const H.a
  have h2 := (Real.hasDerivAt_cos s).smul_const H.b
  convert h1.add h2 using 1
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- First periodic right eigenmode `φ₁ ∈ PeriodicC1 n`, with `φ₁' = -φ₂`. -/
noncomputable def phi1 : PeriodicC1 n :=
  PeriodicC1.mk' H.phi1C0 (-H.phi2C0) H.hasDerivAt_phi1C0

/-- Second periodic right eigenmode `φ₂ ∈ PeriodicC1 n`, with `φ₂' = φ₁`. -/
noncomputable def phi2 : PeriodicC1 n :=
  PeriodicC1.mk' H.phi2C0 H.phi1C0 H.hasDerivAt_phi2C0

/-- First dual periodic mode `ψ₁(s) = cos s • p - sin s • q` in `PeriodicC0 n`. -/
noncomputable def psi1 : PeriodicC0 n :=
  PeriodicC0.ofPeriodic (fun s => Real.cos s • H.p - Real.sin s • H.q)
    ((Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const))
    (fun s => by simp [twoPi, Real.cos_add_two_pi, Real.sin_add_two_pi])

/-- Second dual periodic mode `ψ₂(s) = sin s • p + cos s • q` in `PeriodicC0 n`. -/
noncomputable def psi2 : PeriodicC0 n :=
  PeriodicC0.ofPeriodic (fun s => Real.sin s • H.p + Real.cos s • H.q)
    ((Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const))
    (fun s => by simp [twoPi, Real.cos_add_two_pi, Real.sin_add_two_pi])

theorem hasDerivAt_psi1 (s : ℝ) :
    HasDerivAt (PeriodicC0.eval H.psi1) (PeriodicC0.eval (-H.psi2) s) s := by
  change HasDerivAt (fun τ => Real.cos τ • H.p - Real.sin τ • H.q)
    (-(Real.sin s • H.p + Real.cos s • H.q)) s
  have h1 := (Real.hasDerivAt_cos s).smul_const H.p
  have h2 := (Real.hasDerivAt_sin s).smul_const H.q
  convert h1.sub h2 using 1
  ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem hasDerivAt_psi2 (s : ℝ) :
    HasDerivAt (PeriodicC0.eval H.psi2) (PeriodicC0.eval H.psi1 s) s := by
  change HasDerivAt (fun τ => Real.sin τ • H.p + Real.cos τ • H.q)
    (Real.cos s • H.p - Real.sin s • H.q) s
  have h1 := (Real.hasDerivAt_sin s).smul_const H.p
  have h2 := (Real.hasDerivAt_cos s).smul_const H.q
  convert h1.add h2 using 1
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise biorthogonality identities between `ψ₁, ψ₂` and `φ₁, φ₂`. -/
theorem dot_psi1_phi1 (s : ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC0.eval H.phi1C0 s) = 1 := by
  change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q)
    (Real.cos s • H.a - Real.sin s • H.b) = 1
  rw [dot_sub_left, dot_smul_left, dot_smul_left, dot_sub_right, dot_sub_right,
    dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right,
    H.dot_p_a, H.dot_p_b, H.dot_q_a, H.dot_q_b]
  nlinarith [Real.sin_sq_add_cos_sq s]

theorem dot_psi1_phi2 (s : ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC0.eval H.phi2C0 s) = 0 := by
  change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q)
    (Real.sin s • H.a + Real.cos s • H.b) = 0
  rw [dot_sub_left, dot_smul_left, dot_smul_left, dot_add_right, dot_add_right,
    dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right,
    H.dot_p_a, H.dot_p_b, H.dot_q_a, H.dot_q_b]
  ring

theorem dot_psi2_phi1 (s : ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC0.eval H.phi1C0 s) = 0 := by
  change PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q)
    (Real.cos s • H.a - Real.sin s • H.b) = 0
  rw [dot_add_left, dot_smul_left, dot_smul_left, dot_sub_right, dot_sub_right,
    dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right,
    H.dot_p_a, H.dot_p_b, H.dot_q_a, H.dot_q_b]
  ring

theorem dot_psi2_phi2 (s : ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC0.eval H.phi2C0 s) = 1 := by
  change PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q)
    (Real.sin s • H.a + Real.cos s • H.b) = 1
  rw [dot_add_left, dot_smul_left, dot_smul_left, dot_add_right, dot_add_right,
    dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right,
    H.dot_p_a, H.dot_p_b, H.dot_q_a, H.dot_q_b]
  nlinarith [Real.sin_sq_add_cos_sq s]

theorem dot_psi1_of_mem_E1 (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ H.E1) :
    PeriodicC0.dot (PeriodicC0.eval H.psi1 s) x = 0 := by
  change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q) x = 0
  rw [dot_sub_left, dot_smul_left, dot_smul_left, hx.1, hx.2]
  ring

theorem dot_psi2_of_mem_E1 (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ H.E1) :
    PeriodicC0.dot (PeriodicC0.eval H.psi2 s) x = 0 := by
  change PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q) x = 0
  rw [dot_add_left, dot_smul_left, dot_smul_left, hx.1, hx.2]
  ring

theorem dot_psi1_map (s : ℝ) (x : Fin n → ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (A₀ x) =
      ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi2 s) x := by
  change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q) (A₀ x) =
    ω₀ * PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q) x
  rw [dot_sub_left, dot_smul_left, dot_smul_left, H.dot_p_map, H.dot_q_map,
    dot_add_left, dot_smul_left, dot_smul_left]
  ring

theorem dot_psi2_map (s : ℝ) (x : Fin n → ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (A₀ x) =
      -ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi1 s) x := by
  change PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q) (A₀ x) =
    -ω₀ * PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q) x
  rw [dot_add_left, dot_smul_left, dot_smul_left, H.dot_p_map, H.dot_q_map,
    dot_sub_left, dot_smul_left, dot_smul_left]
  ring

/-- Moving-frame decomposition of the spectral projection `Π₀`:
`⟨ψ₁(s), x⟩ φ₁(s) + ⟨ψ₂(s), x⟩ φ₂(s) = Π₀(x)` identically for all `s`. -/
theorem movingFrame_proj0 (s : ℝ) (x : Fin n → ℝ) :
    PeriodicC0.dot (PeriodicC0.eval H.psi1 s) x • PeriodicC0.eval H.phi1C0 s +
    PeriodicC0.dot (PeriodicC0.eval H.psi2 s) x • PeriodicC0.eval H.phi2C0 s = H.proj0 x := by
  change (PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q) x) •
      (Real.cos s • H.a - Real.sin s • H.b) +
    (PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q) x) •
      (Real.sin s • H.a + Real.cos s • H.b) =
    PeriodicC0.dot H.p x • H.a + PeriodicC0.dot H.q x • H.b
  rw [dot_sub_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq s
  linear_combination (PeriodicC0.dot H.p x * H.a i + PeriodicC0.dot H.q x * H.b i) * hsc

/-- The two normalized `L²([0, 2π])` dual functionals `ℓ₁, ℓ₂ : PeriodicC0 n →L[ℝ] ℝ`. -/
noncomputable def ell1 : PeriodicC0 n →L[ℝ] ℝ := PeriodicC0.pairingCLM H.psi1
noncomputable def ell2 : PeriodicC0 n →L[ℝ] ℝ := PeriodicC0.pairingCLM H.psi2

theorem ell1_phi1C0 : H.ell1 H.phi1C0 = 1 := by
  simp only [ell1, PeriodicC0.pairingCLM_apply, H.dot_psi1_phi1, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (ne_of_gt twoPi_pos)

theorem ell1_phi2C0 : H.ell1 H.phi2C0 = 0 := by
  simp only [ell1, PeriodicC0.pairingCLM_apply, H.dot_psi1_phi2, intervalIntegral.integral_zero,
    mul_zero]

theorem ell2_phi1C0 : H.ell2 H.phi1C0 = 0 := by
  simp only [ell2, PeriodicC0.pairingCLM_apply, H.dot_psi2_phi1, intervalIntegral.integral_zero,
    mul_zero]

theorem ell2_phi2C0 : H.ell2 H.phi2C0 = 1 := by
  simp only [ell2, PeriodicC0.pairingCLM_apply, H.dot_psi2_phi2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (ne_of_gt twoPi_pos)

/-- The periodic linear differential operator `L u = ω₀ • u' - A₀ u` from `PeriodicC1 n` to `PeriodicC0 n`. -/
noncomputable def L : PeriodicC1 n →L[ℝ] PeriodicC0 n :=
  let _ := H.ω₀_pos
  ω₀ • PeriodicC1.derivCLM - (PeriodicC0.postcompCLM A₀).comp PeriodicC1.valCLM

theorem eval_L (u : PeriodicC1 n) (s : ℝ) :
    PeriodicC0.eval (H.L u) s = ω₀ • PeriodicC1.evalDeriv u s - A₀ (PeriodicC1.eval u s) := rfl

theorem L_phi1 : H.L H.phi1 = 0 := by
  apply PeriodicC0.ext
  intro s
  rw [H.eval_L]
  change ω₀ • (-(Real.sin s • H.a + Real.cos s • H.b)) -
    A₀ (Real.cos s • H.a - Real.sin s • H.b) = 0
  rw [map_sub, map_smul, map_smul, H.map_a, H.map_b]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

theorem L_phi2 : H.L H.phi2 = 0 := by
  apply PeriodicC0.ext
  intro s
  rw [H.eval_L]
  change ω₀ • (Real.cos s • H.a - Real.sin s • H.b) -
    A₀ (Real.sin s • H.a + Real.cos s • H.b) = 0
  rw [map_add, map_smul, map_smul, H.map_a, H.map_b]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Orthogonality of `im L` to `ψ₁`: `ℓ₁ (L u) = 0` for every `u ∈ PeriodicC1 n`. -/
theorem ell1_L (u : PeriodicC1 n) : H.ell1 (H.L u) = 0 := by
  simp only [ell1, PeriodicC0.pairingCLM_apply]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) twoPi,
      HasDerivAt (fun τ => ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC1.eval u τ))
        (PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC0.eval (H.L u) s)) s := fun s _ => by
    have hd := (hasDerivAt_dot (H.hasDerivAt_psi1 s) (PeriodicC1.hasDerivAt u s)).const_mul ω₀
    convert hd using 1
    rw [H.eval_L, dot_sub_right, dot_smul_right, H.dot_psi1_map]
    change ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.evalDeriv u s) -
        ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval u s) =
      ω₀ * (PeriodicC0.dot (-PeriodicC0.eval H.psi2 s) (PeriodicC1.eval u s) +
        PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.evalDeriv u s))
    have hneg : PeriodicC0.dot (-PeriodicC0.eval H.psi2 s) (PeriodicC1.eval u s) =
        -PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval u s) := by
      simpa using dot_smul_left (-1 : ℝ) (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval u s)
    rw [hneg]; ring
  have hint : IntervalIntegrable
      (fun s => PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC0.eval (H.L u) s))
      volume 0 twoPi :=
    (continuous_dot (PeriodicC0.continuous H.psi1) (PeriodicC0.continuous (H.L u))).intervalIntegrable
      0 twoPi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hper1 : PeriodicC0.eval H.psi1 twoPi = PeriodicC0.eval H.psi1 0 := by
    simpa using PeriodicC0.periodic H.psi1 0
  have hper2 : PeriodicC1.eval u twoPi = PeriodicC1.eval u 0 := by
    simpa using PeriodicC1.periodic u 0
  rw [hFTC, hper1, hper2, sub_self, mul_zero]

/-- Orthogonality of `im L` to `ψ₂`: `ℓ₂ (L u) = 0` for every `u ∈ PeriodicC1 n`. -/
theorem ell2_L (u : PeriodicC1 n) : H.ell2 (H.L u) = 0 := by
  simp only [ell2, PeriodicC0.pairingCLM_apply]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) twoPi,
      HasDerivAt (fun τ => ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC1.eval u τ))
        (PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC0.eval (H.L u) s)) s := fun s _ => by
    have hd := (hasDerivAt_dot (H.hasDerivAt_psi2 s) (PeriodicC1.hasDerivAt u s)).const_mul ω₀
    convert hd using 1
    rw [H.eval_L, dot_sub_right, dot_smul_right, H.dot_psi2_map]
    ring
  have hint : IntervalIntegrable
      (fun s => PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC0.eval (H.L u) s))
      volume 0 twoPi :=
    (continuous_dot (PeriodicC0.continuous H.psi2) (PeriodicC0.continuous (H.L u))).intervalIntegrable
      0 twoPi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hper1 : PeriodicC0.eval H.psi2 twoPi = PeriodicC0.eval H.psi2 0 := by
    simpa using PeriodicC0.periodic H.psi2 0
  have hper2 : PeriodicC1.eval u twoPi = PeriodicC1.eval u 0 := by
    simpa using PeriodicC1.periodic u 0
  rw [hFTC, hper1, hper2, sub_self, mul_zero]

/-! ## 4. Closed complemented Banach subspaces `X₁ ⊆ PeriodicC1 n` and `Y₁ ⊆ PeriodicC0 n` -/

/-- Closed Banach subspace `X₁ = {w ∈ PeriodicC1 n | ℓ₁ w = 0 ∧ ℓ₂ w = 0}` complementing `ker L`. -/
noncomputable def X1Submodule : Submodule ℝ (PeriodicC1 n) :=
  (H.ell1.comp PeriodicC1.valCLM).ker ⊓ (H.ell2.comp PeriodicC1.valCLM).ker

abbrev X1 := ↥H.X1Submodule

theorem isClosed_X1Submodule : IsClosed (H.X1Submodule : Set (PeriodicC1 n)) :=
  (isClosed_eq (H.ell1.comp PeriodicC1.valCLM).continuous continuous_const).inter
    (isClosed_eq (H.ell2.comp PeriodicC1.valCLM).continuous continuous_const)

noncomputable instance instNormedAddCommGroupX1 : NormedAddCommGroup H.X1 :=
  Submodule.normedAddCommGroup H.X1Submodule

noncomputable instance instNormedSpaceX1 : NormedSpace ℝ H.X1 :=
  Submodule.normedSpace H.X1Submodule

noncomputable instance instCompleteSpaceX1 : CompleteSpace H.X1 :=
  H.isClosed_X1Submodule.completeSpace_coe

/-- Closed Banach subspace `Y₁ = {g ∈ PeriodicC0 n | ℓ₁ g = 0 ∧ ℓ₂ g = 0}` = `im L`. -/
noncomputable def Y1Submodule : Submodule ℝ (PeriodicC0 n) :=
  H.ell1.ker ⊓ H.ell2.ker

abbrev Y1 := ↥H.Y1Submodule

theorem isClosed_Y1Submodule : IsClosed (H.Y1Submodule : Set (PeriodicC0 n)) :=
  (isClosed_eq H.ell1.continuous continuous_const).inter
    (isClosed_eq H.ell2.continuous continuous_const)

noncomputable instance instNormedAddCommGroupY1 : NormedAddCommGroup H.Y1 :=
  Submodule.normedAddCommGroup H.Y1Submodule

noncomputable instance instNormedSpaceY1 : NormedSpace ℝ H.Y1 :=
  Submodule.normedSpace H.Y1Submodule

noncomputable instance instCompleteSpaceY1 : CompleteSpace H.Y1 :=
  H.isClosed_Y1Submodule.completeSpace_coe

/-! ## 5. Explicit variation-of-constants inverse `solveL : Y₁ →L[ℝ] X₁` -/

/-- Helper: primitive `∫_0^s f(τ) dτ` of a continuous `2π`-periodic zero-mean scalar function is
`2π`-periodic. -/
theorem periodic_integral_of_zero_mean {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfper : Function.Periodic f twoPi) (hzero : ∫ s in (0 : ℝ)..twoPi, f s = 0) :
    Function.Periodic (fun s => ∫ τ in (0 : ℝ)..s, f τ) twoPi := fun s => by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hfcont.intervalIntegrable 0 s) (hfcont.intervalIntegrable s (s + twoPi))
  have h2 : ∫ τ in s..(s + twoPi), f τ = ∫ τ in (0 : ℝ)..twoPi, f τ := by
    simpa [zero_add] using hfper.intervalIntegral_add_eq s 0
  dsimp only
  rw [← h1, h2, hzero, add_zero]

/-- Solve `L(u₀) = Π₀ g` on `E₀` for `g ∈ Y₁`, normalized to have `ℓ₁(u₀) = ℓ₂(u₀) = 0`. -/
noncomputable def solveE0Fun (g : H.Y1) (s : ℝ) : Fin n → ℝ :=
  let f1 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)
  let f2 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)
  let α₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ
  let β₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ
  let c₁ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, α₀ t
  let c₂ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, β₀ t
  (α₀ s - c₁) • PeriodicC0.eval H.phi1C0 s + (β₀ s - c₂) • PeriodicC0.eval H.phi2C0 s

/-- Solve `L(u₁) = Π₁ g` on `E₁` via variation of constants with `M(s) = exp((s/ω₀) A₀)`. -/
noncomputable def solveE1Initial (g : PeriodicC0 n) : H.E1 :=
  let g1 : ℝ → Fin n → ℝ := fun τ => H.proj1 (PeriodicC0.eval g τ)
  let Ig : Fin n → ℝ :=
    ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ)
  have hIg_mem : Ig ∈ H.E1 := by
    have hcont : Continuous (fun τ => propagator A₀ ω₀ (twoPi - τ) (g1 τ)) :=
      ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
        (continuous_const.sub continuous_id)).clm_apply
        (H.proj1.continuous.comp (PeriodicC0.continuous g))
    refine ⟨?_, ?_⟩
    · dsimp only [Ig]
      rw [dot_smul_right, dot_intervalIntegral H.p hcont]
      have h0 : ∀ τ, PeriodicC0.dot H.p (propagator A₀ ω₀ (twoPi - τ) (g1 τ)) = 0 := fun τ =>
        (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).1
      simp [h0]
    · dsimp only [Ig]
      rw [dot_smul_right, dot_intervalIntegral H.q hcont]
      have h0 : ∀ τ, PeriodicC0.dot H.q (propagator A₀ ω₀ (twoPi - τ) (g1 τ)) = 0 := fun τ =>
        (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).2
      simp [h0]
  H.monodromyEquivE1.symm ⟨Ig, hIg_mem⟩

noncomputable def solveE1Fun (g : PeriodicC0 n) (s : ℝ) : Fin n → ℝ :=
  let g1 : ℝ → Fin n → ℝ := fun τ => H.proj1 (PeriodicC0.eval g τ)
  propagator A₀ ω₀ s (H.solveE1Initial g).1 +
    ω₀⁻¹ • ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (s - τ) (g1 τ)

theorem solveE1Fun_eq_factor (g : PeriodicC0 n) (s : ℝ) :
    H.solveE1Fun g s =
      propagator A₀ ω₀ s ((H.solveE1Initial g).1 +
        ω₀⁻¹ • ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (-τ) (H.proj1 (PeriodicC0.eval g τ))) := by
  dsimp only [solveE1Fun]
  rw [map_add, map_smul]
  congr 1
  congr 1
  have hcont : Continuous (fun τ => propagator A₀ ω₀ (-τ) (H.proj1 (PeriodicC0.eval g τ))) :=
    ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp continuous_neg).clm_apply
      (H.proj1.continuous.comp (PeriodicC0.continuous g))
  rw [← (propagator A₀ ω₀ s).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 s)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hadd := propagator_add (A₀ := A₀) (ω₀ := ω₀) s (-τ)
  rw [show s + -τ = s - τ by ring] at hadd
  rw [hadd]
  rfl

theorem solveE1Fun_hasDerivAt (g : PeriodicC0 n) (s : ℝ) :
    HasDerivAt (H.solveE1Fun g)
      (ω₀⁻¹ • (A₀ (H.solveE1Fun g s) + H.proj1 (PeriodicC0.eval g s))) s := by
  let g1 : ℝ → Fin n → ℝ := fun τ => H.proj1 (PeriodicC0.eval g τ)
  let q : ℝ → Fin n → ℝ := fun τ => propagator A₀ ω₀ (-τ) (g1 τ)
  have hqcont : Continuous q :=
    ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp continuous_neg).clm_apply
      (H.proj1.continuous.comp (PeriodicC0.continuous g))
  let w : ℝ → Fin n → ℝ := fun t =>
    (H.solveE1Initial g).1 + ω₀⁻¹ • ∫ τ in (0 : ℝ)..t, q τ
  have hw_deriv : HasDerivAt w (ω₀⁻¹ • q s) s := by
    have hFTC : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, q τ) (q s) s :=
      intervalIntegral.integral_hasDerivAt_right (hqcont.intervalIntegrable 0 s)
        (hqcont.stronglyMeasurableAtFilter volume (𝓝 s)) hqcont.continuousAt
    exact (hFTC.const_smul ω₀⁻¹).const_add (H.solveE1Initial g).1
  have hM_deriv := hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) s
  have hprod : HasDerivAt (fun t => propagator A₀ ω₀ t (w t))
      (((ω₀⁻¹ • A₀) * propagator A₀ ω₀ s) (w s) + propagator A₀ ω₀ s (ω₀⁻¹ • q s)) s :=
    hM_deriv.clm_apply hw_deriv
  have heq : H.solveE1Fun g = fun t => propagator A₀ ω₀ t (w t) := by
    funext t; exact H.solveE1Fun_eq_factor g t
  rw [heq]
  convert hprod using 1
  have hterm1 : ((ω₀⁻¹ • A₀) * propagator A₀ ω₀ s) (w s) = ω₀⁻¹ • A₀ (H.solveE1Fun g s) := by
    rw [H.solveE1Fun_eq_factor g s]
    rfl
  have hterm2 : propagator A₀ ω₀ s (ω₀⁻¹ • q s) = ω₀⁻¹ • H.proj1 (PeriodicC0.eval g s) := by
    rw [map_smul]
    congr 1
    dsimp only [q, g1]
    have hinv := propagator_neg_mul (A₀ := A₀) (ω₀ := ω₀) s
    change (propagator A₀ ω₀ s * propagator A₀ ω₀ (-s)) (H.proj1 (PeriodicC0.eval g s)) = _
    rw [hinv]
    rfl
  rw [hterm1, hterm2, smul_add, ← heq]

theorem solveE1Fun_periodic (g : PeriodicC0 n) :
    Function.Periodic (H.solveE1Fun g) twoPi := fun s => by
  let g1 : ℝ → Fin n → ℝ := fun τ => H.proj1 (PeriodicC0.eval g τ)
  have hg1cont : Continuous g1 := H.proj1.continuous.comp (PeriodicC0.continuous g)
  have hg1per : Function.Periodic g1 twoPi := fun τ => by
    dsimp only [g1]; rw [PeriodicC0.periodic g τ]
  dsimp only [solveE1Fun]
  have hcont : Continuous (fun τ => propagator A₀ ω₀ (s + twoPi - τ) (g1 τ)) :=
    ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
      (continuous_const.sub continuous_id)).clm_apply hg1cont
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 twoPi) (hcont.intervalIntegrable twoPi (s + twoPi))).symm
  -- Shift the second integral [2π, s + 2π] back to [0, s]
  have hshift : ∫ τ in twoPi..(s + twoPi), propagator A₀ ω₀ (s + twoPi - τ) (g1 τ) =
      ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (s - τ) (g1 τ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun τ => propagator A₀ ω₀ (s + twoPi - τ) (g1 τ)) twoPi (a := (0 : ℝ)) (b := s)
    simp only [zero_add] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [show s + twoPi - (τ + twoPi) = s - τ by ring, hg1per τ]
  -- Factor M(s) out of the first integral [0, 2π]
  have hfirst : ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (s + twoPi - τ) (g1 τ) =
      propagator A₀ ω₀ s (∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ)) := by
    have hcont2 : Continuous (fun τ => propagator A₀ ω₀ (twoPi - τ) (g1 τ)) :=
      ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
        (continuous_const.sub continuous_id)).clm_apply hg1cont
    rw [← (propagator A₀ ω₀ s).intervalIntegral_comp_comm (hcont2.intervalIntegrable 0 twoPi)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hadd := propagator_add (A₀ := A₀) (ω₀ := ω₀) s (twoPi - τ)
    rw [show s + (twoPi - τ) = s + twoPi - τ by ring] at hadd
    rw [hadd]
    rfl
  rw [hsplit, hfirst, hshift, smul_add, ← map_smul, propagator_add]
  -- Combine `M(s) (M(2π) v₀ + I_g) = M(s) v₀` using `(I - M(2π)) v₀ = I_g`
  have hv₀ := congrArg Subtype.val (H.monodromyEquivE1.apply_symm_apply
    ⟨ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ), by
      have hcont2 : Continuous (fun τ => propagator A₀ ω₀ (twoPi - τ) (g1 τ)) :=
        ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
          (continuous_const.sub continuous_id)).clm_apply hg1cont
      refine ⟨?_, ?_⟩
      · rw [dot_smul_right, dot_intervalIntegral H.p hcont2]
        have h0 : ∀ τ, PeriodicC0.dot H.p (propagator A₀ ω₀ (twoPi - τ) (g1 τ)) = 0 := fun τ =>
          (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).1
        simp [h0]
      · rw [dot_smul_right, dot_intervalIntegral H.q hcont2]
        have h0 : ∀ τ, PeriodicC0.dot H.q (propagator A₀ ω₀ (twoPi - τ) (g1 τ)) = 0 := fun τ =>
          (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).2
        simp [h0]⟩)
  change (H.solveE1Initial g).1 - propagator A₀ ω₀ twoPi (H.solveE1Initial g).1 =
    ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ) at hv₀
  have hsum : propagator A₀ ω₀ twoPi (H.solveE1Initial g).1 +
      ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ) =
      (H.solveE1Initial g).1 := by
    rw [← hv₀]; abel
  calc (propagator A₀ ω₀ s * propagator A₀ ω₀ twoPi) (H.solveE1Initial g).1 +
        (propagator A₀ ω₀ s (ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ)) +
          ω₀⁻¹ • ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (s - τ) (g1 τ))
      = propagator A₀ ω₀ s (propagator A₀ ω₀ twoPi (H.solveE1Initial g).1 +
          ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi, propagator A₀ ω₀ (twoPi - τ) (g1 τ)) +
        ω₀⁻¹ • ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (s - τ) (g1 τ) := by
          rw [map_add, add_assoc]
          rfl
    _ = propagator A₀ ω₀ s (H.solveE1Initial g).1 +
        ω₀⁻¹ • ∫ τ in (0 : ℝ)..s, propagator A₀ ω₀ (s - τ) (g1 τ) := by rw [hsum]

theorem solveE1Fun_mem_E1 (g : PeriodicC0 n) (s : ℝ) : H.solveE1Fun g s ∈ H.E1 := by
  dsimp only [solveE1Fun]
  have h1 := H.propagator_mem_E1 s (H.solveE1Initial g).2
  have hcont : Continuous (fun τ => propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g τ))) :=
    ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
      (continuous_const.sub continuous_id)).clm_apply
      (H.proj1.continuous.comp (PeriodicC0.continuous g))
  have h2 : ω₀⁻¹ • ∫ τ in (0 : ℝ)..s,
      propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g τ)) ∈ H.E1 := by
    refine ⟨?_, ?_⟩
    · rw [dot_smul_right, dot_intervalIntegral H.p hcont]
      have h0 : ∀ τ, PeriodicC0.dot H.p
          (propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g τ))) = 0 := fun τ =>
        (H.propagator_mem_E1 (s - τ) (H.proj1_mem_E1 _)).1
      simp [h0]
    · rw [dot_smul_right, dot_intervalIntegral H.q hcont]
      have h0 : ∀ τ, PeriodicC0.dot H.q
          (propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g τ))) = 0 := fun τ =>
        (H.propagator_mem_E1 (s - τ) (H.proj1_mem_E1 _)).2
      simp [h0]
  exact H.E1.add_mem h1 h2

/-- Raw solution curve `u(s) = u₀(s) + u₁(s)` for `L u = g`, `g ∈ Y₁`. -/
noncomputable def solveLRaw (g : H.Y1) (s : ℝ) : Fin n → ℝ :=
  H.solveE0Fun g s + H.solveE1Fun g.1 s

/-- Raw derivative curve `u'(s) = ω₀⁻¹ (A₀ u(s) + g(s))`. -/
noncomputable def solveLRawDeriv (g : H.Y1) (s : ℝ) : Fin n → ℝ :=
  ω₀⁻¹ • (A₀ (H.solveLRaw g s) + PeriodicC0.eval g.1 s)

theorem solveLRaw_hasDerivAt (g : H.Y1) (s : ℝ) :
    HasDerivAt (H.solveLRaw g) (H.solveLRawDeriv g s) s := by
  let f1 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)
  let f2 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)
  have hf1cont : Continuous f1 := continuous_dot (PeriodicC0.continuous H.psi1) (PeriodicC0.continuous g.1)
  have hf2cont : Continuous f2 := continuous_dot (PeriodicC0.continuous H.psi2) (PeriodicC0.continuous g.1)
  let α₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ
  let β₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ
  let c₁ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, α₀ t
  let c₂ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, β₀ t
  have hα_deriv : HasDerivAt (fun t => α₀ t - c₁) (ω₀⁻¹ * f1 s) s := by
    have hFTC := intervalIntegral.integral_hasDerivAt_right (hf1cont.intervalIntegrable 0 s)
      (hf1cont.stronglyMeasurableAtFilter volume (𝓝 s)) hf1cont.continuousAt
    simpa using (hFTC.const_mul ω₀⁻¹).sub_const c₁
  have hβ_deriv : HasDerivAt (fun t => β₀ t - c₂) (ω₀⁻¹ * f2 s) s := by
    have hFTC := intervalIntegral.integral_hasDerivAt_right (hf2cont.intervalIntegrable 0 s)
      (hf2cont.stronglyMeasurableAtFilter volume (𝓝 s)) hf2cont.continuousAt
    simpa using (hFTC.const_mul ω₀⁻¹).sub_const c₂
  have hE0_deriv : HasDerivAt (H.solveE0Fun g)
      ((ω₀⁻¹ * f1 s) • PeriodicC0.eval H.phi1C0 s +
        (α₀ s - c₁) • PeriodicC0.eval (-H.phi2C0) s +
       ((ω₀⁻¹ * f2 s) • PeriodicC0.eval H.phi2C0 s +
        (β₀ s - c₂) • PeriodicC0.eval H.phi1C0 s)) s := by
    have h := (hα_deriv.smul (H.hasDerivAt_phi1C0 s)).add (hβ_deriv.smul (H.hasDerivAt_phi2C0 s))
    convert h using 1
    · funext t; rfl
    · abel
  have hE0_eq :
      (ω₀⁻¹ * f1 s) • PeriodicC0.eval H.phi1C0 s +
        (α₀ s - c₁) • PeriodicC0.eval (-H.phi2C0) s +
      ((ω₀⁻¹ * f2 s) • PeriodicC0.eval H.phi2C0 s +
        (β₀ s - c₂) • PeriodicC0.eval H.phi1C0 s) =
      ω₀⁻¹ • (A₀ (H.solveE0Fun g s) + H.proj0 (PeriodicC0.eval g.1 s)) := by
    have hA_phi1 : A₀ (PeriodicC0.eval H.phi1C0 s) = ω₀ • PeriodicC0.eval (-H.phi2C0) s := by
      have hL := congrArg (fun u => PeriodicC0.eval u s) H.L_phi1
      rw [H.eval_L] at hL
      exact (sub_eq_zero.mp hL).symm
    have hA_phi2 : A₀ (PeriodicC0.eval H.phi2C0 s) = ω₀ • PeriodicC0.eval H.phi1C0 s := by
      have hL := congrArg (fun u => PeriodicC0.eval u s) H.L_phi2
      rw [H.eval_L] at hL
      exact (sub_eq_zero.mp hL).symm
    dsimp only [solveE0Fun, α₀, β₀, c₁, c₂]
    rw [map_add, map_smul, map_smul, hA_phi1, hA_phi2, ← H.movingFrame_proj0 s (PeriodicC0.eval g.1 s)]
    have hω : ω₀ ≠ 0 := ne_of_gt H.ω₀_pos
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f1, f2]
    field_simp [hω]
    ring
  rw [hE0_eq] at hE0_deriv
  have htot := hE0_deriv.add (H.solveE1Fun_hasDerivAt g.1 s)
  convert htot using 1
  · funext u; rfl
  · dsimp only [solveLRawDeriv, solveLRaw]
    rw [← smul_add]
    congr 1
    rw [map_add]
    have hproj : H.proj0 (PeriodicC0.eval g.1 s) + H.proj1 (PeriodicC0.eval g.1 s) =
        PeriodicC0.eval g.1 s := by
      change H.proj0 (PeriodicC0.eval g.1 s) +
        (PeriodicC0.eval g.1 s - H.proj0 (PeriodicC0.eval g.1 s)) = _
      abel
    have hrearr : A₀ (H.solveE0Fun g s) + H.proj0 (PeriodicC0.eval g.1 s) +
        (A₀ (H.solveE1Fun g.1 s) + H.proj1 (PeriodicC0.eval g.1 s)) =
        A₀ (H.solveE0Fun g s) + A₀ (H.solveE1Fun g.1 s) +
        (H.proj0 (PeriodicC0.eval g.1 s) + H.proj1 (PeriodicC0.eval g.1 s)) := by abel
    rw [hrearr, hproj]

theorem solveLRaw_continuous (g : H.Y1) : Continuous (H.solveLRaw g) :=
  continuous_iff_continuousAt.mpr fun s => (H.solveLRaw_hasDerivAt g s).continuousAt

theorem solveLRaw_periodic (g : H.Y1) : Function.Periodic (H.solveLRaw g) twoPi := fun s => by
  dsimp only [solveLRaw]
  have hE0_per : H.solveE0Fun g (s + twoPi) = H.solveE0Fun g s := by
    dsimp only [solveE0Fun]
    have hf1cont := continuous_dot (PeriodicC0.continuous H.psi1) (PeriodicC0.continuous g.1)
    have hf2cont := continuous_dot (PeriodicC0.continuous H.psi2) (PeriodicC0.continuous g.1)
    have hf1per : Function.Periodic
        (fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)) twoPi :=
      fun τ => by dsimp only; rw [PeriodicC0.periodic H.psi1 τ, PeriodicC0.periodic g.1 τ]
    have hf2per : Function.Periodic
        (fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)) twoPi :=
      fun τ => by dsimp only; rw [PeriodicC0.periodic H.psi2 τ, PeriodicC0.periodic g.1 τ]
    have hz1 : ∫ τ in (0 : ℝ)..twoPi,
        PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ) = 0 := by
      have hg1 : H.ell1 g.1 = 0 := g.2.1
      simp only [ell1, PeriodicC0.pairingCLM_apply] at hg1
      exact (mul_eq_zero.mp hg1).resolve_left (inv_ne_zero (ne_of_gt twoPi_pos))
    have hz2 : ∫ τ in (0 : ℝ)..twoPi,
        PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ) = 0 := by
      have hg2 : H.ell2 g.1 = 0 := g.2.2
      simp only [ell2, PeriodicC0.pairingCLM_apply] at hg2
      exact (mul_eq_zero.mp hg2).resolve_left (inv_ne_zero (ne_of_gt twoPi_pos))
    have hp1 := periodic_integral_of_zero_mean hf1cont hf1per hz1 s
    have hp2 := periodic_integral_of_zero_mean hf2cont hf2per hz2 s
    dsimp only at hp1 hp2
    rw [hp1, hp2, PeriodicC0.periodic H.phi1C0 s, PeriodicC0.periodic H.phi2C0 s]
  rw [hE0_per, H.solveE1Fun_periodic g.1 s]

theorem solveLRawDeriv_continuous (g : H.Y1) : Continuous (H.solveLRawDeriv g) :=
  Continuous.const_smul
    ((A₀.continuous.comp (H.solveLRaw_continuous g)).add (PeriodicC0.continuous g.1)) ω₀⁻¹

theorem solveLRawDeriv_periodic (g : H.Y1) : Function.Periodic (H.solveLRawDeriv g) twoPi := fun s => by
  dsimp only [solveLRawDeriv]
  rw [H.solveLRaw_periodic g s, PeriodicC0.periodic g.1 s]

/-- Solve `L u = g` for `g ∈ Y₁` with `u ∈ X₁`, returning a `PeriodicC1 n` curve. -/
noncomputable def solveLFun (g : H.Y1) : PeriodicC1 n :=
  PeriodicC1.mk'
    (PeriodicC0.ofPeriodic (H.solveLRaw g) (H.solveLRaw_continuous g) (H.solveLRaw_periodic g))
    (PeriodicC0.ofPeriodic (H.solveLRawDeriv g) (H.solveLRawDeriv_continuous g)
      (H.solveLRawDeriv_periodic g))
    (H.solveLRaw_hasDerivAt g)

/-- `L (solveLFun g) = g` for every `g ∈ Y₁`. -/
theorem L_solveLFun (g : H.Y1) : H.L (H.solveLFun g) = g.1 := by
  apply PeriodicC0.ext
  intro s
  rw [H.eval_L]
  change ω₀ • (ω₀⁻¹ • (A₀ (PeriodicC1.eval (H.solveLFun g) s) + PeriodicC0.eval g.1 s)) -
    A₀ (PeriodicC1.eval (H.solveLFun g) s) = PeriodicC0.eval g.1 s
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt H.ω₀_pos), one_smul, add_sub_cancel_left]

/-- `solveLFun g ∈ X₁` for every `g ∈ Y₁`. -/
theorem solveLFun_mem_X1 (g : H.Y1) : H.solveLFun g ∈ H.X1Submodule := by
  let f1 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)
  let f2 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)
  let α₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ
  let β₀ : ℝ → ℝ := fun t => ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ
  let c₁ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, α₀ t
  let c₂ : ℝ := twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, β₀ t
  have hf1cont : Continuous f1 := continuous_dot (PeriodicC0.continuous H.psi1) (PeriodicC0.continuous g.1)
  have hf2cont : Continuous f2 := continuous_dot (PeriodicC0.continuous H.psi2) (PeriodicC0.continuous g.1)
  have hα₀cont : Continuous α₀ := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => hf1cont.intervalIntegrable a b) 0)
  have hβ₀cont : Continuous β₀ := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => hf2cont.intervalIntegrable a b) 0)
  refine ⟨?_, ?_⟩
  · change H.ell1 (PeriodicC1.valCLM (H.solveLFun g)) = 0
    simp only [ell1, PeriodicC0.pairingCLM_apply]
    have hdot : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s)
        (PeriodicC0.eval (PeriodicC1.valCLM (H.solveLFun g)) s) = α₀ s - c₁ := fun s => by
      change PeriodicC0.dot (PeriodicC0.eval H.psi1 s)
        (((α₀ s - c₁) • PeriodicC0.eval H.phi1C0 s + (β₀ s - c₂) • PeriodicC0.eval H.phi2C0 s) +
          H.solveE1Fun g.1 s) = α₀ s - c₁
      rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right,
        H.dot_psi1_phi1, H.dot_psi1_phi2, H.dot_psi1_of_mem_E1 s (H.solveE1Fun_mem_E1 g.1 s)]
      ring
    simp_rw [hdot]
    rw [intervalIntegral.integral_sub (hα₀cont.intervalIntegrable 0 twoPi)
        (continuous_const.intervalIntegrable 0 twoPi),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [c₁]
    have h2pi : twoPi ≠ 0 := ne_of_gt twoPi_pos
    field_simp [h2pi]
    ring
  · change H.ell2 (PeriodicC1.valCLM (H.solveLFun g)) = 0
    simp only [ell2, PeriodicC0.pairingCLM_apply]
    have hdot : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi2 s)
        (PeriodicC0.eval (PeriodicC1.valCLM (H.solveLFun g)) s) = β₀ s - c₂ := fun s => by
      change PeriodicC0.dot (PeriodicC0.eval H.psi2 s)
        (((α₀ s - c₁) • PeriodicC0.eval H.phi1C0 s + (β₀ s - c₂) • PeriodicC0.eval H.phi2C0 s) +
          H.solveE1Fun g.1 s) = β₀ s - c₂
      rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right,
        H.dot_psi2_phi1, H.dot_psi2_phi2, H.dot_psi2_of_mem_E1 s (H.solveE1Fun_mem_E1 g.1 s)]
      ring
    simp_rw [hdot]
    rw [intervalIntegral.integral_sub (hβ₀cont.intervalIntegrable 0 twoPi)
        (continuous_const.intervalIntegrable 0 twoPi),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [c₂]
    have h2pi : twoPi ≠ 0 := ne_of_gt twoPi_pos
    field_simp [h2pi]
    ring

/-- **Injectivity of `L` on `X₁`:** if `w ∈ X₁` and `L w = 0`, then `w = 0`. -/
theorem eq_zero_of_L_eq_zero_of_mem_X1 {w : PeriodicC1 n} (hw : w ∈ H.X1Submodule)
    (hLw : H.L w = 0) : w = 0 := by
  have hw_ode : ∀ s, PeriodicC1.evalDeriv w s = ω₀⁻¹ • A₀ (PeriodicC1.eval w s) := fun s => by
    have h := congrArg (fun u => PeriodicC0.eval u s) hLw
    rw [H.eval_L, PeriodicC0.eval_zero, sub_eq_zero] at h
    have h1 := congrArg (fun v => ω₀⁻¹ • v) h
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt H.ω₀_pos)] using h1
  -- First: `⟨ψ₁, w⟩` and `⟨ψ₂, w⟩` are constant, hence zero by `ℓ₁ w = ℓ₂ w = 0`
  have hdot1_zero : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.eval w s) = 0 := by
    have hderiv : ∀ s, HasDerivAt
        (fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC1.eval w τ)) 0 s := fun s => by
      have hd := hasDerivAt_dot (H.hasDerivAt_psi1 s) (PeriodicC1.hasDerivAt w s)
      convert hd using 1
      rw [hw_ode s, dot_smul_right, H.dot_psi1_map]
      have hneg : PeriodicC0.dot (-PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) =
          -PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) := by
        simpa using dot_smul_left (-1 : ℝ) (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s)
      change (0 : ℝ) = PeriodicC0.dot (-PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) +
        ω₀⁻¹ * (ω₀ * PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s))
      rw [hneg]
      have hω : ω₀ ≠ 0 := ne_of_gt H.ω₀_pos
      field_simp [hω]
      ring
    have hconst : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.eval w s) =
        PeriodicC0.dot (PeriodicC0.eval H.psi1 0) (PeriodicC1.eval w 0) := fun s =>
      is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
        (fun τ => (hderiv τ).deriv) s 0
    have h0 : PeriodicC0.dot (PeriodicC0.eval H.psi1 0) (PeriodicC1.eval w 0) = 0 := by
      have h1 : H.ell1 (PeriodicC1.valCLM w) = 0 := hw.1
      simp only [ell1, PeriodicC0.pairingCLM_apply] at h1
      have h2 : ∫ s in (0 : ℝ)..twoPi,
          PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.eval w s) =
          twoPi * PeriodicC0.dot (PeriodicC0.eval H.psi1 0) (PeriodicC1.eval w 0) := by
        simp_rw [hconst]
        simp [sub_zero, smul_eq_mul]
      change twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi,
        PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.eval w s) = 0 at h1
      rw [h2, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt twoPi_pos), one_mul] at h1
      exact h1
    intro s; rw [hconst s, h0]
  have hdot2_zero : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) = 0 := by
    have hderiv : ∀ s, HasDerivAt
        (fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC1.eval w τ)) 0 s := fun s => by
      have hd := hasDerivAt_dot (H.hasDerivAt_psi2 s) (PeriodicC1.hasDerivAt w s)
      convert hd using 1
      rw [hw_ode s, dot_smul_right, H.dot_psi2_map]
      have hω : ω₀ ≠ 0 := ne_of_gt H.ω₀_pos
      field_simp [hω]
      ring
    have hconst : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) =
        PeriodicC0.dot (PeriodicC0.eval H.psi2 0) (PeriodicC1.eval w 0) := fun s =>
      is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
        (fun τ => (hderiv τ).deriv) s 0
    have h0 : PeriodicC0.dot (PeriodicC0.eval H.psi2 0) (PeriodicC1.eval w 0) = 0 := by
      have h1 : H.ell2 (PeriodicC1.valCLM w) = 0 := hw.2
      simp only [ell2, PeriodicC0.pairingCLM_apply] at h1
      have h2 : ∫ s in (0 : ℝ)..twoPi,
          PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) =
          twoPi * PeriodicC0.dot (PeriodicC0.eval H.psi2 0) (PeriodicC1.eval w 0) := by
        simp_rw [hconst]
        simp [sub_zero, smul_eq_mul]
      change twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi,
        PeriodicC0.dot (PeriodicC0.eval H.psi2 s) (PeriodicC1.eval w s) = 0 at h1
      rw [h2, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt twoPi_pos), one_mul] at h1
      exact h1
    intro s; rw [hconst s, h0]
  -- Hence `w(0) ∈ E₁` (since `ψ₁ 0 = p`, `ψ₂ 0 = q`)
  have hw0_E1 : PeriodicC1.eval w 0 ∈ H.E1 := by
    have h1 := hdot1_zero 0
    have h2 := hdot2_zero 0
    change PeriodicC0.dot (Real.cos 0 • H.p - Real.sin 0 • H.q) (PeriodicC1.eval w 0) = 0 at h1
    change PeriodicC0.dot (Real.sin 0 • H.p + Real.cos 0 • H.q) (PeriodicC1.eval w 0) = 0 at h2
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  -- Second: `M(-s) (w s)` is constant, so `w s = M(s) (w 0)` for all `s`
  have hw_prop : ∀ s, PeriodicC1.eval w s = propagator A₀ ω₀ s (PeriodicC1.eval w 0) := by
    have hderiv : ∀ s, HasDerivAt (fun τ => propagator A₀ ω₀ (-τ) (PeriodicC1.eval w τ)) 0 s :=
      fun s => by
        have hMneg : HasDerivAt (fun τ => propagator A₀ ω₀ (-τ))
            (-((ω₀⁻¹ • A₀) * propagator A₀ ω₀ (-s))) s := by
          have hc := (hasDerivAt_propagator (A₀ := A₀) (ω₀ := ω₀) (-s)).scomp s (hasDerivAt_neg s)
          simpa [Function.comp_def] using hc
        have hprod := hMneg.clm_apply (PeriodicC1.hasDerivAt w s)
        convert hprod using 1
        rw [hw_ode s, map_smul]
        have hcomm : propagator A₀ ω₀ (-s) * (ω₀⁻¹ • A₀) =
            (ω₀⁻¹ • A₀) * propagator A₀ ω₀ (-s) :=
          propagator_commute_gen (A₀ := A₀) (ω₀ := ω₀) (-s)
        change 0 = -(ω₀⁻¹ • A₀ (propagator A₀ ω₀ (-s) (PeriodicC1.eval w s))) +
          ω₀⁻¹ • propagator A₀ ω₀ (-s) (A₀ (PeriodicC1.eval w s))
        have happly : propagator A₀ ω₀ (-s) (ω₀⁻¹ • A₀ (PeriodicC1.eval w s)) =
            ω₀⁻¹ • A₀ (propagator A₀ ω₀ (-s) (PeriodicC1.eval w s)) := by
          exact congrArg (fun T => T (PeriodicC1.eval w s)) hcomm
        rw [map_smul] at happly
        rw [happly, neg_add_cancel]
    intro s
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
      (fun τ => (hderiv τ).deriv) s 0
    rw [neg_zero, propagator_zero] at hconst
    have hmul := congrArg (propagator A₀ ω₀ s) hconst
    change (propagator A₀ ω₀ s * propagator A₀ ω₀ (-s)) (PeriodicC1.eval w s) =
      propagator A₀ ω₀ s (PeriodicC1.eval w 0) at hmul
    rw [propagator_neg_mul] at hmul
    exact hmul
  -- Periodicity `w(2π) = w(0)` and non-resonance give `w(0) = 0`, hence `w = 0`!
  have hw0_zero : PeriodicC1.eval w 0 = 0 := by
    have hper : PeriodicC1.eval w twoPi = PeriodicC1.eval w 0 := by
      simpa using PeriodicC1.periodic w 0
    have hfix : (ContinuousLinearMap.id ℝ (Fin n → ℝ) - propagator A₀ ω₀ twoPi)
        (PeriodicC1.eval w 0) = 0 := by
      change PeriodicC1.eval w 0 - propagator A₀ ω₀ twoPi (PeriodicC1.eval w 0) = 0
      rw [← hw_prop twoPi, hper, sub_self]
    exact H.nonresonant _ hw0_E1.1 hw0_E1.2 hfix
  apply PeriodicC1.ext
  intro s
  rw [hw_prop s, hw0_zero, map_zero]
  rfl

/-- Explicit norm bound `‖solveLFun g‖ ≤ C * ‖g‖`, proving continuity of the inverse `solveL`
directly without invoking the Open Mapping Theorem. -/
theorem exists_bound_solveLFun :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H.Y1, ‖H.solveLFun g‖ ≤ C * ‖g‖ := by
  -- Bound the propagator norm on `[0, 2π]`
  obtain ⟨Mexp, hMexp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := twoPi)).exists_bound_of_continuousOn
    (continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).continuousOn
  let M : ℝ := max Mexp 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := le_trans (by norm_num) hM_ge1
  have hM_le : ∀ τ ∈ Set.Icc (0 : ℝ) twoPi, ‖propagator A₀ ω₀ τ‖ ≤ M := fun τ hτ =>
    le_trans (hMexp τ hτ) (le_max_left _ _)
  let K0 : ℝ := 2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi1‖ * ‖H.phi1C0‖ + ‖H.psi2‖ * ‖H.phi2C0‖)
  let Ku : ℝ := K0 + M * (‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ + 1) *
      (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi)
  let C : ℝ := max Ku (ω₀⁻¹ * (‖A₀‖ * Ku + 1))
  have hKu_nn : 0 ≤ Ku := by
    dsimp only [Ku, K0]
    have hω : 0 ≤ ω₀⁻¹ := inv_nonneg.mpr (le_of_lt H.ω₀_pos)
    have h2pi : 0 ≤ twoPi := le_of_lt twoPi_pos
    positivity
  have hC_nn : 0 ≤ C := le_trans hKu_nn (le_max_left _ _)
  refine ⟨C, hC_nn, fun g => ?_⟩
  -- Bound `‖valCLM (solveLFun g)‖ ≤ Ku * ‖g‖` by checking `s ∈ [0, 2π]` (using `2π`-periodicity!)
  have hval_le : ‖PeriodicC1.valCLM (H.solveLFun g)‖ ≤ Ku * ‖g‖ := by
    rw [PeriodicC0.norm_le_iff (mul_nonneg hKu_nn (norm_nonneg g))]
    intro t
    -- Shift `t` into `[0, 2π]`
    let k : ℤ := ⌊t / twoPi⌋
    let s : ℝ := t - (k : ℝ) * twoPi
    have hs0 : 0 ≤ s := by
      have : (k : ℝ) * twoPi ≤ t := (le_div_iff₀ twoPi_pos).mp (Int.floor_le _)
      linarith
    have hs1 : s ≤ twoPi := by
      have : t < ((k : ℝ) + 1) * twoPi := (div_lt_iff₀ twoPi_pos).mp (Int.lt_floor_add_one _)
      linarith
    have hper : PeriodicC0.eval (PeriodicC1.valCLM (H.solveLFun g)) t =
        PeriodicC0.eval (PeriodicC1.valCLM (H.solveLFun g)) s := by
      have hts : t = s + (k : ℝ) * twoPi := by ring
      rw [hts]
      simpa [zsmul_eq_mul] using (PeriodicC0.periodic (PeriodicC1.valCLM (H.solveLFun g))).int_mul k s
    rw [hper]
    change ‖H.solveE0Fun g s + H.solveE1Fun g.1 s‖ ≤ Ku * ‖g‖
    -- Bound E₀ part on `[0, 2π]`
    have hE0_le : ‖H.solveE0Fun g s‖ ≤ K0 * ‖g‖ := by
      dsimp only [solveE0Fun]
      let f1 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)
      let f2 : ℝ → ℝ := fun τ => PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)
      have hf1_le : ∀ τ, |f1 τ| ≤ (n : ℝ) * ‖H.psi1‖ * ‖g‖ := fun τ => by
        dsimp only [f1]
        calc |PeriodicC0.dot (PeriodicC0.eval H.psi1 τ) (PeriodicC0.eval g.1 τ)|
            ≤ (n : ℝ) * ‖PeriodicC0.eval H.psi1 τ‖ * ‖PeriodicC0.eval g.1 τ‖ :=
              PeriodicC0.abs_dot_le _ _
          _ ≤ (n : ℝ) * ‖H.psi1‖ * ‖g‖ := by
              have h1 : (n : ℝ) * ‖PeriodicC0.eval H.psi1 τ‖ ≤ (n : ℝ) * ‖H.psi1‖ :=
                mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le H.psi1 τ) (Nat.cast_nonneg n)
              exact mul_le_mul h1 (PeriodicC0.norm_eval_le g.1 τ) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))
      have hf2_le : ∀ τ, |f2 τ| ≤ (n : ℝ) * ‖H.psi2‖ * ‖g‖ := fun τ => by
        dsimp only [f2]
        calc |PeriodicC0.dot (PeriodicC0.eval H.psi2 τ) (PeriodicC0.eval g.1 τ)|
            ≤ (n : ℝ) * ‖PeriodicC0.eval H.psi2 τ‖ * ‖PeriodicC0.eval g.1 τ‖ :=
              PeriodicC0.abs_dot_le _ _
          _ ≤ (n : ℝ) * ‖H.psi2‖ * ‖g‖ := by
              have h1 : (n : ℝ) * ‖PeriodicC0.eval H.psi2 τ‖ ≤ (n : ℝ) * ‖H.psi2‖ :=
                mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le H.psi2 τ) (Nat.cast_nonneg n)
              exact mul_le_mul h1 (PeriodicC0.norm_eval_le g.1 τ) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))
      have hα₀_le : ∀ t ∈ Set.Icc (0 : ℝ) twoPi,
          |ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ| ≤ ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi) := by
        intro t ht
        rw [abs_mul, abs_of_pos (inv_pos.mpr H.ω₀_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
        have hint : ‖∫ τ in (0 : ℝ)..t, f1 τ‖ ≤ ((n : ℝ) * ‖H.psi1‖ * ‖g‖) * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => by
            rw [Real.norm_eq_abs]; exact hf1_le τ
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
        exact le_trans hint (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) (norm_nonneg _)))
      have hβ₀_le : ∀ t ∈ Set.Icc (0 : ℝ) twoPi,
          |ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ| ≤ ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi) := by
        intro t ht
        rw [abs_mul, abs_of_pos (inv_pos.mpr H.ω₀_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
        have hint : ‖∫ τ in (0 : ℝ)..t, f2 τ‖ ≤ ((n : ℝ) * ‖H.psi2‖ * ‖g‖) * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => by
            rw [Real.norm_eq_abs]; exact hf2_le τ
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
        exact le_trans hint (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) (norm_nonneg _)))
      have hc₁_le : |twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ| ≤
          ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr twoPi_pos)]
        have hint : ‖∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ‖ ≤
            (ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi)) * |twoPi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            rw [Set.uIoc_of_le (le_of_lt twoPi_pos)] at ht
            rw [Real.norm_eq_abs]
            exact hα₀_le t ⟨le_of_lt ht.1, ht.2⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos twoPi_pos] at hint
        calc twoPi⁻¹ * |∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ|
            ≤ twoPi⁻¹ * ((ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi)) * twoPi) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt twoPi_pos))
          _ = ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi) := by
              rw [← mul_assoc, mul_comm twoPi⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt twoPi_pos), mul_one]
      have hc₂_le : |twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ| ≤
          ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr twoPi_pos)]
        have hint : ‖∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ‖ ≤
            (ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi)) * |twoPi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            rw [Set.uIoc_of_le (le_of_lt twoPi_pos)] at ht
            rw [Real.norm_eq_abs]
            exact hβ₀_le t ⟨le_of_lt ht.1, ht.2⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos twoPi_pos] at hint
        calc twoPi⁻¹ * |∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ|
            ≤ twoPi⁻¹ * ((ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi)) * twoPi) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt twoPi_pos))
          _ = ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi) := by
              rw [← mul_assoc, mul_comm twoPi⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt twoPi_pos), mul_one]
      have hterm1 : ‖((ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ) -
            twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ) •
            PeriodicC0.eval H.phi1C0 s‖ ≤
          2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi1‖ * ‖H.phi1C0‖) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ| ≤
            2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi)) := by
          calc |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ) -
                twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ|
              ≤ |ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ| +
                |twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ| :=
                abs_sub _ _
            _ ≤ ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi) +
                ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi) :=
                add_le_add (hα₀_le s ⟨hs0, hs1⟩) hc₁_le
            _ = 2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi)) := by ring
        calc |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ| *
              ‖PeriodicC0.eval H.phi1C0 s‖
            ≤ (2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi1‖ * ‖g‖ * twoPi))) * ‖H.phi1C0‖ :=
              mul_le_mul habs (PeriodicC0.norm_eval_le H.phi1C0 s) (norm_nonneg _)
                (by have := inv_nonneg.mpr (le_of_lt H.ω₀_pos); have := le_of_lt twoPi_pos; positivity)
          _ = 2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi1‖ * ‖H.phi1C0‖) * ‖g‖ := by ring
      have hterm2 : ‖((ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ) -
            twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ) •
            PeriodicC0.eval H.phi2C0 s‖ ≤
          2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi2‖ * ‖H.phi2C0‖) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ| ≤
            2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi)) := by
          calc |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ) -
                twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ|
              ≤ |ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ| +
                |twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ| :=
                abs_sub _ _
            _ ≤ ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi) +
                ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi) :=
                add_le_add (hβ₀_le s ⟨hs0, hs1⟩) hc₂_le
            _ = 2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi)) := by ring
        calc |(ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ| *
              ‖PeriodicC0.eval H.phi2C0 s‖
            ≤ (2 * (ω₀⁻¹ * ((n : ℝ) * ‖H.psi2‖ * ‖g‖ * twoPi))) * ‖H.phi2C0‖ :=
              mul_le_mul habs (PeriodicC0.norm_eval_le H.phi2C0 s) (norm_nonneg _)
                (by have := inv_nonneg.mpr (le_of_lt H.ω₀_pos); have := le_of_lt twoPi_pos; positivity)
          _ = 2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi2‖ * ‖H.phi2C0‖) * ‖g‖ := by ring
      calc ‖((ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f1 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f1 τ) •
              PeriodicC0.eval H.phi1C0 s +
            ((ω₀⁻¹ * ∫ τ in (0 : ℝ)..s, f2 τ) -
              twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, ω₀⁻¹ * ∫ τ in (0 : ℝ)..t, f2 τ) •
              PeriodicC0.eval H.phi2C0 s‖
          ≤ 2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi1‖ * ‖H.phi1C0‖) * ‖g‖ +
            2 * ω₀⁻¹ * twoPi * (n : ℝ) * (‖H.psi2‖ * ‖H.phi2C0‖) * ‖g‖ :=
            le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
        _ = K0 * ‖g‖ := by dsimp only [K0]; ring
    -- Bound E₁ part on `[0, 2π]`
    have hE1_le : ‖H.solveE1Fun g.1 s‖ ≤
        M * (‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ + 1) *
          (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
      dsimp only [solveE1Fun]
      have hIg_le : ‖ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi,
          propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖ ≤
          (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr H.ω₀_pos)]
        have hint : ‖∫ τ in (0 : ℝ)..twoPi,
            propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖ ≤
            (M * ‖H.proj1‖ * ‖g‖) * |twoPi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
            rw [Set.uIoc_of_le (le_of_lt twoPi_pos)] at hτ
            have hmem : twoPi - τ ∈ Set.Icc (0 : ℝ) twoPi := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
            calc ‖propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
                ≤ ‖propagator A₀ ω₀ (twoPi - τ)‖ * ‖H.proj1 (PeriodicC0.eval g.1 τ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * (‖H.proj1‖ * ‖g‖) :=
                  mul_le_mul (hM_le _ hmem)
                    (le_trans (H.proj1.le_opNorm _)
                      (mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le g.1 τ) (norm_nonneg _)))
                    (norm_nonneg _) hM_nn
              _ = M * ‖H.proj1‖ * ‖g‖ := by ring
        rw [sub_zero, abs_of_pos twoPi_pos] at hint
        calc ω₀⁻¹ * ‖∫ τ in (0 : ℝ)..twoPi,
              propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
            ≤ ω₀⁻¹ * ((M * ‖H.proj1‖ * ‖g‖) * twoPi) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
          _ = (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by ring
      have hv₀_le : ‖(H.solveE1Initial g.1).1‖ ≤
          ‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ *
            ((ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖) := by
        have hmem : ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi,
            propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ)) ∈ H.E1 := by
          have hcont2 : Continuous (fun τ =>
              propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))) :=
            ((continuous_propagator (A₀ := A₀) (ω₀ := ω₀)).comp
              (continuous_const.sub continuous_id)).clm_apply
              (H.proj1.continuous.comp (PeriodicC0.continuous g.1))
          refine ⟨?_, ?_⟩
          · rw [dot_smul_right, dot_intervalIntegral H.p hcont2]
            have h0 : ∀ τ, PeriodicC0.dot H.p
                (propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))) = 0 := fun τ =>
              (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).1
            simp [h0]
          · rw [dot_smul_right, dot_intervalIntegral H.q hcont2]
            have h0 : ∀ τ, PeriodicC0.dot H.q
                (propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ))) = 0 := fun τ =>
              (H.propagator_mem_E1 (twoPi - τ) (H.proj1_mem_E1 _)).2
            simp [h0]
        have h1 := (H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1).le_opNorm
          ⟨ω₀⁻¹ • ∫ τ in (0 : ℝ)..twoPi,
            propagator A₀ ω₀ (twoPi - τ) (H.proj1 (PeriodicC0.eval g.1 τ)), hmem⟩
        exact le_trans h1 (mul_le_mul_of_nonneg_left hIg_le (norm_nonneg _))
      have hterm1 : ‖propagator A₀ ω₀ s (H.solveE1Initial g.1).1‖ ≤
          M * ‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ *
            (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
        calc ‖propagator A₀ ω₀ s (H.solveE1Initial g.1).1‖
            ≤ ‖propagator A₀ ω₀ s‖ * ‖(H.solveE1Initial g.1).1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ *
                ((ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖)) :=
              mul_le_mul (hM_le s ⟨hs0, hs1⟩) hv₀_le (norm_nonneg _) hM_nn
          _ = M * ‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ *
                (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by ring
      have hterm2 : ‖ω₀⁻¹ • ∫ τ in (0 : ℝ)..s,
          propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖ ≤
          (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr H.ω₀_pos)]
        have hint : ‖∫ τ in (0 : ℝ)..s,
            propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖ ≤
            (M * ‖H.proj1‖ * ‖g‖) * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
            rw [Set.uIoc_of_le hs0] at hτ
            have hmem : s - τ ∈ Set.Icc (0 : ℝ) twoPi := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
            calc ‖propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
                ≤ ‖propagator A₀ ω₀ (s - τ)‖ * ‖H.proj1 (PeriodicC0.eval g.1 τ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * (‖H.proj1‖ * ‖g‖) :=
                  mul_le_mul (hM_le _ hmem)
                    (le_trans (H.proj1.le_opNorm _)
                      (mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le g.1 τ) (norm_nonneg _)))
                    (norm_nonneg _) hM_nn
              _ = M * ‖H.proj1‖ * ‖g‖ := by ring
        rw [sub_zero, abs_of_nonneg hs0] at hint
        calc ω₀⁻¹ * ‖∫ τ in (0 : ℝ)..s,
              propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
            ≤ ω₀⁻¹ * ((M * ‖H.proj1‖ * ‖g‖) * twoPi) :=
              mul_le_mul_of_nonneg_left
                (le_trans hint (mul_le_mul_of_nonneg_left hs1 (by positivity)))
                (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
          _ = (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by ring
      have hterm2' : ‖ω₀⁻¹ • ∫ τ in (0 : ℝ)..s,
          propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖ ≤
          M * (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
        have hnn : 0 ≤ (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by
          have := inv_nonneg.mpr (le_of_lt H.ω₀_pos); have := le_of_lt twoPi_pos; positivity
        calc ‖ω₀⁻¹ • ∫ τ in (0 : ℝ)..s,
              propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
            ≤ 1 * ((ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖) := by simpa using hterm2
          _ ≤ M * ((ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖) :=
              mul_le_mul_of_nonneg_right hM_ge1 hnn
          _ = M * (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by ring
      calc ‖propagator A₀ ω₀ s (H.solveE1Initial g.1).1 +
            ω₀⁻¹ • ∫ τ in (0 : ℝ)..s,
              propagator A₀ ω₀ (s - τ) (H.proj1 (PeriodicC0.eval g.1 τ))‖
          ≤ M * ‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ *
              (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ +
            M * (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ :=
            le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2')
        _ = M * (‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ + 1) *
              (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ := by ring
    calc ‖H.solveE0Fun g s + H.solveE1Fun g.1 s‖
        ≤ K0 * ‖g‖ + M * (‖(H.monodromyEquivE1.symm : H.E1 →L[ℝ] H.E1)‖ + 1) *
            (ω₀⁻¹ * M * ‖H.proj1‖ * twoPi) * ‖g‖ :=
          le_trans (norm_add_le _ _) (add_le_add hE0_le hE1_le)
      _ = Ku * ‖g‖ := by dsimp only [Ku]; ring
  -- Bound `‖derivCLM (solveLFun g)‖ ≤ ω₀⁻¹ * (‖A₀‖ * Ku + 1) * ‖g‖` from `u' = ω₀⁻¹ (A₀ u + g)`
  have hderiv_le : ‖PeriodicC1.derivCLM (H.solveLFun g)‖ ≤
      (ω₀⁻¹ * (‖A₀‖ * Ku + 1)) * ‖g‖ := by
    have hnn : 0 ≤ ω₀⁻¹ * (‖A₀‖ * Ku + 1) := by
      have := inv_nonneg.mpr (le_of_lt H.ω₀_pos); positivity
    rw [PeriodicC0.norm_le_iff (mul_nonneg hnn (norm_nonneg g))]
    intro s
    change ‖ω₀⁻¹ • (A₀ (PeriodicC1.eval (H.solveLFun g) s) + PeriodicC0.eval g.1 s)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr H.ω₀_pos)]
    calc ω₀⁻¹ * ‖A₀ (PeriodicC1.eval (H.solveLFun g) s) + PeriodicC0.eval g.1 s‖
        ≤ ω₀⁻¹ * (‖A₀ (PeriodicC1.eval (H.solveLFun g) s)‖ + ‖PeriodicC0.eval g.1 s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
      _ ≤ ω₀⁻¹ * (‖A₀‖ * (Ku * ‖g‖) + ‖g‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (PeriodicC0.norm_eval_le g.1 s))
            (inv_nonneg.mpr (le_of_lt H.ω₀_pos))
          exact le_trans (A₀.le_opNorm _)
            (mul_le_mul_of_nonneg_left
              (le_trans (PeriodicC0.norm_eval_le (PeriodicC1.valCLM (H.solveLFun g)) s) hval_le)
              (norm_nonneg A₀))
      _ = (ω₀⁻¹ * (‖A₀‖ * Ku + 1)) * ‖g‖ := by ring
  rw [PeriodicC1.norm_eq_max]
  exact max_le
    (le_trans hval_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g)))
    (le_trans hderiv_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g)))

/-- Continuous linear map `L_on_X1 : X₁ →L[ℝ] Y₁`. -/
noncomputable def L_on_X1 : H.X1 →L[ℝ] H.Y1 :=
  (H.L.comp H.X1Submodule.subtypeL).codRestrict H.Y1Submodule fun w =>
    ⟨H.ell1_L w.1, H.ell2_L w.1⟩

/-- Continuous linear inverse `solveL : Y₁ →L[ℝ] X₁` of `L_on_X1`. -/
noncomputable def solveL : H.Y1 →L[ℝ] H.X1 :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨H.solveLFun g, H.solveLFun_mem_X1 g⟩
      map_add' := fun g₁ g₂ => by
        apply Subtype.ext
        have hLw : H.L (H.solveLFun (g₁ + g₂) - (H.solveLFun g₁ + H.solveLFun g₂)) = 0 := by
          rw [map_sub, map_add, H.L_solveLFun, H.L_solveLFun, H.L_solveLFun]
          exact sub_self _
        have hmem : H.solveLFun (g₁ + g₂) - (H.solveLFun g₁ + H.solveLFun g₂) ∈ H.X1Submodule :=
          H.X1Submodule.sub_mem (H.solveLFun_mem_X1 _)
            (H.X1Submodule.add_mem (H.solveLFun_mem_X1 _) (H.solveLFun_mem_X1 _))
        exact sub_eq_zero.mp (H.eq_zero_of_L_eq_zero_of_mem_X1 hmem hLw)
      map_smul' := fun c g => by
        apply Subtype.ext
        have hLw : H.L (H.solveLFun (c • g) - c • H.solveLFun g) = 0 := by
          rw [map_sub, map_smul, H.L_solveLFun, H.L_solveLFun]
          exact sub_self _
        have hmem : H.solveLFun (c • g) - c • H.solveLFun g ∈ H.X1Submodule :=
          H.X1Submodule.sub_mem (H.solveLFun_mem_X1 _)
            (H.X1Submodule.smul_mem c (H.solveLFun_mem_X1 _))
        exact sub_eq_zero.mp (H.eq_zero_of_L_eq_zero_of_mem_X1 hmem hLw) }
    (Classical.choose H.exists_bound_solveLFun)
    (Classical.choose_spec H.exists_bound_solveLFun).2

/-- **Fredholm index-0 isomorphism** `L_equiv : X₁ ≃L[ℝ] Y₁`. -/
noncomputable def L_equiv : H.X1 ≃L[ℝ] H.Y1 :=
  ContinuousLinearEquiv.equivOfInverse H.L_on_X1 H.solveL
    (fun w => by
      apply Subtype.ext
      have hLw : H.L (H.solveLFun (H.L_on_X1 w) - w.1) = 0 := by
        rw [map_sub, H.L_solveLFun]
        exact sub_self _
      have hmem : H.solveLFun (H.L_on_X1 w) - w.1 ∈ H.X1Submodule :=
        H.X1Submodule.sub_mem (H.solveLFun_mem_X1 _) w.2
      exact sub_eq_zero.mp (H.eq_zero_of_L_eq_zero_of_mem_X1 hmem hLw))
    (fun g => Subtype.ext (H.L_solveLFun g))

/-! ## 6. Crandall–Rabinowitz linearized equivalence under Hopf transversality -/

/-- Exact trigonometric average identities on `[0, 2π]`. -/
theorem avg_cos_sq : twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2 = 1 / 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) twoPi,
      HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos s) ^ 2) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4)
        (Real.cos (2 * s) * 2 / 4) s := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
      exact ((Real.hasDerivAt_sin (2 * s)).comp s ha).div_const 4
    have hsum := h1.add h2
    convert hsum using 1
    rw [Real.cos_two_mul]
    ring
  have hint : IntervalIntegrable (fun s => (Real.cos s) ^ 2) volume 0 twoPi :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 twoPi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin (2 * twoPi) = 0 := by
    unfold twoPi
    have : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hsin, mul_zero, Real.sin_zero]
  have h2pi : twoPi ≠ 0 := ne_of_gt twoPi_pos
  field_simp [h2pi]
  ring

theorem avg_sin_sq : twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2 = 1 / 2 := by
  have hsum : ∫ s in (0 : ℝ)..twoPi, ((Real.sin s) ^ 2 + (Real.cos s) ^ 2) = twoPi := by
    simp_rw [Real.sin_sq_add_cos_sq]
    simp
  have hadd : ∫ s in (0 : ℝ)..twoPi, ((Real.sin s) ^ 2 + (Real.cos s) ^ 2) =
      (∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) + ∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2 :=
    intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := twoPi)
      ((show Continuous (fun s => (Real.sin s) ^ 2) from Real.continuous_sin.pow 2).intervalIntegrable 0 twoPi)
      ((show Continuous (fun s => (Real.cos s) ^ 2) from Real.continuous_cos.pow 2).intervalIntegrable 0 twoPi)
  rw [hadd] at hsum
  have hcos := avg_cos_sq
  have h2pi : twoPi ≠ 0 := ne_of_gt twoPi_pos
  have h1 : twoPi⁻¹ * (∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) +
      twoPi⁻¹ * (∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2) = 1 := by
    rw [← mul_add, hsum, inv_mul_cancel₀ h2pi]
  linarith

theorem avg_sin_mul_cos : twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, Real.sin s * Real.cos s = 0 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) twoPi,
      HasDerivAt (fun t => (Real.sin t) ^ 2 / 2) (Real.sin s * Real.cos s) s := fun s _ => by
    have h := ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_sin s)).div_const 2
    convert h using 1
    · funext t; change (Real.sin t) ^ 2 / 2 = (Real.sin t * Real.sin t) / 2; ring
    · ring
  have hint : IntervalIntegrable (fun s => Real.sin s * Real.cos s) volume 0 twoPi :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 twoPi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin twoPi = 0 := Real.sin_two_pi
  rw [hsin, Real.sin_zero]
  ring

/-- The eigenvalue crossing speed (real part of `λ'(μ₀)`) computed from `A₁ = D_μ A(μ₀, 0)`:
`α₁ = (1/2) (⟨p, A₁ a⟩ + ⟨q, A₁ b⟩)`. -/
noncomputable def crossingSpeed (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (PeriodicC0.dot H.p (A₁ H.a) + PeriodicC0.dot H.q (A₁ H.b))

/-- The frequency drift coefficient `β₁ = (1/2) (⟨q, A₁ a⟩ - ⟨p, A₁ b⟩) = -ω'(μ₀)`. -/
noncomputable def freqDrift (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (PeriodicC0.dot H.q (A₁ H.a) - PeriodicC0.dot H.p (A₁ H.b))

theorem ell1_postcomp_phi1 (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    H.ell1 (PeriodicC0.postcompCLM A₁ H.phi1C0) = H.crossingSpeed A₁ := by
  simp only [ell1, PeriodicC0.pairingCLM_apply]
  have hdot : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s)
      (PeriodicC0.eval (PeriodicC0.postcompCLM A₁ H.phi1C0) s) =
      PeriodicC0.dot H.p (A₁ H.a) * (Real.cos s) ^ 2 +
      PeriodicC0.dot H.q (A₁ H.b) * (Real.sin s) ^ 2 +
      (-(PeriodicC0.dot H.p (A₁ H.b) + PeriodicC0.dot H.q (A₁ H.a))) *
        (Real.sin s * Real.cos s) := fun s => by
    change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q)
      (A₁ (Real.cos s • H.a - Real.sin s • H.b)) = _
    rw [map_sub, map_smul, map_smul, dot_sub_left, dot_smul_left, dot_smul_left,
      dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right]
    ring
  simp_rw [hdot]
  have h1 : IntervalIntegrable (fun s => PeriodicC0.dot H.p (A₁ H.a) * (Real.cos s) ^ 2)
      volume 0 twoPi := (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s => PeriodicC0.dot H.q (A₁ H.b) * (Real.sin s) ^ 2)
      volume 0 twoPi := (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun s =>
      (-(PeriodicC0.dot H.p (A₁ H.b) + PeriodicC0.dot H.q (A₁ H.a))) * (Real.sin s * Real.cos s))
      volume 0 twoPi :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hc := avg_cos_sq
  have hs := avg_sin_sq
  have hsc := avg_sin_mul_cos
  dsimp only [crossingSpeed]
  calc twoPi⁻¹ * (PeriodicC0.dot H.p (A₁ H.a) * (∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2) +
        PeriodicC0.dot H.q (A₁ H.b) * (∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) +
        -(PeriodicC0.dot H.p (A₁ H.b) + PeriodicC0.dot H.q (A₁ H.a)) *
          (∫ s in (0 : ℝ)..twoPi, Real.sin s * Real.cos s))
      = PeriodicC0.dot H.p (A₁ H.a) * (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2) +
        PeriodicC0.dot H.q (A₁ H.b) * (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) +
        -(PeriodicC0.dot H.p (A₁ H.b) + PeriodicC0.dot H.q (A₁ H.a)) *
          (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, Real.sin s * Real.cos s) := by ring
    _ = (1 / 2) * (PeriodicC0.dot H.p (A₁ H.a) + PeriodicC0.dot H.q (A₁ H.b)) := by
        rw [hc, hs, hsc]; ring

theorem ell2_postcomp_phi1 (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    H.ell2 (PeriodicC0.postcompCLM A₁ H.phi1C0) = H.freqDrift A₁ := by
  simp only [ell2, PeriodicC0.pairingCLM_apply]
  have hdot : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi2 s)
      (PeriodicC0.eval (PeriodicC0.postcompCLM A₁ H.phi1C0) s) =
      PeriodicC0.dot H.q (A₁ H.a) * (Real.cos s) ^ 2 +
      (-PeriodicC0.dot H.p (A₁ H.b)) * (Real.sin s) ^ 2 +
      (PeriodicC0.dot H.p (A₁ H.a) - PeriodicC0.dot H.q (A₁ H.b)) *
        (Real.sin s * Real.cos s) := fun s => by
    change PeriodicC0.dot (Real.sin s • H.p + Real.cos s • H.q)
      (A₁ (Real.cos s • H.a - Real.sin s • H.b)) = _
    rw [map_sub, map_smul, map_smul, dot_add_left, dot_smul_left, dot_smul_left,
      dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right]
    ring
  simp_rw [hdot]
  have h1 : IntervalIntegrable (fun s => PeriodicC0.dot H.q (A₁ H.a) * (Real.cos s) ^ 2)
      volume 0 twoPi := (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s => (-PeriodicC0.dot H.p (A₁ H.b)) * (Real.sin s) ^ 2)
      volume 0 twoPi := (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun s =>
      (PeriodicC0.dot H.p (A₁ H.a) - PeriodicC0.dot H.q (A₁ H.b)) * (Real.sin s * Real.cos s))
      volume 0 twoPi :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hc := avg_cos_sq
  have hs := avg_sin_sq
  have hsc := avg_sin_mul_cos
  dsimp only [freqDrift]
  calc twoPi⁻¹ * (PeriodicC0.dot H.q (A₁ H.a) * (∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2) +
        -PeriodicC0.dot H.p (A₁ H.b) * (∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) +
        (PeriodicC0.dot H.p (A₁ H.a) - PeriodicC0.dot H.q (A₁ H.b)) *
          (∫ s in (0 : ℝ)..twoPi, Real.sin s * Real.cos s))
      = PeriodicC0.dot H.q (A₁ H.a) * (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.cos s) ^ 2) +
        -PeriodicC0.dot H.p (A₁ H.b) * (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, (Real.sin s) ^ 2) +
        (PeriodicC0.dot H.p (A₁ H.a) - PeriodicC0.dot H.q (A₁ H.b)) *
          (twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, Real.sin s * Real.cos s) := by ring
    _ = (1 / 2) * (PeriodicC0.dot H.q (A₁ H.a) - PeriodicC0.dot H.p (A₁ H.b)) := by
        rw [hc, hs, hsc]; ring

/-- The Crandall–Rabinowitz linearized map
`T(δω, δμ, δw) = δω • φ₁' - δμ • A₁ φ₁ + L δw`. -/
noncomputable def crLinearOp (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (ℝ × ℝ × H.X1) →L[ℝ] PeriodicC0 n :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × H.X1))
    (PeriodicC1.derivCLM H.phi1)) -
  (ContinuousLinearMap.smulRight
    ((ContinuousLinearMap.fst ℝ ℝ H.X1).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × H.X1)))
    (PeriodicC0.postcompCLM A₁ H.phi1C0)) +
  (H.L.comp (H.X1Submodule.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ ℝ H.X1).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × H.X1)))))

/-- **Main Linear Equivalence Theorem (Crandall–Rabinowitz Fredholm invertibility):**
under the Hopf transversality condition `H.crossingSpeed A₁ ≠ 0`, `crLinearOp A₁` is an
explicit continuous linear equivalence `(ℝ × ℝ × H.X1) ≃L[ℝ] PeriodicC0 n`. -/
noncomputable def crandallRabinowitzEquiv (A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (htrans : H.crossingSpeed A₁ ≠ 0) :
    (ℝ × ℝ × H.X1) ≃L[ℝ] PeriodicC0 n := by
  let α₁ : ℝ := H.crossingSpeed A₁
  have hα₁ : α₁ ≠ 0 := htrans
  let β₁ : ℝ := H.freqDrift A₁
  let dmuCLM : PeriodicC0 n →L[ℝ] ℝ := (-(α₁⁻¹)) • H.ell1
  let dwCLM : PeriodicC0 n →L[ℝ] ℝ := (-H.ell2) + (β₁ * α₁⁻¹) • H.ell1
  let remCLM : PeriodicC0 n →L[ℝ] PeriodicC0 n :=
    ContinuousLinearMap.id ℝ (PeriodicC0 n) -
      ContinuousLinearMap.smulRight dwCLM (PeriodicC1.derivCLM H.phi1) +
      ContinuousLinearMap.smulRight dmuCLM (PeriodicC0.postcompCLM A₁ H.phi1C0)
  have hrem_mem : ∀ y : PeriodicC0 n, remCLM y ∈ H.Y1Submodule := fun y => by
    have hphi1'_1 : H.ell1 (PeriodicC1.derivCLM H.phi1) = 0 := by
      change H.ell1 (-H.phi2C0) = 0
      rw [map_neg, H.ell1_phi2C0, neg_zero]
    have hphi1'_2 : H.ell2 (PeriodicC1.derivCLM H.phi1) = -1 := by
      change H.ell2 (-H.phi2C0) = -1
      rw [map_neg, H.ell2_phi2C0]
    refine ⟨?_, ?_⟩
    · change H.ell1 (remCLM y) = 0
      dsimp only [remCLM, dmuCLM, dwCLM]
      simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
        map_add, map_sub, map_smul, smul_eq_mul, hphi1'_1, H.ell1_postcomp_phi1]
      change H.ell1 y - _ * 0 + (-(α₁⁻¹) * H.ell1 y) * α₁ = 0
      field_simp [hα₁]
      ring
    · change H.ell2 (remCLM y) = 0
      dsimp only [remCLM, dmuCLM, dwCLM]
      simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
        map_add, map_sub, map_smul, smul_eq_mul, hphi1'_2, H.ell2_postcomp_phi1]
      change H.ell2 y - (-H.ell2 y + β₁ * α₁⁻¹ * H.ell1 y) * (-1) +
        (-(α₁⁻¹) * H.ell1 y) * β₁ = 0
      field_simp [hα₁]
      ring
  let dX1CLM : PeriodicC0 n →L[ℝ] H.X1 :=
    H.solveL.comp (remCLM.codRestrict H.Y1Submodule hrem_mem)
  let invCLM : PeriodicC0 n →L[ℝ] (ℝ × ℝ × H.X1) :=
    dwCLM.prod (dmuCLM.prod dX1CLM)
  refine ContinuousLinearEquiv.equivOfInverse (H.crLinearOp A₁) invCLM ?_ ?_
  · rintro ⟨δω, δμ, δw⟩
    have hphi1'_1 : H.ell1 (PeriodicC1.derivCLM H.phi1) = 0 := by
      change H.ell1 (-H.phi2C0) = 0; rw [map_neg, H.ell1_phi2C0, neg_zero]
    have hphi1'_2 : H.ell2 (PeriodicC1.derivCLM H.phi1) = -1 := by
      change H.ell2 (-H.phi2C0) = -1; rw [map_neg, H.ell2_phi2C0]
    have hy1 : H.ell1 (H.crLinearOp A₁ (δω, δμ, δw)) = -δμ * α₁ := by
      dsimp only [crLinearOp]
      simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, smul_eq_mul,
        hphi1'_1, H.ell1_postcomp_phi1, H.ell1_L]
      change δω * 0 - δμ * α₁ + 0 = -δμ * α₁
      ring
    have hy2 : H.ell2 (H.crLinearOp A₁ (δω, δμ, δw)) = -δω - δμ * β₁ := by
      dsimp only [crLinearOp]
      simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, smul_eq_mul,
        hphi1'_2, H.ell2_postcomp_phi1, H.ell2_L]
      change δω * (-1) - δμ * β₁ + 0 = -δω - δμ * β₁
      ring
    have hdmu : dmuCLM (H.crLinearOp A₁ (δω, δμ, δw)) = δμ := by
      change -(α₁⁻¹) * H.ell1 (H.crLinearOp A₁ (δω, δμ, δw)) = δμ
      rw [hy1]; field_simp [hα₁]
    have hdw : dwCLM (H.crLinearOp A₁ (δω, δμ, δw)) = δω := by
      change -H.ell2 (H.crLinearOp A₁ (δω, δμ, δw)) +
        β₁ * α₁⁻¹ * H.ell1 (H.crLinearOp A₁ (δω, δμ, δw)) = δω
      rw [hy1, hy2]; field_simp [hα₁]; ring
    have hrem : remCLM (H.crLinearOp A₁ (δω, δμ, δw)) = H.L δw.1 := by
      change H.crLinearOp A₁ (δω, δμ, δw) -
        dwCLM (H.crLinearOp A₁ (δω, δμ, δw)) • PeriodicC1.derivCLM H.phi1 +
        dmuCLM (H.crLinearOp A₁ (δω, δμ, δw)) • PeriodicC0.postcompCLM A₁ H.phi1C0 = H.L δw.1
      rw [hdw, hdmu]
      change (δω • PeriodicC1.derivCLM H.phi1 - δμ • PeriodicC0.postcompCLM A₁ H.phi1C0 +
        H.L δw.1) - δω • PeriodicC1.derivCLM H.phi1 +
        δμ • PeriodicC0.postcompCLM A₁ H.phi1C0 = H.L δw.1
      abel
    have hdX1 : dX1CLM (H.crLinearOp A₁ (δω, δμ, δw)) = δw := by
      have harg : (remCLM.codRestrict H.Y1Submodule hrem_mem) (H.crLinearOp A₁ (δω, δμ, δw)) =
          H.L_on_X1 δw := Subtype.ext hrem
      change H.solveL ((remCLM.codRestrict H.Y1Submodule hrem_mem) (H.crLinearOp A₁ (δω, δμ, δw))) =
        δw
      rw [harg]
      exact H.L_equiv.left_inv δw
    exact Prod.ext hdw (Prod.ext hdmu hdX1)
  · intro y
    change dwCLM y • PeriodicC1.derivCLM H.phi1 -
      dmuCLM y • PeriodicC0.postcompCLM A₁ H.phi1C0 +
      H.L (dX1CLM y).1 = y
    have hL : H.L (dX1CLM y).1 = remCLM y := H.L_solveLFun _
    rw [hL]
    change dwCLM y • PeriodicC1.derivCLM H.phi1 -
      dmuCLM y • PeriodicC0.postcompCLM A₁ H.phi1C0 +
      (y - dwCLM y • PeriodicC1.derivCLM H.phi1 +
        dmuCLM y • PeriodicC0.postcompCLM A₁ H.phi1C0) = y
    abel

end HopfSpectralData

end CRNT.HopfBanach
