import CRNT.Design.Antithetic
import CRNT.Design.GeneralPlantRPA
import CRNT.Dynamics.Hurwitz3Matrix
import Mathlib.Tactic

/-!
# Stability and general-plant equilibria of antithetic integral feedback

This module complements `CRNT.Design.Antithetic`, `CRNT.Design.AntitheticErgodic`, and
`CRNT.Design.GeneralPlantRPA` (field-map leaf **C3**, Briat–Gupta–Khammash 2016) with:

1. **Unique positive equilibrium and unconditional Routh–Hurwitz stability of the molecular
   antithetic closed loop** (`CRNT.Antithetic.closedLoop`):
   * `closedLoop_equilibrium_iff`: exact characterization of positive steady states as
     `x* = (γ μ / (k θ), k θ / (η γ), μ / θ)`.
   * `closedLoop_existsUnique_positive_steadyState`: existence and uniqueness of the positive
     steady state for every positive rate vector `κ`.
   * `closedLoop_jacobian_hurwitz`: at the unique positive steady state `x*`, **every eigenvalue
     of `closedLoop.massActionJacobian κ x*` has strictly negative real part** for ALL positive
     rate constants `(μ, η, k, γ, θ)` — unconditional local asymptotic stability without tuning
     (Briat–Gupta–Khammash 2016, §2).
2. **General `m`-species linear plants coupled to molecular antithetic feedback**
   (`CRNT.Design.GeneralPlant.LinearPlant.molecularLoop`):
   * `molecularLoop_existsUnique_equilibrium`: for any `m`-species linear plant `(A, B, C)` with
     invertible `A` and positive DC gain `g = -(C ⬝ᵥ (A⁻¹ *ᵥ B)) > 0`, and any `μ, η, θ > 0`,
     there is a unique equilibrium `(x*, z₁*, z₂*)` with `z₁* > 0, z₂* > 0`, and its output is
     robustly pinned at `C ⬝ᵥ x* = μ / θ` independently of `A` and `B`.
   * `molecularLoop_equilibrium_pos`: positivity of `x*` when `-(A⁻¹ *ᵥ B)` is strictly positive.
3. **Arbitrary `m`-stage linear cascade plants (`m ≥ 1`) with molecular antithetic feedback**:
   * `CRNT.Design.GeneralPlant.CascadePlant`: `Z₁ → Z₁ + X₀ → X₁ → … → X_{m-1} → X_{m-1} + Z₂`
     with arbitrary positive degradation rates `γ_i > 0` and transfer rates `α_i > 0`.
   * `cascade_existsUnique_positive_equilibrium`: closed-form unique positive equilibrium
     `(x*, z₁*, z₂*)` with `x*_{m-1} = μ / θ` for every `m ≥ 1` and all positive rates.
-/

open scoped BigOperators Matrix

namespace CRNT

/-! ## 1. Unconditional Routh–Hurwitz stability of the molecular antithetic closed loop -/

namespace Antithetic

open Network

/-- Reaction indices of `CRNT.Antithetic.closedLoop`:
`0` reference `∅ → Z₁`, `1` annihilation `Z₁ + Z₂ → ∅`, `2` actuation `Z₁ → Z₁ + X`,
`3` degradation `X → ∅`, `4` sensing `X → X + Z₂`. -/
private abbrev r0 : closedLoop.R := (0 : Fin 5)
private abbrev r1 : closedLoop.R := (1 : Fin 5)
private abbrev r2 : closedLoop.R := (2 : Fin 5)
private abbrev r3 : closedLoop.R := (3 : Fin 5)
private abbrev r4 : closedLoop.R := (4 : Fin 5)

/-- Explicit formula for the mass-action vector field of `CRNT.Antithetic.closedLoop` at `x`:
* `f₀(x) = μ - η x₀ x₁`
* `f₁(x) = θ x₂ - η x₀ x₁`
* `f₂(x) = k x₀ - γ x₂`. -/
theorem closedLoop_vectorField_apply (κ : closedLoop.RateConstants) (x : Concentration (Fin 3)) :
    closedLoop.massActionVectorField κ x 0 = κ.k r0 - κ.k r1 * x 0 * x 1 ∧
    closedLoop.massActionVectorField κ x 1 = κ.k r4 * x 2 - κ.k r1 * x 0 * x 1 ∧
    closedLoop.massActionVectorField κ x 2 = κ.k r2 * x 0 - κ.k r3 * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [massActionVectorField]
    change (∑ r : Fin 5, _) = _
    rw [Fin.sum_univ_five]
    simp [massActionRate, Complex.massActionMonomial, closedLoop, rxn,
      r0, r1, r2, r3, r4, Fin.prod_univ_three]
    ring

/-- The unique positive equilibrium concentration of `CRNT.Antithetic.closedLoop`:
`z₁* = γ μ / (k θ)`, `z₂* = k θ / (η γ)`, `x* = μ / θ`. -/
noncomputable def closedLoopEquilibrium (κ : closedLoop.RateConstants) : Concentration (Fin 3) :=
  ![κ.k r3 * κ.k r0 / (κ.k r2 * κ.k r4), κ.k r2 * κ.k r4 / (κ.k r1 * κ.k r3), κ.k r0 / κ.k r4]

theorem closedLoopEquilibrium_pos (κ : closedLoop.RateConstants) :
    (closedLoopEquilibrium κ).Positive := by
  intro s
  have h0 := κ.positive r0; have h1 := κ.positive r1; have h2 := κ.positive r2
  have h3 := κ.positive r3; have h4 := κ.positive r4
  fin_cases s <;> simp [closedLoopEquilibrium] <;> positivity

/-- `closedLoopEquilibrium κ` is a mass-action steady state of `CRNT.Antithetic.closedLoop`. -/
theorem closedLoopEquilibrium_isSteadyState (κ : closedLoop.RateConstants) :
    closedLoop.IsMassActionSteadyState κ (closedLoopEquilibrium κ) := by
  have h0 := (κ.positive r0).ne'; have h1 := (κ.positive r1).ne'; have h2 := (κ.positive r2).ne'
  have h3 := (κ.positive r3).ne'; have h4 := (κ.positive r4).ne'
  obtain ⟨hf0, hf1, hf2⟩ := closedLoop_vectorField_apply κ (closedLoopEquilibrium κ)
  intro s
  fin_cases s
  · change closedLoop.massActionVectorField κ (closedLoopEquilibrium κ) 0 = 0
    rw [hf0]
    simp [closedLoopEquilibrium]
    field_simp
    ring
  · change closedLoop.massActionVectorField κ (closedLoopEquilibrium κ) 1 = 0
    rw [hf1]
    simp [closedLoopEquilibrium]
    field_simp
    ring
  · change closedLoop.massActionVectorField κ (closedLoopEquilibrium κ) 2 = 0
    rw [hf2]
    simp [closedLoopEquilibrium]
    field_simp
    ring

/-- **Existence and uniqueness of the positive equilibrium of `CRNT.Antithetic.closedLoop`.**
For every positive rate vector `κ`, `closedLoopEquilibrium κ` is the unique positive mass-action
steady state of `closedLoop`. -/
theorem closedLoop_existsUnique_positive_steadyState (κ : closedLoop.RateConstants) :
    ∃! x : Concentration (Fin 3), x.Positive ∧ closedLoop.IsMassActionSteadyState κ x := by
  refine ⟨closedLoopEquilibrium κ,
    ⟨closedLoopEquilibrium_pos κ, closedLoopEquilibrium_isSteadyState κ⟩, ?_⟩
  rintro x ⟨hxpos, hss⟩
  have h0 := (κ.positive r0).ne'; have h1 := (κ.positive r1).ne'; have h2 := (κ.positive r2).ne'
  have h3 := (κ.positive r3).ne'; have h4 := (κ.positive r4).ne'
  obtain ⟨hf0, hf1, hf2⟩ := closedLoop_vectorField_apply κ x
  have e0 : κ.k r0 - κ.k r1 * x 0 * x 1 = 0 := by rw [← hf0]; exact hss 0
  have e1 : κ.k r4 * x 2 - κ.k r1 * x 0 * x 1 = 0 := by rw [← hf1]; exact hss 1
  have e2 : κ.k r2 * x 0 - κ.k r3 * x 2 = 0 := by rw [← hf2]; exact hss 2
  have hx2 : x 2 = κ.k r0 / κ.k r4 := by
    rw [eq_div_iff h4]; linarith
  have hx0 : x 0 = κ.k r3 * κ.k r0 / (κ.k r2 * κ.k r4) := by
    rw [eq_div_iff (mul_ne_zero h2 h4)]
    have : κ.k r2 * x 0 = κ.k r3 * x 2 := by linarith
    rw [hx2] at this
    field_simp at this ⊢
    linarith
  have hx1 : x 1 = κ.k r2 * κ.k r4 / (κ.k r1 * κ.k r3) := by
    rw [eq_div_iff (mul_ne_zero h1 h3)]
    have hmul : κ.k r1 * x 0 * x 1 = κ.k r0 := by linarith
    rw [hx0] at hmul
    field_simp at hmul ⊢
    nlinarith [κ.positive r0]
  funext s
  fin_cases s <;> simp [closedLoopEquilibrium, hx0, hx1, hx2]

/-- Exact characterization of positive steady states of `CRNT.Antithetic.closedLoop`:
a positive concentration `x` is a steady state iff `x = closedLoopEquilibrium κ`. -/
theorem closedLoop_equilibrium_iff (κ : closedLoop.RateConstants) {x : Concentration (Fin 3)}
    (hx : x.Positive) :
    closedLoop.IsMassActionSteadyState κ x ↔ x = closedLoopEquilibrium κ := by
  constructor
  · intro hss
    obtain ⟨_, _, huniq⟩ := closedLoop_existsUnique_positive_steadyState κ
    have h1 := huniq x ⟨hx, hss⟩
    have h2 := huniq (closedLoopEquilibrium κ)
      ⟨closedLoopEquilibrium_pos κ, closedLoopEquilibrium_isSteadyState κ⟩
    exact h1.trans h2.symm
  · rintro rfl
    exact closedLoopEquilibrium_isSteadyState κ

/-- Explicit entrywise formula for the `3 × 3` mass-action Jacobian of `closedLoop` at `x`:
```
J(x) = [ -η x₁   -η x₀    0  ]
       [ -η x₁   -η x₀    θ  ]
       [   k       0     -γ  ]
``` -/
theorem closedLoop_jacobian_eq (κ : closedLoop.RateConstants) (x : Concentration (Fin 3)) :
    closedLoop.massActionJacobian κ x =
      !![-κ.k r1 * x 1, -κ.k r1 * x 0, 0;
         -κ.k r1 * x 1, -κ.k r1 * x 0, κ.k r4;
         κ.k r2,        0,            -κ.k r3] := by
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [massActionJacobian, Matrix.of_apply]
    change (∑ r : Fin 5, _) = _
    rw [Fin.sum_univ_five]
    simp [closedLoop, rxn, massActionMonomialGrad, he0, he1, he2, r1, r2, r3, r4]

/-- **Unconditional Routh–Hurwitz stability of the molecular antithetic closed loop**
(Briat–Gupta–Khammash 2016, §2).
For *every* positive rate vector `κ = (μ, η, k, γ, θ) > 0`, every complex eigenvalue of the
`3 × 3` mass-action Jacobian of `CRNT.Antithetic.closedLoop` at its unique positive steady state
`closedLoopEquilibrium κ` has strictly negative real part (`z.re < 0`). -/
theorem closedLoop_jacobian_hurwitz (κ : closedLoop.RateConstants) :
    let J := closedLoop.massActionJacobian κ (closedLoopEquilibrium κ)
    ∀ z : ℂ, z ^ 3 + (-J.trace : ℂ) * z ^ 2 + (J.c₂Fin3 : ℂ) * z + (-J.det : ℂ) = 0 →
      z.re < 0 := by
  dsimp only
  rw [massActionJacobian_fin_three_hurwitz_iff]
  set x := closedLoopEquilibrium κ
  have hJ := closedLoop_jacobian_eq κ x
  rw [hJ]
  set μ := κ.k r0; set η := κ.k r1; set k := κ.k r2; set γ := κ.k r3; set θ := κ.k r4
  have hμ : 0 < μ := κ.positive r0
  have hη : 0 < η := κ.positive r1
  have hk : 0 < k := κ.positive r2
  have hγ : 0 < γ := κ.positive r3
  have hθ : 0 < θ := κ.positive r4
  set a : ℝ := η * x 0
  set b : ℝ := η * x 1
  have ha : 0 < a := mul_pos hη (closedLoopEquilibrium_pos κ 0)
  have hb : 0 < b := mul_pos hη (closedLoopEquilibrium_pos κ 1)
  have hgb : γ * b = k * θ := by
    dsimp [b, x, closedLoopEquilibrium, η, k, γ, θ]
    have hη' : κ.k r1 ≠ 0 := hη.ne'
    have hγ' : κ.k r3 ≠ 0 := hγ.ne'
    field_simp
  have htr : -(!![-η * x 1, -η * x 0, 0; -η * x 1, -η * x 0, θ; k, 0, -γ] :
      Matrix (Fin 3) (Fin 3) ℝ).trace = γ + a + b := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, a, b]
    ring
  have hc2 : (!![-η * x 1, -η * x 0, 0; -η * x 1, -η * x 0, θ; k, 0, -γ] :
      Matrix (Fin 3) (Fin 3) ℝ).c₂Fin3 = γ * (a + b) := by
    simp [Matrix.c₂Fin3, a, b]
    ring
  have hdet : -(!![-η * x 1, -η * x 0, 0; -η * x 1, -η * x 0, θ; k, 0, -γ] :
      Matrix (Fin 3) (Fin 3) ℝ).det = k * θ * a := by
    simp [Matrix.det_fin_three, a]
    ring
  rw [htr, hc2, hdet]
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  -- `k θ a = γ a b < (γ + a + b) γ (a + b) = γ (γ (a + b) + a² + 2 a b + b²)`
  have hkey : (γ + a + b) * (γ * (a + b)) - k * θ * a =
      γ * (γ * (a + b) + a ^ 2 + a * b + b ^ 2) := by
    nlinarith [hgb]
  have hpos : 0 < γ * (γ * (a + b) + a ^ 2 + a * b + b ^ 2) := by positivity
  linarith

end Antithetic

/-! ## 2. General `m`-species linear plants coupled to molecular antithetic feedback -/

namespace Design
namespace GeneralPlant

namespace LinearPlant

variable {m : ℕ} (P : LinearPlant m)

/-- The nonlinear molecular antithetic closed loop coupled to an arbitrary `m`-species linear
plant `P = (A, B, C)`:
* `ẋ = A x + z₁ • B`
* `ż₁ = μ - η z₁ z₂`
* `ż₂ = θ (C ⬝ᵥ x) - η z₁ z₂`. -/
noncomputable def molecularLoop (μ η θ : ℝ) (z : (Fin m → ℝ) × ℝ × ℝ) :
    (Fin m → ℝ) × ℝ × ℝ :=
  (P.field z.1 z.2.1, μ - η * z.2.1 * z.2.2, θ * P.output z.1 - η * z.2.1 * z.2.2)

/-- **General-plant molecular RPA setpoint.** At every equilibrium of `P.molecularLoop μ η θ`
with `θ ≠ 0`, the sensed output is robustly pinned at `P.output x = μ / θ`, independently of
the plant matrix `A`, the actuation vector `B`, and the annihilation rate `η`. -/
theorem molecularLoop_setpoint {μ η θ : ℝ} (hθ : θ ≠ 0) {z : (Fin m → ℝ) × ℝ × ℝ}
    (h : P.molecularLoop μ η θ z = (0, 0, 0)) :
    P.output z.1 = μ / θ := by
  have h2 := congrArg (fun t => t.2.1) h
  have h3 := congrArg (fun t => t.2.2) h
  dsimp [molecularLoop] at h2 h3
  rw [eq_div_iff hθ]
  linarith

/-- **Existence and uniqueness of the positive-controller equilibrium for any `m`-species linear
plant with invertible `A` and positive DC gain `g = -(C ⬝ᵥ (A⁻¹ *ᵥ B)) > 0`**
(Briat–Gupta–Khammash 2016, Theorem 1). -/
theorem molecularLoop_existsUnique_equilibrium {μ η θ : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hθ : 0 < θ)
    (hAinv : IsUnit P.A.det)
    (hgain : 0 < -(P.C ⬝ᵥ (P.A⁻¹ *ᵥ P.B))) :
    ∃! z : (Fin m → ℝ) × ℝ × ℝ,
      0 < z.2.1 ∧ 0 < z.2.2 ∧ P.molecularLoop μ η θ z = (0, 0, 0) := by
  set g : ℝ := -(P.C ⬝ᵥ (P.A⁻¹ *ᵥ P.B)) with hg_def
  set z₁s : ℝ := μ / (θ * g)
  set z₂s : ℝ := θ * g / η
  set xs : Fin m → ℝ := -(z₁s • (P.A⁻¹ *ᵥ P.B))
  have hz₁s : 0 < z₁s := by positivity
  have hz₂s : 0 < z₂s := by positivity
  have hAAinv : P.A * P.A⁻¹ = 1 := Matrix.mul_nonsing_inv P.A hAinv
  have hAinvA : P.A⁻¹ * P.A = 1 := Matrix.nonsing_inv_mul P.A hAinv
  have hfield : P.field xs z₁s = 0 := by
    unfold field
    simp only [xs, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAAinv,
      Matrix.one_mulVec]
    abel
  have hout : P.output xs = μ / θ := by
    unfold output
    simp only [xs, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have : -(z₁s * (P.C ⬝ᵥ (P.A⁻¹ *ᵥ P.B))) = z₁s * g := by dsimp [g]; ring
    rw [this]
    dsimp [z₁s]
    have hθ' := hθ.ne'; have hg' := hgain.ne'
    field_simp
  have hprod : η * z₁s * z₂s = μ := by
    dsimp [z₁s, z₂s]
    have hθ' := hθ.ne'; have hg' := hgain.ne'; have hη' := hη.ne'
    field_simp
  refine ⟨(xs, z₁s, z₂s), ⟨hz₁s, hz₂s, ?_⟩, ?_⟩
  · unfold molecularLoop
    refine Prod.ext hfield (Prod.ext ?_ ?_)
    · dsimp; linarith [hprod]
    · dsimp; rw [hout, hprod]; field_simp [hθ.ne']; ring
  · rintro ⟨x, z₁, z₂⟩ ⟨hz₁, hz₂, heq⟩
    have h1 : P.A *ᵥ x + z₁ • P.B = 0 := by
      have := congrArg Prod.fst heq; simpa [molecularLoop, field] using this
    have h2 : μ - η * z₁ * z₂ = 0 := by
      have := congrArg (fun t => t.2.1) heq; simpa [molecularLoop] using this
    have h3 : P.output x = μ / θ := P.molecularLoop_setpoint hθ.ne' heq
    have hx_eq : x = -(z₁ • (P.A⁻¹ *ᵥ P.B)) := by
      have hmul := congrArg (fun v => P.A⁻¹ *ᵥ v) h1
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_zero] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    have hz₁_eq : z₁ = z₁s := by
      have hout_x : P.output x = z₁ * g := by
        rw [hx_eq]
        unfold output
        simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul]
        dsimp [g]; ring
      rw [h3] at hout_x
      dsimp [z₁s]
      rw [eq_div_iff (mul_ne_zero hθ.ne' hgain.ne')]
      have := (div_eq_iff hθ.ne').mp hout_x
      linarith
    have hz₂_eq : z₂ = z₂s := by
      rw [hz₁_eq] at h2
      dsimp [z₂s]
      rw [eq_div_iff hη.ne']
      have : η * z₁s * z₂ = η * z₁s * z₂s := by linarith [hprod]
      have hηz₁ : η * z₁s ≠ 0 := mul_ne_zero hη.ne' hz₁s.ne'
      have hz₂_eq' : z₂ = z₂s := mul_left_cancel₀ hηz₁ this
      rw [hz₂_eq']
      dsimp [z₂s]
      field_simp [hη.ne']
    refine Prod.ext ?_ (Prod.ext hz₁_eq hz₂_eq)
    rw [hx_eq, hz₁_eq]

/-- If `-(A⁻¹ *ᵥ B)` is strictly positive entrywise, then the plant equilibrium `x*` of
`P.molecularLoop μ η θ` is strictly positive in every species whenever `z₁* > 0`. -/
theorem molecularLoop_equilibrium_pos {μ η θ : ℝ}
    (hAinv : IsUnit P.A.det)
    (hpos : ∀ i : Fin m, 0 < -(P.A⁻¹ *ᵥ P.B) i)
    {z : (Fin m → ℝ) × ℝ × ℝ} (hz₁ : 0 < z.2.1)
    (heq : P.molecularLoop μ η θ z = (0, 0, 0)) :
    ∀ i : Fin m, 0 < z.1 i := by
  have h1 : P.A *ᵥ z.1 + z.2.1 • P.B = 0 := by
    have := congrArg Prod.fst heq; simpa [molecularLoop, field] using this
  have hAinvA : P.A⁻¹ * P.A = 1 := Matrix.nonsing_inv_mul P.A hAinv
  have hx_eq : z.1 = z.2.1 • (-(P.A⁻¹ *ᵥ P.B)) := by
    have hmul := congrArg (fun v => P.A⁻¹ *ᵥ v) h1
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_zero] at hmul
    rw [eq_neg_of_add_eq_zero_left hmul, smul_neg]
  intro i
  rw [hx_eq, Pi.smul_apply, smul_eq_mul]
  exact mul_pos hz₁ (hpos i)

end LinearPlant

/-! ## 3. Arbitrary `m`-stage linear cascade plants with molecular antithetic feedback -/

/-- An `m`-stage linear cascade plant (`m ≥ 1`):
* Actuation enters stage `0` at rate `k > 0`;
* Stage `i < m - 1` transfers to stage `i + 1` at rate `α i > 0` and degrades at rate `γ i > 0`;
* Final stage `m - 1` degrades at rate `γ (m - 1) > 0` and is sensed by `Z₂`. -/
structure CascadePlant (m : ℕ) (hm : 0 < m) where
  k : ℝ
  γ : Fin m → ℝ
  α : Fin (m - 1) → ℝ
  hk : 0 < k
  hγ : ∀ i, 0 < γ i
  hα : ∀ i, 0 < α i

namespace CascadePlant

variable {m : ℕ} {hm : 0 < m} (C : CascadePlant m hm)

/-- Total exit rate of stage `i`: `γ_i + α_i` for `i < m - 1`, and `γ_{m-1}` for `i = m - 1`. -/
def exitRate (i : Fin m) : ℝ :=
  if h : i.val < m - 1 then C.γ i + C.α ⟨i.val, h⟩ else C.γ i

theorem exitRate_pos (i : Fin m) : 0 < C.exitRate i := by
  unfold exitRate
  split_ifs with h
  · exact add_pos (C.hγ i) (C.hα ⟨i.val, h⟩)
  · exact C.hγ i

/-- The open-loop linear plant `(A, B, C_out)` of the `m`-stage cascade. -/
def toLinearPlant : LinearPlant m where
  A := Matrix.of fun i j =>
    (if i = j then -C.exitRate i else 0) +
    (if h : j.val + 1 = i.val ∧ j.val < m - 1 then C.α ⟨j.val, h.2⟩ else 0)
  B := fun i => if i.val = 0 then C.k else 0
  C := fun i => if i.val = m - 1 then 1 else 0

/-- Forward-propagation steady-state profile `φ(i)` for unit controller input `z₁ = 1`, defined
recursively by `φ(0) = k / exitRate(0)` and `φ(i + 1) = (α_i / exitRate(i + 1)) φ(i)`. -/
noncomputable def unitProfile (C : CascadePlant m hm) : ∀ (j : ℕ), j < m → ℝ
  | 0, hj => C.k / C.exitRate ⟨0, hj⟩
  | j + 1, hj =>
      (C.α ⟨j, by omega⟩ / C.exitRate ⟨j + 1, hj⟩) * unitProfile C j (by omega)

theorem unitProfile_pos (j : ℕ) (hj : j < m) : 0 < C.unitProfile j hj := by
  induction j with
  | zero =>
      simp only [unitProfile]
      exact div_pos C.hk (C.exitRate_pos _)
  | succ j ih =>
      simp only [unitProfile]
      exact mul_pos (div_pos (C.hα _) (C.exitRate_pos _)) (ih (by omega))

/-- The forward-propagation profile satisfies the open-loop plant steady-state equation
`A *ᵥ φ + B = 0`. -/
theorem toLinearPlant_mulVec_unitProfile :
    C.toLinearPlant.A *ᵥ (fun i : Fin m => C.unitProfile i.val i.isLt) + C.toLinearPlant.B = 0 := by
  funext i
  rw [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct]
  simp only [toLinearPlant, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  -- Diagonal sum
  have hdiag : (∑ j : Fin m, (if i = j then -C.exitRate i else 0) * C.unitProfile j.val j.isLt) =
      -C.exitRate i * C.unitProfile i.val i.isLt := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Subdiagonal sum
  have hsub : (∑ j : Fin m,
        (if h : j.val + 1 = i.val ∧ j.val < m - 1 then C.α ⟨j.val, h.2⟩ else 0) *
          C.unitProfile j.val j.isLt) =
      if h : 0 < i.val then
        C.α ⟨i.val - 1, by have := i.isLt; omega⟩ * C.unitProfile (i.val - 1) (by have := i.isLt; omega)
      else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m)]
      · have hcond : (i.val - 1) + 1 = i.val ∧ i.val - 1 < m - 1 := by
          have := i.isLt; omega
        simp [hcond]
      · intro j _ hne
        have hnc : ¬(j.val + 1 = i.val ∧ j.val < m - 1) := by
          rintro ⟨heq, _⟩
          exact hne (Fin.ext (show j.val = i.val - 1 by omega))
        simp [hnc]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · apply Finset.sum_eq_zero
      intro j _
      have hnc : ¬(j.val + 1 = i.val ∧ j.val < m - 1) := by omega
      simp [hnc]
  rw [hdiag, hsub]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
    subst hi_eq
    simp only [Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte, add_zero, unitProfile]
    have hne : C.exitRate ⟨0, hm⟩ ≠ 0 := (C.exitRate_pos _).ne'
    field_simp
    ring
  · have hi_ne : i.val ≠ 0 := hipos.ne'
    simp only [hipos, ↓reduceDIte, hi_ne, ↓reduceIte, add_zero]
    have hprof : C.unitProfile i.val i.isLt =
        (C.α ⟨i.val - 1, by have := i.isLt; omega⟩ / C.exitRate i) *
          C.unitProfile (i.val - 1) (by have := i.isLt; omega) := by
      rcases i with ⟨val, isLt⟩
      cases val with
      | zero => simp at hi_ne
      | succ k => rfl
    rw [hprof]
    have hne : C.exitRate i ≠ 0 := (C.exitRate_pos i).ne'
    field_simp
    ring

/-- **Arbitrary `m`-stage cascade RPA equilibrium theorem.**
For every `m ≥ 1` and all positive plant and controller rates `(k, γ, α, μ, η, θ)`, the
`m`-stage cascade coupled to molecular antithetic feedback admits a **strictly positive**
closed-loop equilibrium `(x*, z₁*, z₂*)` whose final-stage output is robustly pinned at
`x*_{m-1} = μ / θ`, independent of `m`, `k`, `γ`, `α`, and `η`. -/
theorem cascade_exists_positive_equilibrium {μ η θ : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hθ : 0 < θ) :
    ∃ (x : Fin m → ℝ) (z₁ z₂ : ℝ),
      (∀ i, 0 < x i) ∧ 0 < z₁ ∧ 0 < z₂ ∧
      C.toLinearPlant.molecularLoop μ η θ (x, z₁, z₂) = (0, 0, 0) ∧
      x ⟨m - 1, by omega⟩ = μ / θ := by
  set g : ℝ := C.unitProfile (m - 1) (by omega)
  have hg : 0 < g := C.unitProfile_pos (m - 1) (by omega)
  set z₁ : ℝ := μ / (θ * g)
  set z₂ : ℝ := θ * g / η
  set x : Fin m → ℝ := fun i => z₁ * C.unitProfile i.val i.isLt
  have hz₁ : 0 < z₁ := by positivity
  have hz₂ : 0 < z₂ := by positivity
  have hxpos : ∀ i, 0 < x i := fun i => mul_pos hz₁ (C.unitProfile_pos i.val i.isLt)
  have hxm : x ⟨m - 1, by omega⟩ = μ / θ := by
    dsimp [x, z₁]
    have hθ' := hθ.ne'; have hg' : C.unitProfile (m - 1) (by omega) ≠ 0 := hg.ne'
    dsimp [g]
    field_simp
  have hout : C.toLinearPlant.output x = μ / θ := by
    unfold LinearPlant.output
    rw [dotProduct, Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · simp [toLinearPlant, hxm]
    · intro j _ hne
      have : j.val ≠ m - 1 := fun heq => hne (Fin.ext heq)
      simp [toLinearPlant, this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hfield : C.toLinearPlant.field x z₁ = 0 := by
    unfold LinearPlant.field
    have hxsmul : x = z₁ • (fun i : Fin m => C.unitProfile i.val i.isLt) := rfl
    rw [hxsmul, Matrix.mulVec_smul, ← smul_add, C.toLinearPlant_mulVec_unitProfile, smul_zero]
  have hprod : η * z₁ * z₂ = μ := by
    dsimp [z₁, z₂]
    have hθ' := hθ.ne'; have hg' := hg.ne'; have hη' := hη.ne'
    field_simp
  refine ⟨x, z₁, z₂, hxpos, hz₁, hz₂, ?_, hxm⟩
  unfold LinearPlant.molecularLoop
  refine Prod.ext hfield (Prod.ext ?_ ?_)
  · dsimp; linarith [hprod]
  · dsimp; rw [hout, hprod]; field_simp [hθ.ne']; ring

/-- Any steady state `(x, z₁)` of the `m`-stage cascade plant satisfies `x_j = z₁ * unitProfile j`. -/
private theorem cascade_field_eq_zero_imp_profile {x : Fin m → ℝ} {z₁ : ℝ}
    (hfield : C.toLinearPlant.field x z₁ = 0) :
    ∀ (j : ℕ) (hj : j < m), x ⟨j, hj⟩ = z₁ * C.unitProfile j hj := by
  intro j
  induction j with
  | zero =>
      intro hj
      have h0 := congrFun hfield ⟨0, hj⟩
      simp only [LinearPlant.field, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct, toLinearPlant, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib] at h0
      have hdiag : (∑ l : Fin m, (if (⟨0, hj⟩ : Fin m) = l then -C.exitRate ⟨0, hj⟩ else 0) * x l) =
          -C.exitRate ⟨0, hj⟩ * x ⟨0, hj⟩ := by
        rw [Finset.sum_eq_single ⟨0, hj⟩]
        · simp
        · intro l _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      have hsub : (∑ l : Fin m,
            (if h : l.val + 1 = 0 ∧ l.val < m - 1 then C.α ⟨l.val, h.2⟩ else 0) * x l) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        simp
      rw [hdiag, hsub] at h0
      simp only [↓reduceIte, add_zero] at h0
      have hne : C.exitRate ⟨0, hj⟩ ≠ 0 := (C.exitRate_pos _).ne'
      simp only [unitProfile]
      field_simp
      linarith
  | succ j ih =>
      intro hj
      have hrow := congrFun hfield ⟨j + 1, hj⟩
      simp only [LinearPlant.field, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct, toLinearPlant, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib] at hrow
      have hdiag : (∑ l : Fin m,
            (if (⟨j + 1, hj⟩ : Fin m) = l then -C.exitRate ⟨j + 1, hj⟩ else 0) * x l) =
          -C.exitRate ⟨j + 1, hj⟩ * x ⟨j + 1, hj⟩ := by
        rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
        · simp
        · intro l _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      have hsub : (∑ l : Fin m,
            (if h : l.val + 1 = j + 1 ∧ l.val < m - 1 then C.α ⟨l.val, h.2⟩ else 0) * x l) =
          C.α ⟨j, by omega⟩ * x ⟨j, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin m)]
        · have hcond : j + 1 = j + 1 ∧ j < m - 1 := ⟨rfl, by omega⟩
          simp [hcond]
        · intro l _ hne
          have hnc : ¬(l.val + 1 = j + 1 ∧ l.val < m - 1) := by
            rintro ⟨heq, _⟩
            exact hne (Fin.ext (show l.val = j by omega))
          rw [dite_eq_right (fun h => absurd h hnc), zero_mul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hdiag, hsub] at hrow
      have hne0 : (j + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero j
      simp only [hne0, ↓reduceIte, mul_zero, add_zero] at hrow
      have hprev := ih (by omega)
      rw [hprev] at hrow
      have hne : C.exitRate ⟨j + 1, hj⟩ ≠ 0 := (C.exitRate_pos _).ne'
      simp only [unitProfile]
      field_simp at hrow ⊢
      linarith

/-- **Uniqueness of the positive closed-loop equilibrium for an arbitrary `m`-stage cascade.**
Every positive closed-loop equilibrium `(x, z₁, z₂)` of `C.toLinearPlant.molecularLoop μ η θ`
equals the closed-form profile `(z₁* · unitProfile, μ / (θ g), θ g / η)` with `x_{m-1} = μ / θ`. -/
theorem cascade_existsUnique_positive_equilibrium {μ η θ : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hθ : 0 < θ) :
    ∃! p : (Fin m → ℝ) × ℝ × ℝ,
      (∀ i, 0 < p.1 i) ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      C.toLinearPlant.molecularLoop μ η θ p = (0, 0, 0) := by
  obtain ⟨xstar, z₁star, z₂star, hxstar, hz₁star, hz₂star, heqstar, _⟩ :=
    C.cascade_exists_positive_equilibrium hμ hη hθ
  refine ⟨(xstar, z₁star, z₂star), ⟨hxstar, hz₁star, hz₂star, heqstar⟩, ?_⟩
  rintro ⟨x, z₁, z₂⟩ ⟨_, _, _, hloop⟩
  have hfield : C.toLinearPlant.field x z₁ = 0 := congrArg Prod.fst hloop
  have hz1_eq : μ - η * z₁ * z₂ = 0 := congrArg (fun p => p.2.1) hloop
  have hz2_eq : θ * C.toLinearPlant.output x - η * z₁ * z₂ = 0 := congrArg (fun p => p.2.2) hloop
  have hfieldstar : C.toLinearPlant.field xstar z₁star = 0 := congrArg Prod.fst heqstar
  have hz1star_eq : μ - η * z₁star * z₂star = 0 := congrArg (fun p => p.2.1) heqstar
  have hz2star_eq : θ * C.toLinearPlant.output xstar - η * z₁star * z₂star = 0 :=
    congrArg (fun p => p.2.2) heqstar
  have hx_prof := C.cascade_field_eq_zero_imp_profile hfield
  have hxstar_prof := C.cascade_field_eq_zero_imp_profile hfieldstar
  have hout_eq : ∀ y : Fin m → ℝ, C.toLinearPlant.output y = y ⟨m - 1, by omega⟩ := by
    intro y
    unfold LinearPlant.output
    rw [dotProduct, Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · simp [toLinearPlant]
    · intro l _ hne
      have : l.val ≠ m - 1 := fun heq => hne (Fin.ext heq)
      simp [toLinearPlant, this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hxm : x ⟨m - 1, by omega⟩ = μ / θ := by
    rw [← hout_eq x, eq_div_iff hθ.ne']
    linarith
  have hxm_star : xstar ⟨m - 1, by omega⟩ = μ / θ := by
    rw [← hout_eq xstar, eq_div_iff hθ.ne']
    linarith
  have hg_ne : C.unitProfile (m - 1) (by omega) ≠ 0 := (C.unitProfile_pos (m - 1) (by omega)).ne'
  have hz1_same : z₁ = z₁star := by
    have h1 := hx_prof (m - 1) (by omega)
    have h2 := hxstar_prof (m - 1) (by omega)
    have hmul : z₁ * C.unitProfile (m - 1) (by omega) =
        z₁star * C.unitProfile (m - 1) (by omega) := by linarith
    exact mul_right_cancel₀ hg_ne hmul
  have hz2_same : z₂ = z₂star := by
    have hprod : η * z₁ * z₂ = η * z₁star * z₂star := by linarith
    rw [hz1_same] at hprod
    exact mul_left_cancel₀ (mul_ne_zero hη.ne' hz₁star.ne') hprod
  have hx_same : x = xstar := by
    funext i
    rw [hx_prof i.val i.isLt, hxstar_prof i.val i.isLt, hz1_same]
  exact Prod.ext hx_same (Prod.ext hz1_same hz2_same)

end CascadePlant

end GeneralPlant
end Design

end CRNT
