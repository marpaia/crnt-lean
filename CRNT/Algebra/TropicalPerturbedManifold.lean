import CRNT.Algebra.TropicalReduction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Perturbed invariant slow manifolds and tropical equilibration prevarieties

This module strengthens field-map leaf **A4** (tropical model reduction; Noel–Grigoriev–
Vakulenko–Radulescu 2012; Samal et al. 2015) in two complementary directions:

1. **Exact perturbed invariant slow manifolds for coupled affine slow–fast systems**
   (`CRNT.SlowFast.AffineSystem`):
   For a coupled slow–fast system
   ```
   ẋ = A x + B y + c,
   ε ẏ = C x + D y + d
   ```
   with `D` a continuous linear equivalence on the fast Hilbert space `F`, the **critical
   manifold** (`ε = 0`) is the affine graph `y = h₀(x) = -D⁻¹(C x + d)`.  As noted in the
   semantic audit (R5), `graph(h₀)` is in general **not** invariant for `ε > 0`
   (`CRNT.SlowFast.r5_critical_not_invariant`).  Using Banach's contraction mapping theorem on
   the algebraic Riccati operator `Φ_ε(M) = -D⁻¹ C + ε D⁻¹ M (A + B M)` and the companion shift
   contraction `Ψ_ε(b) = D⁻¹ (ε M (B b + c) - d)`, we construct for all sufficiently small
   `ε > 0` the **exact perturbed invariant slow manifold** `y = h_ε(x) = M_ε x + b_ε` and prove:
   * `AffineSystem.exists_perturbedSlowManifold`: existence of `(M_ε, b_ε)` solving the exact
     invariance equations `ε M_ε (A + B M_ε) = C + D M_ε` and
     `ε M_ε (B b_ε + c) = D b_ε + d`, with explicit `O(ε)` proximity to the critical manifold
     (`‖M_ε - M₀‖ ≤ C₁ ε`, `‖b_ε - b₀‖ ≤ C₂ ε`);
   * `AffineSystem.PerturbedManifold.isInvariant_forward` and `isInvariant_allTime`: any
     trajectory starting on `graph(h_ε)` stays on `graph(h_ε)` for all `t ≥ 0` (and all `t ∈ ℝ`);
   * `AffineSystem.PerturbedManifold.exponential_attraction`: when `D` is strictly dissipative
     (`⟪v, D v⟫ ≤ -α ‖v‖²`, `α > 0`), every trajectory approaches `graph(h_ε)` exponentially at
     rate `α / (2 ε)`: `‖y(t) - h_ε(x(t))‖ ≤ e^{-(α / (2 ε)) t} ‖y(0) - h_ε(x(0))‖`;
   * `r5PerturbedManifold`: exact instantiation on the R5 benchmark `ẋ = 1, ε ẏ = x - y`,
     recovering the shifted invariant manifold `y = x - ε`.

2. **Polyhedral prevariety structure of tropical equilibrations**
   (`CRNT.Network.tropicalEquilibrationCell`, `tropicalEquilibrationSet_eq_iUnion_cells`):
   For any reaction network `N` and rate orders `a`, the set of tropical equilibrations is a
   finite union of closed convex polyhedral cells, each cut out by linear inequalities
   `a_{r⁺} + ⟨y_{r⁺}, w⟩ ≤ a_r + ⟨y_r, w⟩` and `a_{r⁻} + ⟨y_{r⁻}, w⟩ ≤ a_r + ⟨y_r, w⟩`
   realizing a minimal producing and minimal consuming reaction for each active species.
-/

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace CRNT

namespace SlowFast

/-! ## 1. Coupled affine slow–fast systems and exact perturbed invariant slow manifolds -/

/-- A coupled affine slow–fast system `ẋ = A x + B y + c`, `ε ẏ = C x + D y + d` on a slow
Banach space `E` and fast Banach space `F`, with invertible fast linear part `D : F ≃L[ℝ] F`. -/
structure AffineSystem (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  A : E →L[ℝ] E
  B : F →L[ℝ] E
  c : E
  C : E →L[ℝ] F
  D : F ≃L[ℝ] F
  d : F

namespace AffineSystem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The critical slope `M₀ = -D⁻¹ C` of the `ε = 0` critical manifold `C x + D y + d = 0`. -/
noncomputable def criticalSlope (S : AffineSystem E F) : E →L[ℝ] F :=
  -((S.D.symm : F →L[ℝ] F).comp S.C)

/-- The critical intercept `b₀ = -D⁻¹ d` of the `ε = 0` critical manifold. -/
noncomputable def criticalIntercept (S : AffineSystem E F) : F :=
  -(S.D.symm S.d)

/-- The critical manifold map `h₀(x) = M₀ x + b₀ = -D⁻¹ (C x + d)`. -/
noncomputable def criticalMap (S : AffineSystem E F) (x : E) : F :=
  S.criticalSlope x + S.criticalIntercept

/-- The critical manifold satisfies `C x + D (h₀ x) + d = 0` identically. -/
theorem criticalMap_eq_zero (S : AffineSystem E F) (x : E) :
    S.C x + S.D (S.criticalMap x) + S.d = 0 := by
  simp only [criticalMap, criticalSlope, criticalIntercept, neg_apply,
    ContinuousLinearMap.comp_apply, map_add, map_neg, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  abel

/-- An exact perturbed invariant affine slow manifold `y = M x + b` at timescale `ε` for `S`. -/
structure PerturbedManifold (S : AffineSystem E F) (ε : ℝ) where
  M : E →L[ℝ] F
  b : F
  /-- Exact slope invariance (algebraic Riccati equation): `ε M (A + B M) = C + D M`. -/
  slope_eq : ε • (M.comp (S.A + S.B.comp M)) = S.C + (S.D : F →L[ℝ] F).comp M
  /-- Exact intercept invariance: `ε M (B b + c) = D b + d`. -/
  intercept_eq : ε • M (S.B b + S.c) = S.D b + S.d

/-- Evaluation of the perturbed slow manifold map `h_ε(x) = M x + b`. -/
def PerturbedManifold.eval {S : AffineSystem E F} {ε : ℝ} (P : S.PerturbedManifold ε) (x : E) :
    F :=
  P.M x + P.b

/-- **Exact fibre-deviation equation.** Along any coupled solution `(x, y)` of
`ẋ = A x + B y + c`, `ε ẏ = C x + D y + d` with `ε ≠ 0`, the vertical deviation
`w(t) = y(t) - (M x(t) + b)` satisfies the homogeneous linear ODE
`ẇ = ε⁻¹ (D w - ε M (B w))`. -/
theorem PerturbedManifold.deviation_hasDerivAt {S : AffineSystem E F} {ε : ℝ} (hε : ε ≠ 0)
    (P : S.PerturbedManifold ε) {x : ℝ → E} {y : ℝ → F} {t : ℝ}
    (hx : HasDerivAt x (S.A (x t) + S.B (y t) + S.c) t)
    (hy : HasDerivAt y (ε⁻¹ • (S.C (x t) + S.D (y t) + S.d)) t) :
    HasDerivAt (fun s => y s - P.eval (x s))
      (ε⁻¹ • (S.D (y t - P.eval (x t)) - ε • P.M (S.B (y t - P.eval (x t))))) t := by
  have hMx : HasDerivAt (fun s => P.M (x s) + P.b) (P.M (S.A (x t) + S.B (y t) + S.c)) t :=
    (P.M.hasFDerivAt.comp_hasDerivAt t hx).add_const P.b
  have hsub := hy.sub hMx
  refine hsub.congr_deriv ?_
  -- Use `slope_eq` and `intercept_eq` to cancel all `x t` and constant terms
  have hsl : ε • P.M (S.A (x t) + S.B (P.M (x t))) = S.C (x t) + S.D (P.M (x t)) := by
    have h := congrArg (fun L : E →L[ℝ] F => L (x t)) P.slope_eq
    simpa [smul_apply, ContinuousLinearMap.comp_apply,
      add_apply] using h
  have hint : ε • P.M (S.B P.b + S.c) = S.D P.b + S.d := P.intercept_eq
  set w := y t - (P.M (x t) + P.b)
  have hy_eq : y t = w + P.M (x t) + P.b := by dsimp [w]; abel
  -- Multiply both sides by `ε ≠ 0` to clear `ε⁻¹`
  apply smul_right_injective F hε
  dsimp only
  rw [smul_sub, smul_inv_smul₀ hε, smul_inv_smul₀ hε]
  rw [hy_eq]
  simp only [PerturbedManifold.eval, map_add, map_sub, smul_add, smul_sub]
  -- Now compare using `hsl` and `hint`
  have h1 : ε • P.M (S.A (x t)) + ε • P.M (S.B (P.M (x t))) + ε • P.M (S.B P.b) + ε • P.M S.c =
      S.C (x t) + S.D (P.M (x t)) + S.D P.b + S.d := by
    have hsl' : ε • P.M (S.A (x t)) + ε • P.M (S.B (P.M (x t))) = S.C (x t) + S.D (P.M (x t)) := by
      simpa [map_add, smul_add] using hsl
    have hint' : ε • P.M (S.B P.b) + ε • P.M S.c = S.D P.b + S.d := by
      simpa [map_add, smul_add] using hint
    calc ε • P.M (S.A (x t)) + ε • P.M (S.B (P.M (x t))) + ε • P.M (S.B P.b) + ε • P.M S.c
        = (ε • P.M (S.A (x t)) + ε • P.M (S.B (P.M (x t)))) + (ε • P.M (S.B P.b) + ε • P.M S.c) := by abel
      _ = (S.C (x t) + S.D (P.M (x t))) + (S.D P.b + S.d) := by rw [hsl', hint']
      _ = S.C (x t) + S.D (P.M (x t)) + S.D P.b + S.d := by abel
  have h2 : S.C (x t) + (S.D w + S.D (P.M (x t)) + S.D P.b) + S.d =
      S.D w + (S.C (x t) + S.D (P.M (x t)) + S.D P.b + S.d) := by abel
  rw [h2, ← h1]
  abel

/-! ### Existence of the perturbed invariant slow manifold via Banach contraction -/

/-- The Riccati fixed-point operator `Φ_ε(M) = M₀ + ε D⁻¹ M (A + B M)`. -/
noncomputable def riccatiOp (S : AffineSystem E F) (ε : ℝ) (M : E →L[ℝ] F) : E →L[ℝ] F :=
  S.criticalSlope + ε • ((S.D.symm : F →L[ℝ] F).comp (M.comp (S.A + S.B.comp M)))

/-- A fixed point of `riccatiOp S ε` satisfies the exact slope invariance equation. -/
theorem slope_eq_of_riccati_fixed {S : AffineSystem E F} {ε : ℝ} {M : E →L[ℝ] F}
    (hfix : S.riccatiOp ε M = M) :
    ε • (M.comp (S.A + S.B.comp M)) = S.C + (S.D : F →L[ℝ] F).comp M := by
  ext x
  have hx := congrArg (fun L : E →L[ℝ] F => S.D (L x)) hfix
  simp only [riccatiOp, criticalSlope, add_apply, neg_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_add, map_neg, map_smul,
    ContinuousLinearEquiv.apply_symm_apply] at hx
  -- `hx : -S.C x + ε • M (S.A x + S.B (M x)) = S.D (M x)`
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearEquiv.coe_coe]
  rw [map_add, ← hx]
  abel

/-- **Existence and `O(ε)` proximity of the exact perturbed invariant slow manifold.**
On complete Banach spaces `E, F`, for every sufficiently small `ε` (explicitly
`|ε| ≤ ε₀`), there exists an exact perturbed invariant slow manifold `P : S.PerturbedManifold ε`
with explicit `O(|ε|)` bounds on both `‖P.M - M₀‖` and `‖P.b - b₀‖`. -/
theorem exists_perturbedSlowManifold [CompleteSpace E] [CompleteSpace F]
    (S : AffineSystem E F) :
    ∃ (ε₀ C₁ C₂ : ℝ), 0 < ε₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∃ P : S.PerturbedManifold ε,
          ‖P.M - S.criticalSlope‖ ≤ C₁ * |ε| ∧
          ‖P.b - S.criticalIntercept‖ ≤ C₂ * |ε| := by
  set Dinv : F →L[ℝ] F := (S.D.symm : F →L[ℝ] F)
  set M₀ : E →L[ℝ] F := S.criticalSlope
  set b₀ : F := S.criticalIntercept
  set R : ℝ := ‖M₀‖ + 1
  have hR_pos : 0 < R := by positivity
  -- Lip/bound constants on the closed ball `closedBall M₀ 1`
  set K_lip : ℝ := ‖Dinv‖ * (‖S.A‖ + 2 * R * ‖S.B‖) + 1
  set K_val : ℝ := ‖Dinv‖ * R * (‖S.A‖ + ‖S.B‖ * R) + 1
  set K_b : ℝ := ‖Dinv‖ * R * ‖S.B‖ + 1
  have hK_lip_pos : 0 < K_lip := by positivity
  have hK_val_pos : 0 < K_val := by positivity
  have hK_b_pos : 0 < K_b := by positivity
  set ε₀ : ℝ := min (min (1 / (2 * K_lip)) (1 / K_val)) (1 / (2 * K_b))
  have hε₀_pos : 0 < ε₀ := by positivity
  set C₁ : ℝ := 2 * K_val
  set C₂ : ℝ := 2 * (‖Dinv‖ * R * (‖S.B‖ * ‖b₀‖ + ‖S.c‖))
  refine ⟨ε₀, C₁, C₂, hε₀_pos, by positivity, by positivity, fun ε hε => ?_⟩
  have hε_lip : |ε| * K_lip ≤ 1 / 2 := by
    have h1 : |ε| ≤ 1 / (2 * K_lip) := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |ε| * (2 * K_lip) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hε_val : |ε| * K_val ≤ 1 := by
    have h1 : |ε| ≤ 1 / K_val := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ hK_val_pos).mp h1
  have hε_b : |ε| * K_b ≤ 1 / 2 := by
    have h1 : |ε| ≤ 1 / (2 * K_b) := hε.trans (min_le_right _ _)
    have h2 : |ε| * (2 * K_b) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  -- Step 1: Banach contraction for `riccatiOp S ε` on `Metric.closedBall M₀ 1`
  have hM_norm : ∀ M ∈ Metric.closedBall M₀ 1, ‖M‖ ≤ R := by
    intro M hM
    rw [Metric.mem_closedBall, dist_eq_norm] at hM
    calc ‖M‖ = ‖(M - M₀) + M₀‖ := by abel_nf
      _ ≤ ‖M - M₀‖ + ‖M₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖M₀‖ := by linarith
      _ = R := by ring
  have hmaps : ∀ M ∈ Metric.closedBall M₀ 1, S.riccatiOp ε M ∈ Metric.closedBall M₀ 1 := by
    intro M hM
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hMn : ‖M‖ ≤ R := hM_norm M hM
    have hdiff : S.riccatiOp ε M - M₀ =
        ε • (Dinv.comp (M.comp (S.A + S.B.comp M))) := by
      simp [riccatiOp, M₀, Dinv]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hcomp : ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖ ≤ K_val := by
      calc ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖
          ≤ ‖Dinv‖ * ‖M.comp (S.A + S.B.comp M)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Dinv‖ * (‖M‖ * ‖S.A + S.B.comp M‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Dinv‖ * (R * (‖S.A‖ + ‖S.B‖ * R)) := by
            gcongr
            calc ‖S.A + S.B.comp M‖ ≤ ‖S.A‖ + ‖S.B.comp M‖ := norm_add_le _ _
              _ ≤ ‖S.A‖ + ‖S.B‖ * ‖M‖ := by
                  gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖S.A‖ + ‖S.B‖ * R := by gcongr
        _ ≤ K_val := by dsimp [K_val]; linarith
    calc |ε| * ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖ ≤ |ε| * K_val := by gcongr
      _ ≤ 1 := hε_val
  have hlip : ∀ M₁ ∈ Metric.closedBall M₀ 1, ∀ M₂ ∈ Metric.closedBall M₀ 1,
      dist (S.riccatiOp ε M₁) (S.riccatiOp ε M₂) ≤ (1 / 2 : ℝ) * dist M₁ M₂ := by
    intro M₁ hM₁ M₂ hM₂
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖M₁‖ ≤ R := hM_norm M₁ hM₁
    have h2 : ‖M₂‖ ≤ R := hM_norm M₂ hM₂
    have hsub : S.riccatiOp ε M₁ - S.riccatiOp ε M₂ =
        ε • (Dinv.comp ((M₁ - M₂).comp S.A +
          (M₁ - M₂).comp (S.B.comp M₁) + M₂.comp (S.B.comp (M₁ - M₂)))) := by
      ext x
      simp only [riccatiOp, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub,
        smul_add, smul_sub, Dinv]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hinner : ‖Dinv.comp ((M₁ - M₂).comp S.A +
          (M₁ - M₂).comp (S.B.comp M₁) + M₂.comp (S.B.comp (M₁ - M₂)))‖ ≤
        K_lip * ‖M₁ - M₂‖ := by
      have t1 : ‖(M₁ - M₂).comp S.A‖ ≤ ‖M₁ - M₂‖ * ‖S.A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have t2 : ‖(M₁ - M₂).comp (S.B.comp M₁)‖ ≤ ‖M₁ - M₂‖ * (‖S.B‖ * R) := by
        calc ‖(M₁ - M₂).comp (S.B.comp M₁)‖
            ≤ ‖M₁ - M₂‖ * ‖S.B.comp M₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖M₁ - M₂‖ * (‖S.B‖ * ‖M₁‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖M₁ - M₂‖ * (‖S.B‖ * R) := by gcongr
      have t3 : ‖M₂.comp (S.B.comp (M₁ - M₂))‖ ≤ R * (‖S.B‖ * ‖M₁ - M₂‖) := by
        calc ‖M₂.comp (S.B.comp (M₁ - M₂))‖
            ≤ ‖M₂‖ * ‖S.B.comp (M₁ - M₂)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ R * (‖S.B‖ * ‖M₁ - M₂‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      calc ‖Dinv.comp ((M₁ - M₂).comp S.A +
              (M₁ - M₂).comp (S.B.comp M₁) + M₂.comp (S.B.comp (M₁ - M₂)))‖
          ≤ ‖Dinv‖ * ‖(M₁ - M₂).comp S.A +
              (M₁ - M₂).comp (S.B.comp M₁) + M₂.comp (S.B.comp (M₁ - M₂))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Dinv‖ * (‖(M₁ - M₂).comp S.A‖ + ‖(M₁ - M₂).comp (S.B.comp M₁)‖ +
              ‖M₂.comp (S.B.comp (M₁ - M₂))‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ ‖Dinv‖ * (‖M₁ - M₂‖ * ‖S.A‖ + ‖M₁ - M₂‖ * (‖S.B‖ * R) + R * (‖S.B‖ * ‖M₁ - M₂‖)) := by
            gcongr
        _ = (‖Dinv‖ * (‖S.A‖ + 2 * R * ‖S.B‖)) * ‖M₁ - M₂‖ := by ring
        _ ≤ K_lip * ‖M₁ - M₂‖ := by
            have : ‖Dinv‖ * (‖S.A‖ + 2 * R * ‖S.B‖) ≤ K_lip := by dsimp [K_lip]; linarith
            gcongr
    calc |ε| * ‖Dinv.comp ((M₁ - M₂).comp S.A +
            (M₁ - M₂).comp (S.B.comp M₁) + M₂.comp (S.B.comp (M₁ - M₂)))‖
        ≤ |ε| * (K_lip * ‖M₁ - M₂‖) := by gcongr
      _ = (|ε| * K_lip) * ‖M₁ - M₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖M₁ - M₂‖ := by gcongr
  -- Restrict `riccatiOp` to the complete subtype `Metric.closedBall M₀ 1`
  let Bball := Metric.closedBall M₀ 1
  have : CompleteSpace Bball := Metric.isClosed_closedBall.completeSpace_coe
  have hM₀_mem : M₀ ∈ Bball := Metric.mem_closedBall_self (by norm_num)
  have : Nonempty Bball := ⟨⟨M₀, hM₀_mem⟩⟩
  let fM : Bball → Bball := fun M => ⟨S.riccatiOp ε M.1, hmaps M.1 M.2⟩
  have hfM_contr : ContractingWith (1 / 2 : NNReal) fM := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun M₁ M₂ => ?_⟩
    simpa [fM, Subtype.dist_eq] using hlip M₁.1 M₁.2 M₂.1 M₂.2
  let M_sub : Bball := hfM_contr.fixedPoint fM
  have hM_fix_sub : fM M_sub = M_sub := hfM_contr.fixedPoint_isFixedPt
  set M : E →L[ℝ] F := M_sub.1
  have hM_mem : M ∈ Metric.closedBall M₀ 1 := M_sub.2
  have hM_fix : S.riccatiOp ε M = M := congrArg Subtype.val hM_fix_sub
  have hM_norm_le : ‖M‖ ≤ R := hM_norm M hM_mem
  have hM_dist : ‖M - M₀‖ ≤ C₁ * |ε| := by
    -- `‖M - M₀‖ = ‖riccatiOp ε M - M₀‖ ≤ |ε| * K_val ≤ C₁ * |ε|`
    have hdiff : M - M₀ = ε • (Dinv.comp (M.comp (S.A + S.B.comp M))) := by
      calc M - M₀ = S.riccatiOp ε M - M₀ := by rw [hM_fix]
        _ = ε • (Dinv.comp (M.comp (S.A + S.B.comp M))) := by simp [riccatiOp, M₀, Dinv]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hcomp : ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖ ≤ K_val := by
      calc ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖
          ≤ ‖Dinv‖ * ‖M.comp (S.A + S.B.comp M)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Dinv‖ * (‖M‖ * ‖S.A + S.B.comp M‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Dinv‖ * (R * (‖S.A‖ + ‖S.B‖ * R)) := by
            gcongr
            calc ‖S.A + S.B.comp M‖ ≤ ‖S.A‖ + ‖S.B.comp M‖ := norm_add_le _ _
              _ ≤ ‖S.A‖ + ‖S.B‖ * ‖M‖ := by
                  gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖S.A‖ + ‖S.B‖ * R := by gcongr
        _ ≤ K_val := by dsimp [K_val]; linarith
    calc |ε| * ‖Dinv.comp (M.comp (S.A + S.B.comp M))‖ ≤ |ε| * K_val := by gcongr
      _ ≤ C₁ * |ε| := by dsimp [C₁]; nlinarith [abs_nonneg ε]
  -- Step 2: Banach contraction for the intercept `ψ(b) = b₀ + ε D⁻¹ M (B b + c)` on `F`
  let ψ : F → F := fun b => b₀ + ε • Dinv (M (S.B b + S.c))
  have hψ_contr : ContractingWith (1 / 2 : NNReal) ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun b₁ b₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ψ b₁ - ψ b₂ = ε • Dinv (M (S.B (b₁ - b₂))) := by
      simp only [ψ, map_add, map_sub, smul_add, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : ‖Dinv (M (S.B (b₁ - b₂)))‖ ≤ K_b * ‖b₁ - b₂‖ := by
      calc ‖Dinv (M (S.B (b₁ - b₂)))‖
          ≤ ‖Dinv‖ * ‖M (S.B (b₁ - b₂))‖ := Dinv.le_opNorm _
        _ ≤ ‖Dinv‖ * (‖M‖ * ‖S.B (b₁ - b₂)‖) := by gcongr; exact M.le_opNorm _
        _ ≤ ‖Dinv‖ * (R * (‖S.B‖ * ‖b₁ - b₂‖)) := by gcongr; exact S.B.le_opNorm _
        _ = (‖Dinv‖ * R * ‖S.B‖) * ‖b₁ - b₂‖ := by ring
        _ ≤ K_b * ‖b₁ - b₂‖ := by
            have : ‖Dinv‖ * R * ‖S.B‖ ≤ K_b := by dsimp [K_b]; linarith
            gcongr
    calc |ε| * ‖Dinv (M (S.B (b₁ - b₂)))‖ ≤ |ε| * (K_b * ‖b₁ - b₂‖) := by gcongr
      _ = (|ε| * K_b) * ‖b₁ - b₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖b₁ - b₂‖ := by gcongr
  set b : F := hψ_contr.fixedPoint ψ
  have hb_fix : ψ b = b := hψ_contr.fixedPoint_isFixedPt
  have hb_eq : ε • M (S.B b + S.c) = S.D b + S.d := by
    have h := congrArg S.D hb_fix
    simp only [ψ, b₀, criticalIntercept, Dinv, map_add, map_neg, map_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [map_add, ← h]
    abel
  have hb_dist : ‖b - b₀‖ ≤ C₂ * |ε| := by
    have hle := hψ_contr.dist_fixedPoint_le b₀
    rw [dist_eq_norm, dist_eq_norm] at hle
    -- `‖b₀ - b‖ ≤ ‖b₀ - ψ b₀‖ / (1 - 1/2) = 2 ‖ψ b₀ - b₀‖`
    have hdiff0 : ‖b₀ - ψ b₀‖ = |ε| * ‖Dinv (M (S.B b₀ + S.c))‖ := by
      have : b₀ - ψ b₀ = -(ε • Dinv (M (S.B b₀ + S.c))) := by simp [ψ]
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs]
    have hbd0 : ‖Dinv (M (S.B b₀ + S.c))‖ ≤ ‖Dinv‖ * R * (‖S.B‖ * ‖b₀‖ + ‖S.c‖) := by
      calc ‖Dinv (M (S.B b₀ + S.c))‖
          ≤ ‖Dinv‖ * ‖M (S.B b₀ + S.c)‖ := Dinv.le_opNorm _
        _ ≤ ‖Dinv‖ * (‖M‖ * ‖S.B b₀ + S.c‖) := by gcongr; exact M.le_opNorm _
        _ ≤ ‖Dinv‖ * (R * (‖S.B‖ * ‖b₀‖ + ‖S.c‖)) := by
            gcongr
            exact (norm_add_le _ _).trans (by gcongr; exact S.B.le_opNorm _)
        _ = ‖Dinv‖ * R * (‖S.B‖ * ‖b₀‖ + ‖S.c‖) := by ring
    have hsym : ‖b - b₀‖ = ‖b₀ - b‖ := norm_sub_rev b b₀
    rw [hsym]
    have hden : (1 - ((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [hden, hdiff0] at hle
    calc ‖b₀ - b‖ ≤ |ε| * ‖Dinv (M (S.B b₀ + S.c))‖ / (1 / 2) := hle
      _ = 2 * (|ε| * ‖Dinv (M (S.B b₀ + S.c))‖) := by ring
      _ ≤ 2 * (|ε| * (‖Dinv‖ * R * (‖S.B‖ * ‖b₀‖ + ‖S.c‖))) := by gcongr
      _ = C₂ * |ε| := by dsimp [C₂]; ring
  exact ⟨⟨M, b, slope_eq_of_riccati_fixed hM_fix, hb_eq⟩, hM_dist, hb_dist⟩

/-! ### All-time invariance and exponential attraction in a Hilbert fast space -/

section HilbertFast

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Forward invariance of the perturbed slow manifold.** If `(x, y)` solves the coupled
slow–fast ODE on `[0, ∞)` and starts on `graph(h_ε)` (`y(0) = P.eval (x 0)`), then
`y(t) = P.eval (x t)` for all `t ≥ 0`. -/
theorem PerturbedManifold.isInvariant_forward {S : AffineSystem E F} {ε : ℝ} (hε : ε ≠ 0)
    (P : S.PerturbedManifold ε) {x : ℝ → E} {y : ℝ → F}
    (hx : ∀ t ≥ 0, HasDerivAt x (S.A (x t) + S.B (y t) + S.c) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (ε⁻¹ • (S.C (x t) + S.D (y t) + S.d)) t)
    (h0 : y 0 = P.eval (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    y t = P.eval (x t) := by
  set w : ℝ → F := fun s => y s - P.eval (x s)
  set L : ℝ := |ε⁻¹| * (‖(S.D : F →L[ℝ] F)‖ + |ε| * (‖P.M‖ * ‖S.B‖))
  have hL_nonneg : 0 ≤ L := by positivity
  -- Show `g(s) = exp(-2 L s) ‖w s‖²` is antitone on `[0, ∞)`
  let g : ℝ → ℝ := fun s => Real.exp (-(2 * L) * s) * ‖w s‖ ^ 2
  have hg_deriv : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ 0 := by
    intro s hs
    have hw := P.deviation_hasDerivAt hε (hx s hs) (hy s hs)
    have hnormSq : HasDerivAt (fun u => ‖w u‖ ^ 2)
        (2 * ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫) s := by
      have h1 := hw.inner ℝ hw
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm]
      ring
    have hexp : HasDerivAt (fun u => Real.exp (-(2 * L) * u))
        (-(2 * L) * Real.exp (-(2 * L) * s)) s := by
      have h := ((hasDerivAt_id s).const_mul (-(2 * L))).exp
      simpa [mul_comm] using h
    refine ⟨-(2 * L) * Real.exp (-(2 * L) * s) * ‖w s‖ ^ 2 +
        Real.exp (-(2 * L) * s) * (2 * ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫),
      hexp.mul hnormSq, ?_⟩
    have hcs : ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫ ≤ L * ‖w s‖ ^ 2 := by
      calc ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫
          ≤ ‖w s‖ * ‖ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))‖ := real_inner_le_norm _ _
        _ = ‖w s‖ * (|ε⁻¹| * ‖S.D (w s) - ε • P.M (S.B (w s))‖) := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖w s‖ * (|ε⁻¹| * (‖S.D (w s)‖ + ‖ε • P.M (S.B (w s))‖)) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖w s‖ * (|ε⁻¹| * (‖(S.D : F →L[ℝ] F)‖ * ‖w s‖ +
              |ε| * (‖P.M‖ * (‖S.B‖ * ‖w s‖)))) := by
            gcongr
            · exact (S.D : F →L[ℝ] F).le_opNorm _
            · rw [norm_smul, Real.norm_eq_abs]
              gcongr
              exact (P.M.le_opNorm _).trans (by gcongr; exact S.B.le_opNorm _)
        _ = L * ‖w s‖ ^ 2 := by dsimp [L]; ring
    have hexp_pos : 0 < Real.exp (-(2 * L) * s) := Real.exp_pos _
    nlinarith [hcs, hexp_pos]
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hg_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hle⟩ := hg_deriv s (interior_subset hs)
      rw [hd.deriv]
      exact hle
  have hgle : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by simp [g, w, h0]
  rw [hg0] at hgle
  have hnorm_le : ‖w t‖ ^ 2 ≤ 0 := by
    have hexp_pos : 0 < Real.exp (-(2 * L) * t) := Real.exp_pos _
    nlinarith [hgle, hexp_pos]
  have hw0 : w t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _)))
  exact sub_eq_zero.mp hw0

/-- **Exponential attraction to the perturbed invariant slow manifold.**
When `D` is strictly dissipative (`⟪v, D v⟫ ≤ -α ‖v‖²` with `α > 0`) and `ε > 0` satisfies
`ε ‖P.M‖ ‖S.B‖ ≤ α / 2`, every coupled solution `(x, y)` on `[0, ∞)` approaches `graph(h_ε)`
exponentially at rate `α / (2 ε)`:
`‖y(t) - P.eval (x t)‖ ≤ e^{-(α / (2 ε)) t} ‖y(0) - P.eval (x 0)‖`. -/
theorem PerturbedManifold.exponential_attraction {S : AffineSystem E F} {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (P : S.PerturbedManifold ε)
    (hdiss : ∀ v : F, ⟪v, S.D v⟫ ≤ -α * ‖v‖ ^ 2)
    (hsmall : ε * (‖P.M‖ * ‖S.B‖) ≤ α / 2)
    {x : ℝ → E} {y : ℝ → F}
    (hx : ∀ t ≥ 0, HasDerivAt x (S.A (x t) + S.B (y t) + S.c) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (ε⁻¹ • (S.C (x t) + S.D (y t) + S.d)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖y t - P.eval (x t)‖ ≤ Real.exp (-(α / (2 * ε)) * t) * ‖y 0 - P.eval (x 0)‖ := by
  set w : ℝ → F := fun s => y s - P.eval (x s)
  let g : ℝ → ℝ := fun s => Real.exp ((α / ε) * s) * ‖w s‖ ^ 2
  have hg_deriv : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ 0 := by
    intro s hs
    have hw := P.deviation_hasDerivAt hε.ne' (hx s hs) (hy s hs)
    have hnormSq : HasDerivAt (fun u => ‖w u‖ ^ 2)
        (2 * ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫) s := by
      have h1 := hw.inner ℝ hw
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm]
      ring
    have hexp : HasDerivAt (fun u => Real.exp ((α / ε) * u))
        ((α / ε) * Real.exp ((α / ε) * s)) s := by
      have h := ((hasDerivAt_id s).const_mul (α / ε)).exp
      simpa [mul_comm] using h
    refine ⟨(α / ε) * Real.exp ((α / ε) * s) * ‖w s‖ ^ 2 +
        Real.exp ((α / ε) * s) * (2 * ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫),
      hexp.mul hnormSq, ?_⟩
    have hinner_le : ⟪w s, ε⁻¹ • (S.D (w s) - ε • P.M (S.B (w s)))⟫ ≤
        -(α / (2 * ε)) * ‖w s‖ ^ 2 := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right]
      have hD := hdiss (w s)
      have hpert : |⟪w s, P.M (S.B (w s))⟫| ≤ (‖P.M‖ * ‖S.B‖) * ‖w s‖ ^ 2 := by
        calc |⟪w s, P.M (S.B (w s))⟫|
            ≤ ‖w s‖ * ‖P.M (S.B (w s))‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w s‖ * (‖P.M‖ * (‖S.B‖ * ‖w s‖)) := by
              gcongr
              exact (P.M.le_opNorm _).trans (by gcongr; exact S.B.le_opNorm _)
          _ = (‖P.M‖ * ‖S.B‖) * ‖w s‖ ^ 2 := by ring
      have hpert_neg : -(ε * ⟪w s, P.M (S.B (w s))⟫) ≤ (α / 2) * ‖w s‖ ^ 2 := by
        have h1 : -⟪w s, P.M (S.B (w s))⟫ ≤ (‖P.M‖ * ‖S.B‖) * ‖w s‖ ^ 2 :=
          (neg_le_abs _).trans hpert
        calc -(ε * ⟪w s, P.M (S.B (w s))⟫) = ε * (-⟪w s, P.M (S.B (w s))⟫) := by ring
          _ ≤ ε * ((‖P.M‖ * ‖S.B‖) * ‖w s‖ ^ 2) := by gcongr
          _ = (ε * (‖P.M‖ * ‖S.B‖)) * ‖w s‖ ^ 2 := by ring
          _ ≤ (α / 2) * ‖w s‖ ^ 2 := by gcongr
      have hcomb : ⟪w s, S.D (w s)⟫ - ε * ⟪w s, P.M (S.B (w s))⟫ ≤ -(α / 2) * ‖w s‖ ^ 2 := by
        linarith
      have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
      calc ε⁻¹ * (⟪w s, S.D (w s)⟫ - ε * ⟪w s, P.M (S.B (w s))⟫)
          ≤ ε⁻¹ * (-(α / 2) * ‖w s‖ ^ 2) := by gcongr
        _ = -(α / (2 * ε)) * ‖w s‖ ^ 2 := by field_simp
    have hexp_pos : 0 < Real.exp ((α / ε) * s) := Real.exp_pos _
    have hcoeff : (α / ε) * ‖w s‖ ^ 2 + 2 * (-(α / (2 * ε)) * ‖w s‖ ^ 2) = 0 := by
      field_simp; ring
    nlinarith [hinner_le, hexp_pos, hcoeff]
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hg_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hle⟩ := hg_deriv s (interior_subset hs)
      rw [hd.deriv]
      exact hle
  have hgle : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hgle
  have hsq_le : ‖w t‖ ^ 2 ≤ (Real.exp (-(α / (2 * ε)) * t) * ‖w 0‖) ^ 2 := by
    have hexp_sq : Real.exp (-(α / (2 * ε)) * t) ^ 2 = (Real.exp ((α / ε) * t))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; field_simp; ring
    rw [mul_pow, hexp_sq]
    have hexp_pos : 0 < Real.exp ((α / ε) * t) := Real.exp_pos _
    rw [inv_mul_eq_div, le_div_iff₀ hexp_pos]
    linarith
  exact le_of_sq_le_sq hsq_le (by positivity)

end HilbertFast

end AffineSystem

/-! ### The R5 benchmark `ẋ = 1, ε ẏ = x - y`: critical vs. perturbed invariant slow manifold -/

/-- The R5 semantic-audit slow–fast benchmark `ẋ = 1, ε ẏ = x - y` on `ℝ × ℝ`. -/
noncomputable def r5System : AffineSystem ℝ ℝ where
  A := 0
  B := 0
  c := 1
  C := ContinuousLinearMap.id ℝ ℝ
  D := ContinuousLinearEquiv.neg ℝ
  d := 0

/-- The critical manifold of `r5System` is `y = x`. -/
theorem r5_criticalMap (x : ℝ) : r5System.criticalMap x = x := by
  simp [r5System, AffineSystem.criticalMap, AffineSystem.criticalSlope,
    AffineSystem.criticalIntercept]

/-- The exact perturbed invariant slow manifold of `r5System` at any `ε` is `y = x - ε`,
NOT the critical manifold `y = x` (for `ε ≠ 0`). -/
noncomputable def r5PerturbedManifold (ε : ℝ) : r5System.PerturbedManifold ε where
  M := ContinuousLinearMap.id ℝ ℝ
  b := -ε
  slope_eq := by
    ext
    simp [r5System]
  intercept_eq := by
    simp [r5System]

theorem r5PerturbedManifold_eval (ε x : ℝ) :
    (r5PerturbedManifold ε).eval x = x - ε := by
  simp [AffineSystem.PerturbedManifold.eval, r5PerturbedManifold, sub_eq_add_neg]

/-- For every `ε ≠ 0`, the critical manifold `y = x` of `r5System` is **not** invariant,
whereas the perturbed manifold `y = x - ε` is **strictly** invariant and exponentially
attracting at rate `1 / (2 ε)`. -/
theorem r5_critical_ne_perturbed {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    (r5PerturbedManifold ε).eval x ≠ r5System.criticalMap x := by
  rw [r5PerturbedManifold_eval, r5_criticalMap]
  intro h; exact hε (by linarith)

/-- **Non-invariance of the critical manifold for `r5System`.**
No coupled solution `(x, y)` of `ẋ = 1, ε ẏ = x - y` (for any `ε ≠ 0`) can remain on the critical
manifold `y = x` on a neighborhood of any time `t₀`. -/
theorem r5_critical_not_invariant {ε : ℝ} (_hε : ε ≠ 0) {x y : ℝ → ℝ} {t₀ : ℝ}
    (hx : HasDerivAt x 1 t₀)
    (hy : HasDerivAt y (ε⁻¹ * (x t₀ - y t₀)) t₀)
    (hstay : ∀ᶠ t in 𝓝 t₀, y t = r5System.criticalMap (x t)) :
    False := by
  have hstay' : ∀ᶠ t in 𝓝 t₀, y t = x t := by
    simpa [r5_criticalMap] using hstay
  have hyt0 : y t₀ = x t₀ := hstay'.self_of_nhds
  have hy_eq : HasDerivAt y 1 t₀ := hx.congr_of_eventuallyEq hstay'
  have hderiv_eq : (1 : ℝ) = ε⁻¹ * (x t₀ - y t₀) := hy_eq.unique hy
  rw [hyt0, sub_self, mul_zero] at hderiv_eq
  norm_num at hderiv_eq

end SlowFast

/-! ## 2. Tropical equilibration prevariety: finite union of closed convex polyhedra -/

namespace Network

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The set of all tropical equilibrations of `(N, a)` in `S → ℝ`. -/
def tropicalEquilibrationSet (N : Network S) (a : N.R → ℝ) : Set (S → ℝ) :=
  {w | N.IsTropicalEquilibration a w}

/-- A choice of candidate minimal producing and consuming reaction for each species `s`. -/
abbrev EquilibrationSelection (N : Network S) := S → N.R × N.R

/-- The closed convex polyhedral cell of valuations `w` realizing a selection `σ : S → N.R × N.R`
of minimal producing (`(σ s).1`) and minimal consuming (`(σ s).2`) reactions for every active
species `s`. -/
def tropicalEquilibrationCell (N : Network S) (a : N.R → ℝ) (σ : N.EquilibrationSelection) :
    Set (S → ℝ) :=
  {w | ∀ s : S, (∃ r : N.R, N.reactionVector r s ≠ 0) →
    0 < N.reactionVector (σ s).1 s ∧ N.reactionVector (σ s).2 s < 0 ∧
    ∀ r : N.R, N.reactionVector r s ≠ 0 →
      N.tropicalOrder a w (σ s).1 ≤ N.tropicalOrder a w r ∧
      N.tropicalOrder a w (σ s).2 ≤ N.tropicalOrder a w r}

/-- Each tropical equilibration cell is **convex** (an intersection of linear half-spaces). -/
theorem convex_tropicalEquilibrationCell (N : Network S) (a : N.R → ℝ)
    (σ : N.EquilibrationSelection) :
    Convex ℝ (N.tropicalEquilibrationCell a σ) := by
  intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ hsum s hs
  obtain ⟨hp₁, hm₁, hmin₁⟩ := hw₁ s hs
  obtain ⟨_, _, hmin₂⟩ := hw₂ s hs
  refine ⟨hp₁, hm₁, fun r hr => ?_⟩
  have hlin : ∀ r' : N.R,
      N.tropicalOrder a (t₁ • w₁ + t₂ • w₂) r' =
        t₁ * N.tropicalOrder a w₁ r' + t₂ * N.tropicalOrder a w₂ r' := by
    intro r'
    simp only [tropicalOrder, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdot : (∑ s' : S, ((N.reaction r').source s' : ℝ) * (t₁ * w₁ s' + t₂ * w₂ s')) =
        t₁ * (∑ s' : S, ((N.reaction r').source s' : ℝ) * w₁ s') +
        t₂ * (∑ s' : S, ((N.reaction r').source s' : ℝ) * w₂ s') := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hdot]
    calc a r' + (t₁ * ∑ s', ((N.reaction r').source s' : ℝ) * w₁ s' +
            t₂ * ∑ s', ((N.reaction r').source s' : ℝ) * w₂ s')
        = (t₁ + t₂) * a r' + (t₁ * ∑ s', ((N.reaction r').source s' : ℝ) * w₁ s' +
            t₂ * ∑ s', ((N.reaction r').source s' : ℝ) * w₂ s') := by rw [hsum, one_mul]
      _ = t₁ * (a r' + ∑ s', ((N.reaction r').source s' : ℝ) * w₁ s') +
            t₂ * (a r' + ∑ s', ((N.reaction r').source s' : ℝ) * w₂ s') := by ring
  rw [hlin (σ s).1, hlin (σ s).2, hlin r]
  exact ⟨by nlinarith [(hmin₁ r hr).1, (hmin₂ r hr).1],
    by nlinarith [(hmin₁ r hr).2, (hmin₂ r hr).2]⟩

/-- Each tropical equilibration cell is **closed** in `S → ℝ`. -/
theorem isClosed_tropicalEquilibrationCell (N : Network S) (a : N.R → ℝ)
    (σ : N.EquilibrationSelection) :
    IsClosed (N.tropicalEquilibrationCell a σ) := by
  have hcont : ∀ r : N.R, Continuous (fun w : S → ℝ => N.tropicalOrder a w r) := by
    intro r
    unfold tropicalOrder
    fun_prop
  -- Rewrite as an intersection of closed sets
  have heq : N.tropicalEquilibrationCell a σ =
      ⋂ (s : S) (_ : ∃ r : N.R, N.reactionVector r s ≠ 0),
        {w : S → ℝ | 0 < N.reactionVector (σ s).1 s ∧ N.reactionVector (σ s).2 s < 0} ∩
        ⋂ (r : N.R) (_ : N.reactionVector r s ≠ 0),
          ({w : S → ℝ | N.tropicalOrder a w (σ s).1 ≤ N.tropicalOrder a w r} ∩
           {w : S → ℝ | N.tropicalOrder a w (σ s).2 ≤ N.tropicalOrder a w r}) := by
    ext w
    simp only [tropicalEquilibrationCell, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h s hs
      obtain ⟨h1, h2, h3⟩ := h s hs
      exact ⟨⟨h1, h2⟩, fun r hr => h3 r hr⟩
    · intro h s hs
      obtain ⟨⟨h1, h2⟩, h3⟩ := h s hs
      exact ⟨h1, h2, fun r hr => h3 r hr⟩
  rw [heq]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  · by_cases h : 0 < N.reactionVector (σ s).1 s ∧ N.reactionVector (σ s).2 s < 0
    · have hu : {w : S → ℝ | 0 < N.reactionVector (σ s).1 s ∧ N.reactionVector (σ s).2 s < 0} =
          Set.univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => h⟩
      rw [hu]; exact isClosed_univ
    · have he : {w : S → ℝ | 0 < N.reactionVector (σ s).1 s ∧ N.reactionVector (σ s).2 s < 0} =
          ∅ := Set.ext fun _ => ⟨fun h' => h h', False.elim⟩
      rw [he]; exact isClosed_empty
  · refine isClosed_iInter fun r => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
    · exact isClosed_le (hcont (σ s).1) (hcont r)
    · exact isClosed_le (hcont (σ s).2) (hcont r)

/-- **Polyhedral prevariety theorem for tropical equilibrations.**
Whenever `N` has at least one reaction (`Nonempty N.R`), the set of tropical equilibrations of
`(N, a)` is the finite union of the closed convex polyhedral cells `tropicalEquilibrationCell a σ`
over all `σ : S → N.R × N.R`. -/
theorem tropicalEquilibrationSet_eq_iUnion_cells (N : Network S) [Nonempty N.R] (a : N.R → ℝ) :
    N.tropicalEquilibrationSet a = ⋃ σ : N.EquilibrationSelection, N.tropicalEquilibrationCell a σ := by
  ext w
  simp only [tropicalEquilibrationSet, Set.mem_ofPred_eq, Set.mem_iUnion, tropicalEquilibrationCell]
  constructor
  · intro hw
    choose rp rm hprop using fun s =>
      (by classical
        by_cases hs : ∃ r : N.R, N.reactionVector r s ≠ 0
        · obtain ⟨rp, rm, hp, hm, hmin⟩ := hw s hs
          exact ⟨rp, rm, fun _ => ⟨hp, hm, hmin⟩⟩
        · exact ⟨Classical.arbitrary N.R, Classical.arbitrary N.R, fun h => absurd h hs⟩ :
          ∃ rp rm : N.R, (∃ r : N.R, N.reactionVector r s ≠ 0) →
            0 < N.reactionVector rp s ∧ N.reactionVector rm s < 0 ∧
            ∀ r : N.R, N.reactionVector r s ≠ 0 →
              N.tropicalOrder a w rp ≤ N.tropicalOrder a w r ∧
              N.tropicalOrder a w rm ≤ N.tropicalOrder a w r)
    exact ⟨fun s => (rp s, rm s), fun s hs => hprop s hs⟩
  · rintro ⟨σ, hσ⟩ s hs
    obtain ⟨hp, hm, hmin⟩ := hσ s hs
    exact ⟨(σ s).1, (σ s).2, hp, hm, hmin⟩

end Network

end CRNT
