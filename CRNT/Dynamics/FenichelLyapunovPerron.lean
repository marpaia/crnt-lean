import CRNT.Dynamics.FlowConstruction
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fenichel Invariant Slow Manifold Persistence via the Lyapunov–Perron Operator

This module proves genuine continuous-time invariant slow-manifold persistence for nonlinear
singularly perturbed ODE systems on Banach spaces `Y × E`:

$$\dot{y} = \varepsilon \, g(y, z), \qquad \dot{z} = -\lambda (z - h_0(y)) + \varepsilon \, r(y, z)$$

with uniform fast-fibre contraction rate `λ > 0`, Lipschitz bounded critical manifold `h₀ : Y → E`,
and Lipschitz bounded slow/fast nonlinearities `g : Y × E → Y`, `r : Y × E → E`.

Unlike abstract discrete graph-transform results (`CRNT.Dynamics.FenichelPersistence`), this module
constructs the **exact continuous-time Lyapunov–Perron integral operator** directly from the ODE:

$$(\mathcal{T}\sigma)(y_0) := \int_0^\infty e^{-\lambda u} \Big(\lambda \, h_0(y_\sigma(y_0, -u)) +
  \varepsilon \, r(y_\sigma(y_0, -u), \sigma(y_\sigma(y_0, -u)))\Big) \, du,$$

where `y_σ(y₀, ·)` is the unique global two-sided solution of the reduced slow ODE
`ẏ = ε g(y, σ(y))` through `y₀`.

Main results:

* `ODE.SlowFastSystem.lyapunovPerron_contracting`: Under the explicit spectral-gap inequality
  (automatically satisfied for all sufficiently small `ε ≥ 0`), `𝒯` is a strict contraction on the
  complete metric space of bounded `L`-Lipschitz sections `Y → E`.
* `ODE.SlowFastSystem.exists_unique_slowManifold`: By Banach's fixed-point theorem, there exists a
  unique bounded `L`-Lipschitz fixed section `h_ε : Y → E`.
* `ODE.SlowFastSystem.slowManifold_dist_critical`: **Exact `O(ε)` closeness to the critical
  manifold**: `‖h_ε y₀ - h₀ y₀‖ ≤ (ε / λ) * (L₀ * M_g + M_r)` for all `y₀ ∈ Y`.
* `ODE.SlowFastSystem.slowManifold_continuous_invariant`: **Exact continuous-time invariance**
  under the full nonlinear coupled slow–fast ODE for all `t ∈ ℝ`: for every `y₀ ∈ Y`, the curve
  `t ↦ (y(t), h_ε(y(t)))` is an exact global integral curve of the full coupled ODE
  `ẏ = ε g(y, z)`, `ż = -λ (z - h₀(y)) + ε r(y, z)`.

Nothing here is an axiom or a `sorry`.
-/

open MeasureTheory Set Filter BoundedContinuousFunction
open scoped NNReal Topology

namespace ODE

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Data of a nonlinear singularly perturbed slow–fast ODE system on `Y × E`:
`ẏ = ε • g(y, z)`, `ż = -λ • (z - h₀(y)) + ε • r(y, z)`. -/
structure SlowFastSystem (Y E : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Uniform fast-fibre contraction rate `λ > 0`. -/
  lam : ℝ
  lam_pos : 0 < lam
  /-- Singular perturbation parameter `ε ≥ 0`. -/
  eps : ℝ
  eps_nonneg : 0 ≤ eps
  /-- Critical manifold `h₀ : Y → E` at `ε = 0`. -/
  h₀ : Y → E
  L₀ : ℝ≥0
  M₀ : ℝ≥0
  h₀_lip : LipschitzWith L₀ h₀
  h₀_bdd : ∀ y, ‖h₀ y‖ ≤ M₀
  /-- Slow vector field `g : Y × E → Y`. -/
  g : Y × E → Y
  Lg : ℝ≥0
  Mg : ℝ≥0
  g_lip : LipschitzWith Lg g
  g_bdd : ∀ p, ‖g p‖ ≤ Mg
  /-- Fast perturbation nonlinearity `r : Y × E → E`. -/
  r : Y × E → E
  Lr : ℝ≥0
  Mr : ℝ≥0
  r_lip : LipschitzWith Lr r
  r_bdd : ∀ p, ‖r p‖ ≤ Mr

namespace SlowFastSystem

variable (S : SlowFastSystem Y E)

/-- The closed subset of `Y →ᵇ E` consisting of `L`-Lipschitz sections bounded in norm by `M`. -/
def lipSectionSet (L M : ℝ≥0) : Set (Y →ᵇ E) :=
  {σ | LipschitzWith L σ ∧ ∀ y, ‖σ y‖ ≤ M}

omit [NormedSpace ℝ Y] [CompleteSpace Y] [NormedSpace ℝ E] [CompleteSpace E] in
theorem isClosed_lipSectionSet (L M : ℝ≥0) : IsClosed (lipSectionSet (Y := Y) (E := E) L M) := by
  have h1 : IsClosed {σ : Y →ᵇ E | LipschitzWith L σ} := by
    have heq : {σ : Y →ᵇ E | LipschitzWith L σ} =
        ⋂ (y₁ : Y) (y₂ : Y), {σ : Y →ᵇ E | dist (σ y₁) (σ y₂) ≤ (L : ℝ) * dist y₁ y₂} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, lipschitzWith_iff_dist_le_mul]
    rw [heq]
    refine isClosed_iInter fun y₁ => isClosed_iInter fun y₂ => ?_
    exact isClosed_le ((continuous_eval_const y₁).dist (continuous_eval_const y₂)) continuous_const
  have h2 : IsClosed {σ : Y →ᵇ E | ∀ y, ‖σ y‖ ≤ (M : ℝ)} := by
    have heq : {σ : Y →ᵇ E | ∀ y, ‖σ y‖ ≤ (M : ℝ)} =
        ⋂ y : Y, {σ : Y →ᵇ E | ‖σ y‖ ≤ (M : ℝ)} := by
      ext σ; simp
    rw [heq]
    refine isClosed_iInter fun y => ?_
    exact isClosed_le (continuous_eval_const y).norm continuous_const
  exact h1.inter h2

/-- The complete metric space of `L`-Lipschitz bounded sections `Y → E`. -/
abbrev LipSection (L M : ℝ≥0) := ↥(lipSectionSet (Y := Y) (E := E) L M)

instance instCompleteSpaceLipSection (L M : ℝ≥0) :
    CompleteSpace (LipSection (Y := Y) (E := E) L M) :=
  (isClosed_lipSectionSet (Y := Y) (E := E) L M).completeSpace_coe

/-- Helper to construct a `Y →ᵇ E` from a continuous map bounded in norm by `M`. -/
private noncomputable def mkBCFOfNormBound (f : C(Y, E)) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) : Y →ᵇ E :=
  BoundedContinuousFunction.mkOfBound f (2 * M) fun x y => by
    calc dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = 2 * M := by ring

/-- The reduced slow vector field `y ↦ ε • g(y, σ(y))` induced by a section `σ`. -/
def reducedSlowField (σ : Y → E) (y : Y) : Y :=
  S.eps • S.g (y, σ y)

/-- Lipschitz constant `μ = ε · L_g · max(1, L)` of the reduced slow vector field. -/
noncomputable def slowLipConst (L : ℝ≥0) : ℝ≥0 :=
  ⟨S.eps, S.eps_nonneg⟩ * S.Lg * max 1 L

omit [CompleteSpace Y] [CompleteSpace E] in
theorem reducedSlowField_lip {L : ℝ≥0} {σ : Y → E} (hσ : LipschitzWith L σ) :
    LipschitzWith (S.slowLipConst L) (S.reducedSlowField σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  simp only [reducedSlowField, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg S.eps_nonneg]
  have hg := (lipschitzWith_iff_dist_le_mul.mp S.g_lip) (y₁, σ y₁) (y₂, σ y₂)
  simp only [dist_eq_norm] at hg
  have hprod : ‖(y₁, σ y₁) - (y₂, σ y₂)‖ ≤ (max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, NNReal.coe_one, max_le_iff]
    constructor
    · calc ‖y₁ - y₂‖ = 1 * ‖y₁ - y₂‖ := (one_mul _).symm
        _ ≤ max 1 (L : ℝ) * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right (le_max_left 1 (L : ℝ)) (norm_nonneg _)
    · have hs := (lipschitzWith_iff_dist_le_mul.mp hσ) y₁ y₂
      simp only [dist_eq_norm] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L : ℝ)) (norm_nonneg _))
  calc S.eps * ‖S.g (y₁, σ y₁) - S.g (y₂, σ y₂)‖
      ≤ S.eps * ((S.Lg : ℝ) * ‖(y₁, σ y₁) - (y₂, σ y₂)‖) :=
        mul_le_mul_of_nonneg_left hg S.eps_nonneg
    _ ≤ S.eps * ((S.Lg : ℝ) * ((max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod S.Lg.coe_nonneg) S.eps_nonneg
    _ = ((S.slowLipConst L : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by
        simp only [slowLipConst, NNReal.coe_mul]
        change S.eps * ((S.Lg : ℝ) * (↑(max 1 L) * ‖y₁ - y₂‖)) =
          S.eps * (S.Lg : ℝ) * ↑(max 1 L) * ‖y₁ - y₂‖
        ring

omit [CompleteSpace Y] [CompleteSpace E] in
theorem reducedSlowField_bdd (σ : Y → E) (y : Y) :
    ‖S.reducedSlowField σ y‖ ≤ (⟨S.eps, S.eps_nonneg⟩ * S.Mg : ℝ≥0) := by
  simp only [reducedSlowField, norm_smul, Real.norm_of_nonneg S.eps_nonneg]
  exact mul_le_mul_of_nonneg_left (S.g_bdd (y, σ y)) S.eps_nonneg

/-- Global two-sided integral curve of the reduced slow ODE `ẏ = ε • g(y, σ(y))` through `y₀`. -/
noncomputable def slowCurve {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    ℝ → Y :=
  Classical.choose (exists_isIntegralCurve (S.reducedSlowField_lip σ.2.1)
    (S.reducedSlowField_bdd σ.1) y₀)

omit [CompleteSpace E] in
theorem slowCurve_zero {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    S.slowCurve σ y₀ 0 = y₀ :=
  (Classical.choose_spec (exists_isIntegralCurve (S.reducedSlowField_lip σ.2.1)
    (S.reducedSlowField_bdd σ.1) y₀)).1

omit [CompleteSpace E] in
theorem slowCurve_hasDerivAt {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) (t : ℝ) :
    HasDerivAt (S.slowCurve σ y₀) (S.reducedSlowField σ.1 (S.slowCurve σ y₀ t)) t :=
  (Classical.choose_spec (exists_isIntegralCurve (S.reducedSlowField_lip σ.2.1)
    (S.reducedSlowField_bdd σ.1) y₀)).2 t

omit [CompleteSpace E] in
theorem slowCurve_continuous {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    Continuous (S.slowCurve σ y₀) :=
  continuous_iff_continuousAt.2 fun t => (S.slowCurve_hasDerivAt σ y₀ t).continuousAt

omit [CompleteSpace E] in
/-- Two-sided flow group property `y_σ(y₀, a + b) = y_σ(y_σ(y₀, b), a)` for all `a, b ∈ ℝ`. -/
theorem slowCurve_add {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) (a b : ℝ) :
    S.slowCurve σ y₀ (a + b) = S.slowCurve σ (S.slowCurve σ y₀ b) a := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun u => S.slowCurve σ y₀ (u + b))
      (S.reducedSlowField σ.1 (S.slowCurve σ y₀ (s + b))) s := fun s => by
    have hg : HasDerivAt (fun u : ℝ => u + b) 1 s := by simpa using (hasDerivAt_id s).add_const b
    simpa [Function.comp_def] using (S.slowCurve_hasDerivAt σ y₀ (s + b)).scomp s hg
  have heq : (fun s => S.slowCurve σ y₀ (s + b)) = S.slowCurve σ (S.slowCurve σ y₀ b) :=
    ODE_solution_unique_univ (v := fun _ => S.reducedSlowField σ.1) (s := fun _ => Set.univ)
      (fun _ => (S.reducedSlowField_lip σ.2.1).lipschitzOnWith)
      (fun s => ⟨h1 s, Set.mem_univ _⟩)
      (fun s => ⟨S.slowCurve_hasDerivAt σ (S.slowCurve σ y₀ b) s, Set.mem_univ _⟩)
      (by rw [zero_add, S.slowCurve_zero])
  exact congrFun heq a

omit [CompleteSpace E] in
/-- Displacement bound along `slowCurve`: `‖y_σ(y₀, -u) - y₀‖ ≤ ε * M_g * u` for `u ≥ 0`. -/
theorem slowCurve_neg_sub_norm_le {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖S.slowCurve σ y₀ (-u) - y₀‖ ≤ S.eps * (S.Mg : ℝ) * u := by
  let γ : ℝ → Y := fun s => S.slowCurve σ y₀ (-s)
  have hγd : ∀ s, HasDerivAt γ (-S.reducedSlowField σ.1 (γ s)) s := fun s => by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
    simpa [γ, Function.comp_def] using (S.slowCurve_hasDerivAt σ y₀ (-s)).scomp s hneg
  have hbound : ∀ s ∈ Ico (0 : ℝ) u, ‖-S.reducedSlowField σ.1 (γ s)‖ ≤ S.eps * (S.Mg : ℝ) := by
    intro s _
    rw [norm_neg]
    exact S.reducedSlowField_bdd σ.1 (γ s)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := γ) (f' := fun s => -S.reducedSlowField σ.1 (γ s)) (s := Icc 0 u) (C := S.eps * (S.Mg : ℝ))
    (fun s _ => (hγd s).hasDerivWithinAt) (fun s _ => by rw [norm_neg]; exact S.reducedSlowField_bdd σ.1 (γ s))
    (convex_Icc 0 u) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
  have hdist : ‖u - 0‖ = u := by rw [sub_zero, Real.norm_of_nonneg hu]
  rw [hdist] at hmv
  simpa [γ, S.slowCurve_zero] using hmv

omit [CompleteSpace E] in
/-- Backward Grönwall dependence on the initial point `y₀`:
`‖y_σ(y₀, -u) - y_σ(y₀', -u)‖ ≤ ‖y₀ - y₀'‖ * exp (μ * u)` for `u ≥ 0`. -/
theorem slowCurve_neg_dist_base {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M)
    (y₀ y₀' : Y) {u : ℝ} (hu : 0 ≤ u) :
    ‖S.slowCurve σ y₀ (-u) - S.slowCurve σ y₀' (-u)‖ ≤
      ‖y₀ - y₀'‖ * Real.exp ((S.slowLipConst L : ℝ) * u) := by
  let fneg : Y → Y := fun y => -S.reducedSlowField σ.1 y
  have hlip : LipschitzWith (S.slowLipConst L) fneg := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h := (lipschitzWith_iff_dist_le_mul.mp (S.reducedSlowField_lip σ.2.1)) a b
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    change ‖-S.reducedSlowField σ.1 a - -S.reducedSlowField σ.1 b‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    exact h
  have h1 : ∀ s, HasDerivAt (fun t => S.slowCurve σ y₀ (-t)) (fneg (S.slowCurve σ y₀ (-s))) s := by
    intro s
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
    simpa [fneg, Function.comp_def] using (S.slowCurve_hasDerivAt σ y₀ (-s)).scomp s hneg
  have h2 : ∀ s, HasDerivAt (fun t => S.slowCurve σ y₀' (-t)) (fneg (S.slowCurve σ y₀' (-s))) s := by
    intro s
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
    simpa [fneg, Function.comp_def] using (S.slowCurve_hasDerivAt σ y₀' (-s)).scomp s hneg
  have hd := dist_le_of_isIntegralCurve hlip h1 h2 hu
  simpa [dist_eq_norm, S.slowCurve_zero] using hd

omit [CompleteSpace E] in
/-- Backward Grönwall dependence on the section `σ`. -/
theorem slowCurve_neg_dist_section {L M : ℝ≥0}
    (σ₁ σ₂ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) {u : ℝ} (hu : 0 ≤ u) :
    ‖S.slowCurve σ₁ y₀ (-u) - S.slowCurve σ₂ y₀ (-u)‖ ≤
      gronwallBound 0 (S.slowLipConst L : ℝ) (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u := by
  let fneg : Y → Y := fun y => -S.reducedSlowField σ₁.1 y
  have hlip : LipschitzWith (S.slowLipConst L) fneg := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h := (lipschitzWith_iff_dist_le_mul.mp (S.reducedSlowField_lip σ₁.2.1)) a b
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    change ‖-S.reducedSlowField σ₁.1 a - -S.reducedSlowField σ₁.1 b‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    exact h
  have h1 : ∀ s, HasDerivAt (fun t => S.slowCurve σ₁ y₀ (-t)) (fneg (S.slowCurve σ₁ y₀ (-s))) s := by
    intro s
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
    simpa [fneg, Function.comp_def] using (S.slowCurve_hasDerivAt σ₁ y₀ (-s)).scomp s hneg
  have h2 : ∀ s, HasDerivAt (fun t => S.slowCurve σ₂ y₀ (-t))
      (-S.reducedSlowField σ₂.1 (S.slowCurve σ₂ y₀ (-s))) s := by
    intro s
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
    simpa [Function.comp_def] using (S.slowCurve_hasDerivAt σ₂ y₀ (-s)).scomp s hneg
  have hc1 : ContinuousOn (fun t => S.slowCurve σ₁ y₀ (-t)) (Icc 0 u) :=
    ((S.slowCurve_continuous σ₁ y₀).comp continuous_neg).continuousOn
  have hc2 : ContinuousOn (fun t => S.slowCurve σ₂ y₀ (-t)) (Icc 0 u) :=
    ((S.slowCurve_continuous σ₂ y₀).comp continuous_neg).continuousOn
  have happrox : ∀ s ∈ Ico (0 : ℝ) u,
      dist (-S.reducedSlowField σ₂.1 (S.slowCurve σ₂ y₀ (-s)))
        (fneg (S.slowCurve σ₂ y₀ (-s))) ≤ S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ := by
    intro s _
    set y := S.slowCurve σ₂ y₀ (-s)
    rw [dist_eq_norm]
    simp only [fneg, reducedSlowField, neg_sub_neg, ← smul_sub, norm_smul,
      Real.norm_of_nonneg S.eps_nonneg]
    have hg := (lipschitzWith_iff_dist_le_mul.mp S.g_lip) (y, σ₁.1 y) (y, σ₂.1 y)
    simp only [dist_eq_norm] at hg
    have hprod : ‖(y, σ₁.1 y) - (y, σ₂.1 y)‖ ≤ dist σ₁ σ₂ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_le_iff, dist_nonneg, true_and]
      calc ‖σ₁.1 y - σ₂.1 y‖ = dist (σ₁.1 y) (σ₂.1 y) := (dist_eq_norm _ _).symm
        _ ≤ dist σ₁.1 σ₂.1 := BoundedContinuousFunction.dist_coe_le_dist y
        _ = dist σ₁ σ₂ := rfl
    calc S.eps * ‖S.g (y, σ₁.1 y) - S.g (y, σ₂.1 y)‖
        ≤ S.eps * ((S.Lg : ℝ) * ‖(y, σ₁.1 y) - (y, σ₂.1 y)‖) :=
          mul_le_mul_of_nonneg_left hg S.eps_nonneg
      _ ≤ S.eps * ((S.Lg : ℝ) * dist σ₁ σ₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod S.Lg.coe_nonneg) S.eps_nonneg
      _ = S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ := by ring
  have hd := dist_le_of_approx_trajectories_ODE (v := fun _ => fneg) (K := S.slowLipConst L)
    (a := 0) (b := u) (δ := 0) (εf := 0) (εg := S.eps * (S.Lg : ℝ) * dist σ₁ σ₂)
    (fun _ => hlip) hc1 (fun s _ => (h1 s).hasDerivWithinAt)
    (fun s _ => by simp)
    hc2 (fun s _ => (h2 s).hasDerivWithinAt) happrox
    (by simp [S.slowCurve_zero]) u ⟨hu, le_rfl⟩
  simpa [dist_eq_norm, zero_add] using hd

/-! ### The Lyapunov–Perron integral operator -/

/-- Integrand of the Lyapunov–Perron operator:
`u ↦ exp(-λ u) • (λ • h₀(y_σ(y₀, -u)) + ε • r(y_σ(y₀, -u), σ(y_σ(y₀, -u))))`. -/
noncomputable def lpIntegrand {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M)
    (y₀ : Y) (u : ℝ) : E :=
  Real.exp (-(S.lam * u)) •
    (S.lam • S.h₀ (S.slowCurve σ y₀ (-u)) +
      S.eps • S.r (S.slowCurve σ y₀ (-u), σ.1 (S.slowCurve σ y₀ (-u))))

omit [CompleteSpace E] in
theorem lpIntegrand_continuous {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    Continuous (S.lpIntegrand σ y₀) := by
  unfold lpIntegrand
  have hcurv : Continuous (fun u : ℝ => S.slowCurve σ y₀ (-u)) :=
    (S.slowCurve_continuous σ y₀).comp continuous_neg
  have h1 : Continuous (fun u : ℝ => S.lam • S.h₀ (S.slowCurve σ y₀ (-u))) :=
    continuous_const.smul (S.h₀_lip.continuous.comp hcurv)
  have h2 : Continuous (fun u : ℝ =>
      S.eps • S.r (S.slowCurve σ y₀ (-u), σ.1 (S.slowCurve σ y₀ (-u)))) :=
    continuous_const.smul (S.r_lip.continuous.comp (hcurv.prodMk (σ.1.continuous.comp hcurv)))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul (h1.add h2)

omit [CompleteSpace E] in
theorem lpIntegrand_norm_le {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M)
    (y₀ : Y) (u : ℝ) :
    ‖S.lpIntegrand σ y₀ u‖ ≤
      (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u)) := by
  unfold lpIntegrand
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg S.lam_pos.le]
    exact mul_le_mul_of_nonneg_left (S.h₀_bdd _) S.lam_pos.le
  · rw [norm_smul, Real.norm_of_nonneg S.eps_nonneg]
    exact mul_le_mul_of_nonneg_left (S.r_bdd _) S.eps_nonneg

omit [CompleteSpace E] in
theorem lpIntegrand_integrableOn {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    IntegrableOn (S.lpIntegrand σ y₀) (Ioi (0 : ℝ)) volume := by
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
  have hdom : IntegrableOn (fun u : ℝ =>
      (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume :=
    hexp.const_mul _
  exact hdom.mono' (S.lpIntegrand_continuous σ y₀).aestronglyMeasurable
    (Eventually.of_forall fun u => S.lpIntegrand_norm_le σ y₀ u)

/-- The **Lyapunov–Perron integral operator** acting on a bounded `L`-Lipschitz section `σ`. -/
noncomputable def lpApply {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) : E :=
  ∫ u in Ioi (0 : ℝ), S.lpIntegrand σ y₀ u

/-- Elementary integral `∫_{u > 0} exp(-a * u) du = a⁻¹` for `a > 0`. -/
private theorem integral_exp_neg_mul_Ioi_pos {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  simp only [mul_zero, Real.exp_zero, div_eq_mul_inv] at h
  simpa [neg_mul] using h

/-- Elementary integral `∫_{u > 0} u * exp(-a * u) du = a⁻¹ ^ 2` for `a > 0`. -/
private theorem integral_mul_exp_neg_mul_Ioi_pos {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-(a * u)) = (a ^ 2)⁻¹ := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(x / a + 1 / a ^ 2) * Real.exp (-(a * x)))
        (u * Real.exp (-(a * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x / a + 1 / a ^ 2)) (-(1 / a)) u := by
      have hx : HasDerivAt (fun x : ℝ => x / a) (1 / a) u := (hasDerivAt_id u).div_const a
      exact (hx.add_const (1 / a ^ 2)).fun_neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x)))
        (Real.exp (-(a * u)) * (-a)) u := by
      have ha' : HasDerivAt (fun x : ℝ => -(a * x)) (-a) u := by
        simpa using ((hasDerivAt_id u).const_mul a).fun_neg
      simpa using ha'.exp
    have hprod := h1.mul h2
    have hval : -(1 / a) * Real.exp (-(a * u)) +
        -(u / a + 1 / a ^ 2) * (Real.exp (-(a * u)) * (-a)) = u * Real.exp (-(a * u)) := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
      ring
    rwa [hval] at hprod
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-(a * u))) (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ => (2 / a) * Real.exp (-((a / 2) * u))) (Ioi (0 : ℝ)) volume := by
      have hexp : IntegrableOn (fun u : ℝ => Real.exp (-((a / 2) * u))) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ha)) 0
      exact hexp.const_mul _
    refine hdom.mono' (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-(a * u))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_of_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le)]
    have h1 : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by
      linarith [Real.add_one_le_exp ((a / 2) * u)]
    have h2 : u ≤ (2 / a) * Real.exp ((a / 2) * u) := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le)
      have hsimp : 2 / a * (a / 2 * u) = u := by field_simp
      rwa [hsimp] at hmul
    calc u * Real.exp (-(a * u))
        ≤ ((2 / a) * Real.exp ((a / 2) * u)) * Real.exp (-(a * u)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-((a / 2) * u)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hlim : Tendsto (fun x : ℝ => -(x / a + 1 / a ^ 2) * Real.exp (-(a * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(a * x))) atTop (𝓝 0) := by
      have hrew : (fun x : ℝ => x * Real.exp (-(a * x))) =
          fun x : ℝ => (1 / a) * ((a * x) * Real.exp (-(a * x))) := by
        funext x; field_simp [ha.ne']
      rw [hrew]
      have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have hxe : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using tendsto_const_nhds.mul (hxe.comp hscale)
    have h2 : Tendsto (fun x : ℝ => Real.exp (-(a * x))) atTop (𝓝 0) := by
      have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    have hrew : (fun x : ℝ => -(x / a + 1 / a ^ 2) * Real.exp (-(a * x))) =
        fun x : ℝ => -(1 / a) * (x * Real.exp (-(a * x))) - (1 / a ^ 2) * Real.exp (-(a * x)) := by
      funext x; ring
    rw [hrew]
    have ht1 : Tendsto (fun x : ℝ => -(1 / a) * (x * Real.exp (-(a * x)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(1 / a))).mul h1
    have ht2 : Tendsto (fun x : ℝ => (1 / a ^ 2) * Real.exp (-(a * x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / a ^ 2)).mul h2
    simpa using ht1.sub ht2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [zero_div, zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg,
    one_div] at hftc
  exact hftc

omit [CompleteSpace E] in
/-- Norm bound on `lpApply`: `‖(𝒯 σ)(y₀)‖ ≤ M₀ + (ε / λ) * M_r`. -/
theorem lpApply_norm_le {L M : ℝ≥0} (σ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    ‖S.lpApply σ y₀‖ ≤ (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) := by
  unfold lpApply
  have h1 : ‖∫ u in Ioi (0 : ℝ), S.lpIntegrand σ y₀ u‖ ≤
      ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ y₀ u‖ :=
    norm_integral_le_integral_norm _
  have hdom : IntegrableOn (fun u : ℝ =>
      (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
    have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
    exact hexp.const_mul _
  have h2 : ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ y₀ u‖ ≤
      ∫ u in Ioi (0 : ℝ), (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u)) :=
    integral_mono (S.lpIntegrand_integrableOn σ y₀).norm hdom (fun u => S.lpIntegrand_norm_le σ y₀ u)
  rw [integral_const_mul, integral_exp_neg_mul_Ioi_pos S.lam_pos] at h2
  have heq : (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * S.lam⁻¹ =
      (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) := by
    field_simp [S.lam_pos.ne']
  linarith [h1.trans h2]

omit [CompleteSpace E] in
/-- **Lipschitz estimate for `lpApply`** under the spectral gap `μ = slowLipConst L < λ`. -/
theorem lpApply_lipschitz {L M : ℝ≥0} (hgap : (S.slowLipConst L : ℝ) < S.lam)
    (σ : LipSection (Y := Y) (E := E) L M) (y₀ y₀' : Y) :
    ‖S.lpApply σ y₀ - S.lpApply σ y₀'‖ ≤
      ((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
        (S.lam - (S.slowLipConst L : ℝ))) * ‖y₀ - y₀'‖ := by
  unfold lpApply
  rw [← integral_sub (S.lpIntegrand_integrableOn σ y₀) (S.lpIntegrand_integrableOn σ y₀')]
  set μ : ℝ := (S.slowLipConst L : ℝ)
  set K : ℝ := S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)
  have hKnn : 0 ≤ K := add_nonneg (mul_nonneg S.lam_pos.le S.L₀.coe_nonneg)
    (mul_nonneg (mul_nonneg S.eps_nonneg S.Lr.coe_nonneg) (max (1 : ℝ≥0) L).coe_nonneg)
  have hdiff_le : ∀ u ∈ Ioi (0 : ℝ),
      ‖S.lpIntegrand σ y₀ u - S.lpIntegrand σ y₀' u‖ ≤
        (K * ‖y₀ - y₀'‖) * Real.exp (-((S.lam - μ) * u)) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    unfold lpIntegrand
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    set y₁ := S.slowCurve σ y₀ (-u)
    set y₂ := S.slowCurve σ y₀' (-u)
    have hsplit : (S.lam • S.h₀ y₁ + S.eps • S.r (y₁, σ.1 y₁)) -
        (S.lam • S.h₀ y₂ + S.eps • S.r (y₂, σ.1 y₂)) =
        S.lam • (S.h₀ y₁ - S.h₀ y₂) + S.eps • (S.r (y₁, σ.1 y₁) - S.r (y₂, σ.1 y₂)) := by
      simp [smul_sub]; abel
    rw [hsplit]
    have hnorm_sum : ‖S.lam • (S.h₀ y₁ - S.h₀ y₂) +
        S.eps • (S.r (y₁, σ.1 y₁) - S.r (y₂, σ.1 y₂))‖ ≤ K * ‖y₁ - y₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg S.lam_pos.le,
        Real.norm_of_nonneg S.eps_nonneg]
      have hh := (lipschitzWith_iff_dist_le_mul.mp S.h₀_lip) y₁ y₂
      have hr := (lipschitzWith_iff_dist_le_mul.mp S.r_lip) (y₁, σ.1 y₁) (y₂, σ.1 y₂)
      simp only [dist_eq_norm] at hh hr
      have hprod : ‖(y₁, σ.1 y₁) - (y₂, σ.1 y₂)‖ ≤ (max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖ := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, NNReal.coe_one, max_le_iff]
        constructor
        · calc ‖y₁ - y₂‖ = 1 * ‖y₁ - y₂‖ := (one_mul _).symm
            _ ≤ max 1 (L : ℝ) * ‖y₁ - y₂‖ :=
                mul_le_mul_of_nonneg_right (le_max_left 1 (L : ℝ)) (norm_nonneg _)
        · have hs := (lipschitzWith_iff_dist_le_mul.mp σ.2.1) y₁ y₂
          simp only [dist_eq_norm] at hs
          exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L : ℝ)) (norm_nonneg _))
      have h1 : S.lam * ‖S.h₀ y₁ - S.h₀ y₂‖ ≤ S.lam * ((S.L₀ : ℝ) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left hh S.lam_pos.le
      have h2 : S.eps * ‖S.r (y₁, σ.1 y₁) - S.r (y₂, σ.1 y₂)‖ ≤
          S.eps * ((S.Lr : ℝ) * ((max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖)) :=
        mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hprod S.Lr.coe_nonneg))
          S.eps_nonneg
      dsimp only [K]
      linarith
    have hbase := S.slowCurve_neg_dist_base σ y₀ y₀' hu0
    calc Real.exp (-(S.lam * u)) * ‖S.lam • (S.h₀ y₁ - S.h₀ y₂) +
            S.eps • (S.r (y₁, σ.1 y₁) - S.r (y₂, σ.1 y₂))‖
        ≤ Real.exp (-(S.lam * u)) * (K * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le
      _ ≤ Real.exp (-(S.lam * u)) * (K * (‖y₀ - y₀'‖ * Real.exp (μ * u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase hKnn) (Real.exp_pos _).le
      _ = (K * ‖y₀ - y₀'‖) * (Real.exp (-(S.lam * u)) * Real.exp (μ * u)) := by ring
      _ = (K * ‖y₀ - y₀'‖) * Real.exp (-((S.lam - μ) * u)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hdom : IntegrableOn (fun u : ℝ =>
      (K * ‖y₀ - y₀'‖) * Real.exp (-((S.lam - μ) * u))) (Ioi (0 : ℝ)) volume := by
    have hexp : IntegrableOn (fun u : ℝ => Real.exp (-((S.lam - μ) * u))) (Ioi (0 : ℝ)) volume := by
      have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hgap)) 0
      convert h using 1; funext u; congr 1; ring
    exact hexp.const_mul _
  have h1 : ‖∫ u in Ioi (0 : ℝ), (S.lpIntegrand σ y₀ u - S.lpIntegrand σ y₀' u)‖ ≤
      ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ y₀ u - S.lpIntegrand σ y₀' u‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ y₀ u - S.lpIntegrand σ y₀' u‖ ≤
      ∫ u in Ioi (0 : ℝ), (K * ‖y₀ - y₀'‖) * Real.exp (-((S.lam - μ) * u)) :=
    integral_mono_ae ((S.lpIntegrand_integrableOn σ y₀).sub (S.lpIntegrand_integrableOn σ y₀')).norm
      hdom (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hdiff_le u hu)
  rw [integral_const_mul, integral_exp_neg_mul_Ioi_pos (sub_pos.mpr hgap)] at h2
  calc ‖∫ u in Ioi (0 : ℝ), (S.lpIntegrand σ y₀ u - S.lpIntegrand σ y₀' u)‖
      ≤ (K * ‖y₀ - y₀'‖) * (S.lam - μ)⁻¹ := h1.trans h2
    _ = (K / (S.lam - μ)) * ‖y₀ - y₀'‖ := by ring

omit [CompleteSpace E] in
/-- **Contraction estimate for `lpApply` in the sup-norm** under the spectral gap `μ < λ`. -/
theorem lpApply_dist_section {L M : ℝ≥0} (hgap : (S.slowLipConst L : ℝ) < S.lam)
    (σ₁ σ₂ : LipSection (Y := Y) (E := E) L M) (y₀ : Y) :
    ‖S.lpApply σ₁ y₀ - S.lpApply σ₂ y₀‖ ≤
      (((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
          (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ)))) +
        S.eps * (S.Lr : ℝ) / S.lam) * dist σ₁ σ₂ := by
  unfold lpApply
  rw [← integral_sub (S.lpIntegrand_integrableOn σ₁ y₀) (S.lpIntegrand_integrableOn σ₂ y₀)]
  set μ : ℝ := (S.slowLipConst L : ℝ)
  set K : ℝ := S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)
  have hKnn : 0 ≤ K := add_nonneg (mul_nonneg S.lam_pos.le S.L₀.coe_nonneg)
    (mul_nonneg (mul_nonneg S.eps_nonneg S.Lr.coe_nonneg) (max (1 : ℝ≥0) L).coe_nonneg)
  have hgb_int : ∫ u in Ioi (0 : ℝ),
      Real.exp (-(S.lam * u)) * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u =
      (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) / (S.lam * (S.lam - μ)) := by
    by_cases hμ0 : μ = 0
    · simp only [gronwallBound, hμ0, ite_true, zero_add, sub_zero]
      have hrew : (fun u : ℝ => Real.exp (-(S.lam * u)) * (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ * u)) =
          fun u : ℝ => (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) * (u * Real.exp (-(S.lam * u))) := by
        funext u; ring
      rw [hrew, integral_const_mul, integral_mul_exp_neg_mul_Ioi_pos S.lam_pos]
      field_simp [S.lam_pos.ne']
    · have hμpos : 0 < μ := lt_of_le_of_ne (S.slowLipConst L).coe_nonneg (Ne.symm hμ0)
      have hrew : (fun u : ℝ => Real.exp (-(S.lam * u)) *
          gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) =
          fun u : ℝ => (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ / μ) *
            (Real.exp (-((S.lam - μ) * u)) - Real.exp (-(S.lam * u))) := by
        funext u
        simp only [gronwallBound, hμ0, ite_false, zero_mul, zero_add]
        have he : Real.exp (-(S.lam * u)) * Real.exp (μ * u) = Real.exp (-((S.lam - μ) * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hμne : μ ≠ 0 := hμpos.ne'
        field_simp
        rw [mul_comm u μ, mul_comm u (S.lam - μ), ← he]
        ring
      rw [hrew, integral_const_mul]
      have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-((S.lam - μ) * u))) (Ioi (0 : ℝ)) volume := by
        have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hgap)) 0
        convert h using 1; funext u; congr 1; ring
      have hi2 : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
      rw [integral_sub hi1 hi2, integral_exp_neg_mul_Ioi_pos (sub_pos.mpr hgap),
        integral_exp_neg_mul_Ioi_pos S.lam_pos]
      have hlam_ne : S.lam ≠ 0 := S.lam_pos.ne'
      have hsub_ne : S.lam - μ ≠ 0 := (sub_pos.mpr hgap).ne'
      have hμne : μ ≠ 0 := hμpos.ne'
      field_simp
      ring
  have hgb_integrable : IntegrableOn (fun u : ℝ =>
      Real.exp (-(S.lam * u)) * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u)
      (Ioi (0 : ℝ)) volume := by
    by_cases hμ0 : μ = 0
    · simp only [gronwallBound, hμ0, ite_true, zero_add]
      have hdom : IntegrableOn (fun u : ℝ =>
          (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) * ((2 / S.lam) * Real.exp (-((S.lam / 2) * u))))
          (Ioi (0 : ℝ)) volume := by
        have hexp : IntegrableOn (fun u : ℝ => Real.exp (-((S.lam / 2) * u))) (Ioi (0 : ℝ)) volume := by
          simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos S.lam_pos)) 0
        exact (hexp.const_mul _).const_mul _
      refine hdom.mono' (by fun_prop : Continuous fun u : ℝ =>
        Real.exp (-(S.lam * u)) * (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ * u)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hc : 0 ≤ S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ :=
        mul_nonneg (mul_nonneg S.eps_nonneg S.Lg.coe_nonneg) dist_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hc hu0.le))]
      have h1 : (S.lam / 2) * u ≤ Real.exp ((S.lam / 2) * u) := by
        linarith [Real.add_one_le_exp ((S.lam / 2) * u)]
      have h2 : u ≤ (2 / S.lam) * Real.exp ((S.lam / 2) * u) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.lam_pos.le)
        have hsimp : 2 / S.lam * (S.lam / 2 * u) = u := by field_simp [S.lam_pos.ne']
        rwa [hsimp] at hmul
      have h3 : u * Real.exp (-(S.lam * u)) ≤ (2 / S.lam) * Real.exp (-((S.lam / 2) * u)) := by
        calc u * Real.exp (-(S.lam * u))
            ≤ ((2 / S.lam) * Real.exp ((S.lam / 2) * u)) * Real.exp (-(S.lam * u)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (2 / S.lam) * Real.exp (-((S.lam / 2) * u)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc Real.exp (-(S.lam * u)) * (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ * u)
          = (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) * (u * Real.exp (-(S.lam * u))) := by ring
        _ ≤ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) * ((2 / S.lam) * Real.exp (-((S.lam / 2) * u))) :=
            mul_le_mul_of_nonneg_left h3 hc
    · have hμpos : 0 < μ := lt_of_le_of_ne (S.slowLipConst L).coe_nonneg (Ne.symm hμ0)
      have hrew : (fun u : ℝ => Real.exp (-(S.lam * u)) *
          gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) =
          fun u : ℝ => (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ / μ) *
            (Real.exp (-((S.lam - μ) * u)) - Real.exp (-(S.lam * u))) := by
        funext u
        simp only [gronwallBound, hμ0, ite_false, zero_mul, zero_add]
        have he : Real.exp (-(S.lam * u)) * Real.exp (μ * u) = Real.exp (-((S.lam - μ) * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hμne : μ ≠ 0 := hμpos.ne'
        field_simp
        rw [mul_comm u μ, mul_comm u (S.lam - μ), ← he]
        ring
      rw [hrew]
      have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-((S.lam - μ) * u))) (Ioi (0 : ℝ)) volume := by
        have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hgap)) 0
        convert h using 1; funext u; congr 1; ring
      have hi2 : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
      exact (hi1.sub hi2).const_mul _
  have hdiff_le : ∀ u ∈ Ioi (0 : ℝ),
      ‖S.lpIntegrand σ₁ y₀ u - S.lpIntegrand σ₂ y₀ u‖ ≤
        K * (Real.exp (-(S.lam * u)) *
          gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) +
        (S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) * Real.exp (-(S.lam * u)) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    unfold lpIntegrand
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    set y₁ := S.slowCurve σ₁ y₀ (-u)
    set y₂ := S.slowCurve σ₂ y₀ (-u)
    have hsplit : (S.lam • S.h₀ y₁ + S.eps • S.r (y₁, σ₁.1 y₁)) -
        (S.lam • S.h₀ y₂ + S.eps • S.r (y₂, σ₂.1 y₂)) =
        S.lam • (S.h₀ y₁ - S.h₀ y₂) + S.eps • (S.r (y₁, σ₁.1 y₁) - S.r (y₂, σ₂.1 y₂)) := by
      simp [smul_sub]; abel
    rw [hsplit]
    have hnorm_sum : ‖S.lam • (S.h₀ y₁ - S.h₀ y₂) +
        S.eps • (S.r (y₁, σ₁.1 y₁) - S.r (y₂, σ₂.1 y₂))‖ ≤
        K * ‖y₁ - y₂‖ + S.eps * (S.Lr : ℝ) * dist σ₁ σ₂ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg S.lam_pos.le,
        Real.norm_of_nonneg S.eps_nonneg]
      have hh := (lipschitzWith_iff_dist_le_mul.mp S.h₀_lip) y₁ y₂
      have hr := (lipschitzWith_iff_dist_le_mul.mp S.r_lip) (y₁, σ₁.1 y₁) (y₂, σ₂.1 y₂)
      simp only [dist_eq_norm] at hh hr
      have hprod : ‖(y₁, σ₁.1 y₁) - (y₂, σ₂.1 y₂)‖ ≤
          (max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖ + dist σ₁ σ₂ := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, NNReal.coe_one, max_le_iff]
        constructor
        · have h1 : ‖y₁ - y₂‖ ≤ max 1 (L : ℝ) * ‖y₁ - y₂‖ := by
            calc ‖y₁ - y₂‖ = 1 * ‖y₁ - y₂‖ := (one_mul _).symm
              _ ≤ max 1 (L : ℝ) * ‖y₁ - y₂‖ :=
                  mul_le_mul_of_nonneg_right (le_max_left 1 (L : ℝ)) (norm_nonneg _)
          linarith [dist_nonneg (x := σ₁) (y := σ₂)]
        · have htri : ‖σ₁.1 y₁ - σ₂.1 y₂‖ ≤ ‖σ₁.1 y₁ - σ₁.1 y₂‖ + ‖σ₁.1 y₂ - σ₂.1 y₂‖ := by
            simpa [dist_eq_norm] using dist_triangle (σ₁.1 y₁) (σ₁.1 y₂) (σ₂.1 y₂)
          have hlip1 := (lipschitzWith_iff_dist_le_mul.mp σ₁.2.1) y₁ y₂
          simp only [dist_eq_norm] at hlip1
          have hsup : ‖σ₁.1 y₂ - σ₂.1 y₂‖ ≤ dist σ₁ σ₂ := by
            calc ‖σ₁.1 y₂ - σ₂.1 y₂‖ = dist (σ₁.1 y₂) (σ₂.1 y₂) := (dist_eq_norm _ _).symm
              _ ≤ dist σ₁.1 σ₂.1 := BoundedContinuousFunction.dist_coe_le_dist y₂
              _ = dist σ₁ σ₂ := rfl
          have hLle : (L : ℝ) * ‖y₁ - y₂‖ ≤ max 1 (L : ℝ) * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 (L : ℝ)) (norm_nonneg _)
          linarith
      have h1 : S.lam * ‖S.h₀ y₁ - S.h₀ y₂‖ ≤ S.lam * ((S.L₀ : ℝ) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left hh S.lam_pos.le
      have h2 : S.eps * ‖S.r (y₁, σ₁.1 y₁) - S.r (y₂, σ₂.1 y₂)‖ ≤
          S.eps * ((S.Lr : ℝ) * ((max (1 : ℝ≥0) L : ℝ) * ‖y₁ - y₂‖ + dist σ₁ σ₂)) :=
        mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hprod S.Lr.coe_nonneg))
          S.eps_nonneg
      dsimp only [K]
      linarith
    have hsec := S.slowCurve_neg_dist_section σ₁ σ₂ y₀ hu0
    calc Real.exp (-(S.lam * u)) * ‖S.lam • (S.h₀ y₁ - S.h₀ y₂) +
            S.eps • (S.r (y₁, σ₁.1 y₁) - S.r (y₂, σ₂.1 y₂))‖
        ≤ Real.exp (-(S.lam * u)) * (K * ‖y₁ - y₂‖ + S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le
      _ ≤ Real.exp (-(S.lam * u)) * (K * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u +
            S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_left hsec hKnn) _) (Real.exp_pos _).le
      _ = K * (Real.exp (-(S.lam * u)) *
            gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) +
          (S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) * Real.exp (-(S.lam * u)) := by ring
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
  have hdom : IntegrableOn (fun u : ℝ =>
      K * (Real.exp (-(S.lam * u)) * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) +
      (S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) * Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume :=
    (hgb_integrable.const_mul K).add (hexp_int.const_mul _)
  have h1 : ‖∫ u in Ioi (0 : ℝ), (S.lpIntegrand σ₁ y₀ u - S.lpIntegrand σ₂ y₀ u)‖ ≤
      ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ₁ y₀ u - S.lpIntegrand σ₂ y₀ u‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand σ₁ y₀ u - S.lpIntegrand σ₂ y₀ u‖ ≤
      ∫ u in Ioi (0 : ℝ),
        (K * (Real.exp (-(S.lam * u)) * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) +
        (S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) * Real.exp (-(S.lam * u))) :=
    integral_mono_ae ((S.lpIntegrand_integrableOn σ₁ y₀).sub (S.lpIntegrand_integrableOn σ₂ y₀)).norm
      hdom (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hdiff_le u hu)
  have h2' : ∫ u in Ioi (0 : ℝ),
        (K * (Real.exp (-(S.lam * u)) * gronwallBound 0 μ (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂) u) +
        (S.eps * (S.Lr : ℝ) * dist σ₁ σ₂) * Real.exp (-(S.lam * u))) =
      K * (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ / (S.lam * (S.lam - μ))) +
        S.eps * (S.Lr : ℝ) * dist σ₁ σ₂ * S.lam⁻¹ := by
    rw [integral_add (hgb_integrable.const_mul K) (hexp_int.const_mul _),
      integral_const_mul, integral_const_mul, hgb_int, integral_exp_neg_mul_Ioi_pos S.lam_pos]
  rw [h2'] at h2
  calc ‖∫ u in Ioi (0 : ℝ), (S.lpIntegrand σ₁ y₀ u - S.lpIntegrand σ₂ y₀ u)‖
      ≤ K * (S.eps * (S.Lg : ℝ) * dist σ₁ σ₂ / (S.lam * (S.lam - μ))) +
          S.eps * (S.Lr : ℝ) * dist σ₁ σ₂ * S.lam⁻¹ := h1.trans h2
    _ = (K * (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - μ)) + S.eps * (S.Lr : ℝ) / S.lam) *
          dist σ₁ σ₂ := by ring

/-- The Lyapunov–Perron operator as a self-map on `LipSection L M`, under the explicit
spectral-gap and invariance inequalities. -/
noncomputable def lyapunovPerronOp {L M : ℝ≥0}
    (hgap : (S.slowLipConst L : ℝ) < S.lam)
    (hM : (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) ≤ M)
    (hL : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
      (S.lam - (S.slowLipConst L : ℝ)) ≤ L) :
    LipSection (Y := Y) (E := E) L M → LipSection (Y := Y) (E := E) L M := fun σ =>
  let hlip : LipschitzWith L (S.lpApply σ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    simp only [dist_eq_norm]
    exact (S.lpApply_lipschitz hgap σ y₁ y₂).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  let f : Y →ᵇ E := mkBCFOfNormBound ⟨S.lpApply σ, hlip.continuous⟩ (M : ℝ)
    (fun y => (S.lpApply_norm_le σ y).trans hM)
  ⟨f, hlip, fun y => (S.lpApply_norm_le σ y).trans hM⟩

/-- **The Lyapunov–Perron operator is a strict contraction** on `LipSection L M`. -/
theorem lyapunovPerron_contracting {L M q : ℝ≥0}
    (hgap : (S.slowLipConst L : ℝ) < S.lam)
    (hM : (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) ≤ M)
    (hL : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
      (S.lam - (S.slowLipConst L : ℝ)) ≤ L)
    (hq_lt : q < 1)
    (hq : ((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
        (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ)))) +
      S.eps * (S.Lr : ℝ) / S.lam ≤ q) :
    ContractingWith q (S.lyapunovPerronOp hgap hM hL) := by
  refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun σ₁ σ₂ => ?_⟩
  change dist ((S.lyapunovPerronOp hgap hM hL σ₁).1) ((S.lyapunovPerronOp hgap hM hL σ₂).1) ≤
    (q : ℝ) * dist σ₁ σ₂
  rw [BoundedContinuousFunction.dist_le (mul_nonneg q.coe_nonneg dist_nonneg)]
  intro y
  have h1 : dist ((S.lyapunovPerronOp hgap hM hL σ₁).1 y)
      ((S.lyapunovPerronOp hgap hM hL σ₂).1 y) = ‖S.lpApply σ₁ y - S.lpApply σ₂ y‖ := by
    simp [lyapunovPerronOp, mkBCFOfNormBound, dist_eq_norm]
  rw [h1]
  exact (S.lpApply_dist_section hgap σ₁ σ₂ y).trans (mul_le_mul_of_nonneg_right hq dist_nonneg)

/-- **Fenichel Invariant Slow Manifold Existence & Uniqueness.**
Under the explicit spectral-gap and contraction inequalities, there exists a unique bounded
`L`-Lipschitz section `h_ε : LipSection L M` fixed by the Lyapunov–Perron operator. -/
theorem exists_unique_slowManifold {L M q : ℝ≥0}
    (hgap : (S.slowLipConst L : ℝ) < S.lam)
    (hM : (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) ≤ M)
    (hL : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
      (S.lam - (S.slowLipConst L : ℝ)) ≤ L)
    (hq_lt : q < 1)
    (hq : ((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
        (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ)))) +
      S.eps * (S.Lr : ℝ) / S.lam ≤ q) :
    ∃! hε : LipSection (Y := Y) (E := E) L M, S.lyapunovPerronOp hgap hM hL hε = hε := by
  have hcontr := S.lyapunovPerron_contracting hgap hM hL hq_lt hq
  have hM0_le : (S.M₀ : ℝ) ≤ M := by
    have hnn : 0 ≤ (S.eps / S.lam) * (S.Mr : ℝ) :=
      mul_nonneg (div_nonneg S.eps_nonneg S.lam_pos.le) S.Mr.coe_nonneg
    linarith
  have hL0 : S.L₀ ≤ L := by
    have hnn : 0 ≤ S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ) :=
      mul_nonneg (mul_nonneg S.eps_nonneg S.Lr.coe_nonneg) (max (1 : ℝ≥0) L).coe_nonneg
    have hden : S.lam - (S.slowLipConst L : ℝ) ≤ S.lam := by
      linarith [(S.slowLipConst L).coe_nonneg]
    have hle : (S.L₀ : ℝ) ≤ (S.lam * (S.L₀ : ℝ) +
        S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) / (S.lam - (S.slowLipConst L : ℝ)) := by
      rw [le_div_iff₀ (sub_pos.mpr hgap)]
      have : (S.L₀ : ℝ) * (S.lam - (S.slowLipConst L : ℝ)) ≤ (S.L₀ : ℝ) * S.lam :=
        mul_le_mul_of_nonneg_left hden S.L₀.coe_nonneg
      linarith
    exact_mod_cast hle.trans hL
  let h0 : LipSection (Y := Y) (E := E) L M :=
    ⟨mkBCFOfNormBound ⟨S.h₀, S.h₀_lip.continuous⟩ (M : ℝ) (fun y => (S.h₀_bdd y).trans hM0_le),
     S.h₀_lip.weaken hL0,
     fun y => (S.h₀_bdd y).trans hM0_le⟩
  have : Nonempty (LipSection (Y := Y) (E := E) L M) := ⟨h0⟩
  obtain ⟨hε, hfix, _, _⟩ := hcontr.exists_fixedPoint h0 (edist_ne_top _ _)
  refine ⟨hε, hfix, fun h' hh' => ?_⟩
  exact (hcontr.fixedPoint_unique hh').trans (hcontr.fixedPoint_unique hfix).symm

/-- **Exact `O(ε)` closeness of the Fenichel slow manifold to the critical manifold `h₀`.**
For any fixed point `h_ε` of the Lyapunov–Perron operator,
`‖h_ε(y₀) - h₀(y₀)‖ ≤ (ε / λ) * (L₀ * M_g + M_r)` for every `y₀ ∈ Y`. -/
theorem slowManifold_dist_critical {L M : ℝ≥0}
    {hε : LipSection (Y := Y) (E := E) L M}
    (hfix : ∀ y, hε.1 y = S.lpApply hε y) (y₀ : Y) :
    ‖hε.1 y₀ - S.h₀ y₀‖ ≤ (S.eps / S.lam) * ((S.L₀ : ℝ) * (S.Mg : ℝ) + (S.Mr : ℝ)) := by
  rw [hfix y₀]
  unfold lpApply
  have hconst : S.h₀ y₀ = ∫ u in Ioi (0 : ℝ), Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀) := by
    have hrew : (fun u : ℝ => Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀)) =
        fun u : ℝ => (Real.exp (-(S.lam * u)) * S.lam) • S.h₀ y₀ := by
      funext u; rw [smul_smul]
    rw [hrew, integral_smul_const, integral_mul_const, integral_exp_neg_mul_Ioi_pos S.lam_pos,
      inv_mul_cancel₀ S.lam_pos.ne', one_smul]
  have hconst_int : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀))
      (Ioi (0 : ℝ)) volume := by
    have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
    exact hexp.smul_const _
  rw [hconst, ← integral_sub (S.lpIntegrand_integrableOn hε y₀) hconst_int]
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖S.lpIntegrand hε y₀ u - Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀)‖ ≤
        (S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (u * Real.exp (-(S.lam * u))) +
        (S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u)) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    unfold lpIntegrand
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    set y := S.slowCurve hε y₀ (-u)
    have hsplit : (S.lam • S.h₀ y + S.eps • S.r (y, hε.1 y)) - S.lam • S.h₀ y₀ =
        S.lam • (S.h₀ y - S.h₀ y₀) + S.eps • S.r (y, hε.1 y) := by
      simp [smul_sub]; abel
    rw [hsplit]
    have h1 : ‖S.lam • (S.h₀ y - S.h₀ y₀) + S.eps • S.r (y, hε.1 y)‖ ≤
        S.lam * (S.L₀ : ℝ) * (S.eps * (S.Mg : ℝ) * u) + S.eps * (S.Mr : ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg S.lam_pos.le]
        have hh := (lipschitzWith_iff_dist_le_mul.mp S.h₀_lip) y y₀
        simp only [dist_eq_norm] at hh
        have hdisp := S.slowCurve_neg_sub_norm_le hε y₀ hu0
        calc S.lam * ‖S.h₀ y - S.h₀ y₀‖
            ≤ S.lam * ((S.L₀ : ℝ) * ‖y - y₀‖) := mul_le_mul_of_nonneg_left hh S.lam_pos.le
          _ ≤ S.lam * ((S.L₀ : ℝ) * (S.eps * (S.Mg : ℝ) * u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdisp S.L₀.coe_nonneg) S.lam_pos.le
          _ = S.lam * (S.L₀ : ℝ) * (S.eps * (S.Mg : ℝ) * u) := by ring
      · rw [norm_smul, Real.norm_of_nonneg S.eps_nonneg]
        exact mul_le_mul_of_nonneg_left (S.r_bdd _) S.eps_nonneg
    calc Real.exp (-(S.lam * u)) * ‖S.lam • (S.h₀ y - S.h₀ y₀) + S.eps • S.r (y, hε.1 y)‖
        ≤ Real.exp (-(S.lam * u)) *
            (S.lam * (S.L₀ : ℝ) * (S.eps * (S.Mg : ℝ) * u) + S.eps * (S.Mr : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (u * Real.exp (-(S.lam * u))) +
          (S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u)) := by ring
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.lam_pos) 0
  have huexp_int : IntegrableOn (fun u : ℝ => u * Real.exp (-(S.lam * u))) (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ => (2 / S.lam) * Real.exp (-((S.lam / 2) * u)))
        (Ioi (0 : ℝ)) volume := by
      have hexp : IntegrableOn (fun u : ℝ => Real.exp (-((S.lam / 2) * u))) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos S.lam_pos)) 0
      exact hexp.const_mul _
    refine hdom.mono' (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-(S.lam * u))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hu) (Real.exp_pos _).le)]
    have h1 : (S.lam / 2) * u ≤ Real.exp ((S.lam / 2) * u) := by
      linarith [Real.add_one_le_exp ((S.lam / 2) * u)]
    have h2 : u ≤ (2 / S.lam) * Real.exp ((S.lam / 2) * u) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.lam_pos.le)
      have hsimp : 2 / S.lam * (S.lam / 2 * u) = u := by field_simp [S.lam_pos.ne']
      rwa [hsimp] at hmul
    calc u * Real.exp (-(S.lam * u))
        ≤ ((2 / S.lam) * Real.exp ((S.lam / 2) * u)) * Real.exp (-(S.lam * u)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / S.lam) * Real.exp (-((S.lam / 2) * u)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1 : ‖∫ u in Ioi (0 : ℝ), (S.lpIntegrand hε y₀ u - Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀))‖ ≤
      ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand hε y₀ u - Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀)‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ u in Ioi (0 : ℝ), ‖S.lpIntegrand hε y₀ u - Real.exp (-(S.lam * u)) • (S.lam • S.h₀ y₀)‖ ≤
      ∫ u in Ioi (0 : ℝ),
        ((S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (u * Real.exp (-(S.lam * u))) +
        (S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u))) :=
    integral_mono_ae
      ((S.lpIntegrand_integrableOn hε y₀).sub hconst_int).norm
      ((huexp_int.const_mul _).add (hexp_int.const_mul _))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hpt u hu)
  have h2' : ∫ u in Ioi (0 : ℝ),
        ((S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (u * Real.exp (-(S.lam * u))) +
        (S.eps * (S.Mr : ℝ)) * Real.exp (-(S.lam * u))) =
      (S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (S.lam ^ 2)⁻¹ +
        (S.eps * (S.Mr : ℝ)) * S.lam⁻¹ := by
    rw [integral_add (huexp_int.const_mul _) (hexp_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_mul_exp_neg_mul_Ioi_pos S.lam_pos,
      integral_exp_neg_mul_Ioi_pos S.lam_pos]
  rw [h2'] at h2
  have heq : (S.lam * (S.L₀ : ℝ) * S.eps * (S.Mg : ℝ)) * (S.lam ^ 2)⁻¹ +
      (S.eps * (S.Mr : ℝ)) * S.lam⁻¹ =
      (S.eps / S.lam) * ((S.L₀ : ℝ) * (S.Mg : ℝ) + (S.Mr : ℝ)) := by
    field_simp [S.lam_pos.ne']
  linarith [h1.trans h2]

/-- **Exact continuous-time invariance of the Fenichel slow manifold under the full nonlinear
coupled slow–fast ODE.**
For any fixed point `h_ε` of the Lyapunov–Perron operator and any initial base point `y₀ ∈ Y`,
setting `y(t) := S.slowCurve hε y₀ t` and `z(t) := hε(y(t))`, the graph trajectory `t ↦ (y(t), z(t))`
is an **exact** global integral curve of the full coupled slow–fast ODE for all `t ∈ ℝ`:
`ẏ(t) = ε • g(y(t), z(t))` and `ż(t) = -λ • (z(t) - h₀(y(t))) + ε • r(y(t), z(t))`. -/
theorem slowManifold_continuous_invariant {L M : ℝ≥0}
    {hε : LipSection (Y := Y) (E := E) L M}
    (hfix : ∀ y, hε.1 y = S.lpApply hε y) (y₀ : Y) (t : ℝ) :
    HasDerivAt (fun s => (S.slowCurve hε y₀ s, hε.1 (S.slowCurve hε y₀ s)))
      (S.eps • S.g (S.slowCurve hε y₀ t, hε.1 (S.slowCurve hε y₀ t)),
       -(S.lam • (hε.1 (S.slowCurve hε y₀ t) - S.h₀ (S.slowCurve hε y₀ t))) +
         S.eps • S.r (S.slowCurve hε y₀ t, hε.1 (S.slowCurve hε y₀ t))) t := by
  refine (S.slowCurve_hasDerivAt hε y₀ t).prodMk ?_
  let φ : ℝ → E := fun s =>
    S.lam • S.h₀ (S.slowCurve hε y₀ s) +
      S.eps • S.r (S.slowCurve hε y₀ s, hε.1 (S.slowCurve hε y₀ s))
  have hφ_cont : Continuous φ := by
    have hcurv := S.slowCurve_continuous hε y₀
    exact (continuous_const.smul (S.h₀_lip.continuous.comp hcurv)).add
      (continuous_const.smul (S.r_lip.continuous.comp (hcurv.prodMk (hε.1.continuous.comp hcurv))))
  have hvoc : ∀ s : ℝ, hε.1 (S.slowCurve hε y₀ s) =
      Real.exp (-(S.lam * (s - t))) •
        (hε.1 (S.slowCurve hε y₀ t) + ∫ v in t..s, Real.exp (S.lam * (v - t)) • φ v) := by
    intro s
    have hrep : ∀ τ : ℝ, hε.1 (S.slowCurve hε y₀ τ) =
        Real.exp (-(S.lam * τ)) • ∫ w in Iio τ, Real.exp (S.lam * w) • φ w := by
      intro τ
      rw [hfix (S.slowCurve hε y₀ τ)]
      unfold lpApply lpIntegrand
      have hgroup : ∀ u : ℝ, S.slowCurve hε (S.slowCurve hε y₀ τ) (-u) = S.slowCurve hε y₀ (τ - u) := by
        intro u
        rw [sub_eq_neg_add, S.slowCurve_add]
      have hrew : (fun u : ℝ => Real.exp (-(S.lam * u)) •
            (S.lam • S.h₀ (S.slowCurve hε (S.slowCurve hε y₀ τ) (-u)) +
              S.eps • S.r (S.slowCurve hε (S.slowCurve hε y₀ τ) (-u),
                hε.1 (S.slowCurve hε (S.slowCurve hε y₀ τ) (-u))))) =
          fun u : ℝ => Real.exp (-(S.lam * τ)) • (Real.exp (S.lam * (τ - u)) • φ (τ - u)) := by
        funext u
        simp only [φ, hgroup, smul_smul]
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, integral_smul]
      congr 1
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      have hind : (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun x => Real.exp (S.lam * (τ - x)) • φ (τ - x)) u) =
          fun u : ℝ => (Iio τ).indicator (fun w => Real.exp (S.lam * w) • φ w) (τ - u) := by
        funext u
        by_cases hu : 0 < u
        · have hlt : τ - u < τ := by linarith
          simp [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
            Set.indicator_of_mem (show τ - u ∈ Iio τ from hlt)]
        · have hge : ¬ (τ - u < τ) := by linarith
          simp [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
            Set.indicator_of_notMem (show τ - u ∉ Iio τ from hge)]
      rw [hind]
      exact MeasureTheory.integral_sub_left_eq_self
        (fun w => (Iio τ).indicator (fun w => Real.exp (S.lam * w) • φ w) w) volume τ
    have hint_Iio : ∀ τ : ℝ, IntegrableOn (fun w => Real.exp (S.lam * w) • φ w) (Iio τ) volume := by
      intro τ
      have hnorm : ∀ w, ‖Real.exp (S.lam * w) • φ w‖ ≤
          (S.lam * (S.M₀ : ℝ) + S.eps * (S.Mr : ℝ)) * Real.exp (S.lam * w) := by
        intro w
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg S.lam_pos.le]
          exact mul_le_mul_of_nonneg_left (S.h₀_bdd _) S.lam_pos.le
        · rw [norm_smul, Real.norm_of_nonneg S.eps_nonneg]
          exact mul_le_mul_of_nonneg_left (S.r_bdd _) S.eps_nonneg
      have hexp : IntegrableOn (fun w : ℝ => Real.exp (S.lam * w)) (Iio τ) volume :=
        (integrableOn_exp_mul_Iic S.lam_pos τ).mono_set Iio_subset_Iic_self
      exact (hexp.const_mul _).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hφ_cont).aestronglyMeasurable
        (Eventually.of_forall hnorm)
    have hsplit_int : ∫ w in Iio s, Real.exp (S.lam * w) • φ w =
        (∫ w in Iio t, Real.exp (S.lam * w) • φ w) +
        ∫ v in t..s, Real.exp (S.lam * v) • φ v := by
      rcases le_total t s with hts | hst
      · have hunion : Iio s = Iio t ∪ Ico t s := by
          ext w; simp only [mem_Iio, mem_union, mem_Ico]; constructor <;> intro h
          · by_cases hwt : w < t
            · exact Or.inl hwt
            · exact Or.inr ⟨not_lt.mp hwt, h⟩
          · rcases h with h | h <;> linarith
        have hdisj : Disjoint (Iio t) (Ico t s) := by
          rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h2.1 h1
        have hint_Ico : IntegrableOn (fun w => Real.exp (S.lam * w) • φ w) (Ico t s) volume :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hφ_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ico_subset_Icc_self
        rw [hunion, setIntegral_union hdisj measurableSet_Ico (hint_Iio t) hint_Ico,
          intervalIntegral.integral_of_le hts, integral_Ioc_eq_integral_Ioo,
          ← integral_Ico_eq_integral_Ioo]
      · have hunion : Iio t = Iio s ∪ Ico s t := by
          ext w; simp only [mem_Iio, mem_union, mem_Ico]; constructor <;> intro h
          · by_cases hws : w < s
            · exact Or.inl hws
            · exact Or.inr ⟨not_lt.mp hws, h⟩
          · rcases h with h | h <;> linarith
        have hdisj : Disjoint (Iio s) (Ico s t) := by
          rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h2.1 h1
        have hint_Ico : IntegrableOn (fun w => Real.exp (S.lam * w) • φ w) (Ico s t) volume :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hφ_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ico_subset_Icc_self
        have hsum := setIntegral_union hdisj measurableSet_Ico (hint_Iio s) hint_Ico
        rw [← hunion] at hsum
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hst,
          integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo, hsum]
        abel
    rw [hrep s, hsplit_int, hrep t, smul_add, smul_add, smul_smul, ← Real.exp_add]
    have hexp1 : -(S.lam * (s - t)) + -(S.lam * t) = -(S.lam * s) := by ring
    rw [hexp1]
    congr 1
    have hfactor : (fun v : ℝ => Real.exp (S.lam * (v - t)) • φ v) =
        fun v : ℝ => Real.exp (-(S.lam * t)) • (Real.exp (S.lam * v) • φ v) := by
      funext v
      rw [smul_smul, ← Real.exp_add]
      congr 2; ring
    rw [hfactor, intervalIntegral.integral_smul, smul_smul, ← Real.exp_add, hexp1]
  have hfun_eq : (fun s => hε.1 (S.slowCurve hε y₀ s)) =
      fun s => Real.exp (-(S.lam * (s - t))) •
        (hε.1 (S.slowCurve hε y₀ t) + ∫ v in t..s, Real.exp (S.lam * (v - t)) • φ v) :=
    funext hvoc
  rw [hfun_eq]
  have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-(S.lam * (s - t)))) (-S.lam) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(S.lam * (s - t))) (-S.lam) t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul S.lam).fun_neg
    simpa [sub_self, mul_zero, Real.exp_zero] using h1.exp
  have hd_int : HasDerivAt (fun s : ℝ => ∫ v in t..s, Real.exp (S.lam * (v - t)) • φ v)
      (φ t) t := by
    have hcont_int : Continuous (fun v : ℝ => Real.exp (S.lam * (v - t)) • φ v) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul hφ_cont
    simpa [sub_self, mul_zero, Real.exp_zero, one_smul] using
      intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable t t)
        (hcont_int.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_int.continuousAt
  have hd_sum : HasDerivAt (fun s : ℝ => hε.1 (S.slowCurve hε y₀ t) +
      ∫ v in t..s, Real.exp (S.lam * (v - t)) • φ v) (φ t) t := by
    simpa using hd_int.const_add (hε.1 (S.slowCurve hε y₀ t))
  have hprod := hd_exp.smul hd_sum
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_smul,
    intervalIntegral.integral_same, add_zero] at hprod
  convert hprod using 1
  simp only [φ, neg_smul, smul_sub]
  abel

end SlowFastSystem

/-- **Small-`ε` Fenichel Slow Manifold Persistence Theorem.**
For any uniform fast contraction rate `λ > 0`, bounded Lipschitz critical manifold `h₀ : Y → E`,
and bounded Lipschitz slow/fast nonlinearities `g : Y × E → Y`, `r : Y × E → E`, there exists an
explicit threshold `ε₀ > 0` such that for **every** `ε ∈ [0, ε₀]`, the coupled singularly perturbed
ODE `ẏ = ε g(y, z)`, `ż = -λ (z - h₀(y)) + ε r(y, z)` admits a unique bounded `(L₀ + 1)`-Lipschitz
invariant slow manifold `h_ε : Y → E` satisfying:
1. **Exact `O(ε)` closeness to `h₀`**: `‖h_ε(y₀) - h₀(y₀)‖ ≤ (ε / λ) * (L₀ * M_g + M_r)` for all `y₀`,
2. **Exact continuous-time invariance**: for every `y₀ ∈ Y`, the graph trajectory
   `t ↦ (y(t), h_ε(y(t)))` is an exact global integral curve of the full coupled ODE for all `t ∈ ℝ`. -/
theorem exists_eps_slowManifold
    {lam : ℝ} (hlam : 0 < lam)
    {h₀ : Y → E} {L₀ M₀ : ℝ≥0} (hh₀_lip : LipschitzWith L₀ h₀) (hh₀_bdd : ∀ y, ‖h₀ y‖ ≤ M₀)
    {g : Y × E → Y} {Lg Mg : ℝ≥0} (hg_lip : LipschitzWith Lg g) (hg_bdd : ∀ p, ‖g p‖ ≤ Mg)
    {r : Y × E → E} {Lr Mr : ℝ≥0} (hr_lip : LipschitzWith Lr r) (hr_bdd : ∀ p, ‖r p‖ ≤ Mr) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
      ∃ hε : Y → E,
        LipschitzWith (L₀ + 1) hε ∧
        (∀ y, ‖hε y‖ ≤ (M₀ + 1 : ℝ≥0)) ∧
        (∀ y₀, ‖hε y₀ - h₀ y₀‖ ≤ (ε / lam) * ((L₀ : ℝ) * (Mg : ℝ) + (Mr : ℝ))) ∧
        (∀ y₀ : Y, ∃ y : ℝ → Y, y 0 = y₀ ∧
          ∀ t : ℝ, HasDerivAt (fun s => (y s, hε (y s)))
            (ε • g (y t, hε (y t)), -(lam • (hε (y t) - h₀ (y t))) + ε • r (y t, hε (y t))) t) := by
  let L : ℝ≥0 := L₀ + 1
  let M : ℝ≥0 := M₀ + 1
  let q : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hL_ge : (1 : ℝ≥0) ≤ L := le_add_self
  have hmaxL : max (1 : ℝ≥0) L = L := max_eq_right hL_ge
  let D : ℝ := 2 * (Lg : ℝ) * (L : ℝ) + (Mr : ℝ) + (Lr : ℝ) * (L : ℝ) +
    (Lg : ℝ) * (L : ℝ) * (L : ℝ) + 2 * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ)) + 1
  have hD_pos : 0 < D := by
    dsimp only [D]
    positivity
  refine ⟨lam / D, div_pos hlam hD_pos, fun ε hε => ?_⟩
  have hε_nn : 0 ≤ ε := hε.1
  have hεD : ε * D ≤ lam := (le_div_iff₀ hD_pos).mp hε.2
  let S : SlowFastSystem Y E :=
    { lam := lam, lam_pos := hlam, eps := ε, eps_nonneg := hε_nn,
      h₀ := h₀, L₀ := L₀, M₀ := M₀, h₀_lip := hh₀_lip, h₀_bdd := hh₀_bdd,
      g := g, Lg := Lg, Mg := Mg, g_lip := hg_lip, g_bdd := hg_bdd,
      r := r, Lr := Lr, Mr := Mr, r_lip := hr_lip, r_bdd := hr_bdd }
  have hslow_eq : (S.slowLipConst L : ℝ) = ε * (Lg : ℝ) * (L : ℝ) := by
    simp only [SlowFastSystem.slowLipConst, hmaxL, NNReal.coe_mul, S]
    rfl
  have hgap : (S.slowLipConst L : ℝ) < S.lam := by
    rw [hslow_eq]
    have h1 : 2 * (ε * (Lg : ℝ) * (L : ℝ)) ≤ ε * D := by
      have : 2 * (Lg : ℝ) * (L : ℝ) ≤ D := by
        dsimp only [D]
        have : 0 ≤ (Mr : ℝ) + (Lr : ℝ) * (L : ℝ) + (Lg : ℝ) * (L : ℝ) * (L : ℝ) +
          2 * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ)) + 1 := by positivity
        linarith
      nlinarith
    linarith
  have hM : (S.M₀ : ℝ) + (S.eps / S.lam) * (S.Mr : ℝ) ≤ (M : ℝ) := by
    change (M₀ : ℝ) + (ε / lam) * (Mr : ℝ) ≤ (M₀ : ℝ) + 1
    have h1 : ε * (Mr : ℝ) ≤ ε * D := by
      have : (Mr : ℝ) ≤ D := by
        dsimp only [D]
        have : 0 ≤ 2 * (Lg : ℝ) * (L : ℝ) + (Lr : ℝ) * (L : ℝ) +
          (Lg : ℝ) * (L : ℝ) * (L : ℝ) + 2 * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ)) + 1 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left this hε_nn
    have h2 : (ε / lam) * (Mr : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hlam]
      linarith
    linarith
  have hL : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
      (S.lam - (S.slowLipConst L : ℝ)) ≤ (L : ℝ) := by
    have hden_pos : 0 < S.lam - (S.slowLipConst L : ℝ) := sub_pos.mpr hgap
    rw [div_le_iff₀ hden_pos, hslow_eq]
    have hmax_coe : (max (1 : ℝ≥0) L : ℝ) = (L : ℝ) := by exact_mod_cast hmaxL
    rw [hmax_coe]
    change lam * (L₀ : ℝ) + ε * (Lr : ℝ) * (L : ℝ) ≤
      (L : ℝ) * (lam - ε * (Lg : ℝ) * (L : ℝ))
    have hL_coe : (L : ℝ) = (L₀ : ℝ) + 1 := by simp [L]
    have h1 : ε * ((Lr : ℝ) * (L : ℝ) + (Lg : ℝ) * (L : ℝ) * (L : ℝ)) ≤ ε * D := by
      have : (Lr : ℝ) * (L : ℝ) + (Lg : ℝ) * (L : ℝ) * (L : ℝ) ≤ D := by
        dsimp only [D]
        have : 0 ≤ 2 * (Lg : ℝ) * (L : ℝ) + (Mr : ℝ) +
          2 * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ)) + 1 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left this hε_nn
    nlinarith
  have hq_lt : q < 1 := by
    show ((1 : ℝ) / 2) < 1
    norm_num
  have hq : ((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
      (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ)))) +
      S.eps * (S.Lr : ℝ) / S.lam ≤ (q : ℝ) := by
    have hden_pos : 0 < S.lam - (S.slowLipConst L : ℝ) := sub_pos.mpr hgap
    have hterm1 : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
        (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ))) ≤
        (L : ℝ) * (ε * (Lg : ℝ)) / lam := by
      have hrew : (S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
          (S.eps * (S.Lg : ℝ)) / (S.lam * (S.lam - (S.slowLipConst L : ℝ))) =
          ((S.lam * (S.L₀ : ℝ) + S.eps * (S.Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
            (S.lam - (S.slowLipConst L : ℝ))) * (ε * (Lg : ℝ) / lam) := by
        change (lam * (L₀ : ℝ) + ε * (Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) *
            (ε * (Lg : ℝ)) / (lam * (lam - (S.slowLipConst L : ℝ))) =
          ((lam * (L₀ : ℝ) + ε * (Lr : ℝ) * (max (1 : ℝ≥0) L : ℝ)) /
            (lam - (S.slowLipConst L : ℝ))) * (ε * (Lg : ℝ) / lam)
        field_simp [hlam.ne', hden_pos.ne']
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hL
        (div_nonneg (mul_nonneg hε_nn Lg.coe_nonneg) hlam.le)
      have hassoc : (L : ℝ) * (ε * (Lg : ℝ) / lam) = (L : ℝ) * (ε * (Lg : ℝ)) / lam := by ring
      rwa [hassoc] at hmul
    have hsum_le : (L : ℝ) * (ε * (Lg : ℝ)) / lam + ε * (Lr : ℝ) / lam ≤ (1 : ℝ) / 2 := by
      rw [← add_div, div_le_iff₀ hlam]
      have h1 : 2 * (ε * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ))) ≤ ε * D := by
        have : 2 * ((L : ℝ) * (Lg : ℝ) + (Lr : ℝ)) ≤ D := by
          dsimp only [D]
          have : 0 ≤ 2 * (Lg : ℝ) * (L : ℝ) + (Mr : ℝ) + (Lr : ℝ) * (L : ℝ) +
            (Lg : ℝ) * (L : ℝ) * (L : ℝ) + 1 := by positivity
          linarith
        nlinarith
      linarith
    have : S.eps * (S.Lr : ℝ) / S.lam = ε * (Lr : ℝ) / lam := rfl
    change _ + _ ≤ (1 : ℝ) / 2
    linarith
  obtain ⟨hε, hfix, _⟩ := S.exists_unique_slowManifold hgap hM hL hq_lt hq
  have hfix_pt : ∀ y, hε.1 y = S.lpApply hε y := by
    intro y
    have h := congrArg (fun f : SlowFastSystem.LipSection (Y := Y) (E := E) L M => f.1 y) hfix
    simpa [SlowFastSystem.lyapunovPerronOp, SlowFastSystem.mkBCFOfNormBound] using h.symm
  refine ⟨hε.1, hε.2.1, hε.2.2, fun y₀ => S.slowManifold_dist_critical hfix_pt y₀, fun y₀ => ?_⟩
  exact ⟨S.slowCurve hε y₀, S.slowCurve_zero hε y₀,
    fun t => S.slowManifold_continuous_invariant hfix_pt y₀ t⟩

/-- **Non-vacuity check on a concrete nonlinear 2D coupled slow–fast ODE**:
`ẏ = ε cos(z)`, `ż = -(z - sin y) + ε sin(y) cos(z)` on `ℝ × ℝ`.
Directly instantiates `exists_eps_slowManifold` to produce an explicit `ε₀ > 0` and an exact
continuous-time invariant slow manifold `h_ε` for all `ε ∈ [0, ε₀]`. -/
theorem concrete_nonlinear_slowManifold_example :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
      ∃ hε : ℝ → ℝ,
        LipschitzWith 2 hε ∧
        (∀ y, ‖hε y‖ ≤ (2 : ℝ≥0)) ∧
        (∀ y₀, ‖hε y₀ - Real.sin y₀‖ ≤ ε * 2) ∧
        (∀ y₀ : ℝ, ∃ y : ℝ → ℝ, y 0 = y₀ ∧
          ∀ t : ℝ, HasDerivAt (fun s => (y s, hε (y s)))
            (ε * Real.cos (hε (y t)),
              -(hε (y t) - Real.sin (y t)) + ε * (Real.sin (y t) * Real.cos (hε (y t)))) t) := by
  have hsin_lip : LipschitzWith 1 Real.sin := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using Real.abs_sin_sub_sin_le x y
  have hcos_lip : LipschitzWith 1 (fun p : ℝ × ℝ => Real.cos p.2) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    calc dist (Real.cos p.2) (Real.cos q.2)
        = |Real.cos p.2 - Real.cos q.2| := Real.dist_eq _ _
      _ ≤ |p.2 - q.2| := Real.abs_cos_sub_cos_le p.2 q.2
      _ = dist p.2 q.2 := (Real.dist_eq _ _).symm
      _ ≤ dist p q := le_max_right _ _
      _ = (1 : ℝ≥0) * dist p q := by simp
  have hr_lip : LipschitzWith 2 (fun p : ℝ × ℝ => Real.sin p.1 * Real.cos p.2) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have hsplit : Real.sin p.1 * Real.cos p.2 - Real.sin q.1 * Real.cos q.2 =
        (Real.sin p.1 - Real.sin q.1) * Real.cos p.2 +
        Real.sin q.1 * (Real.cos p.2 - Real.cos q.2) := by ring
    have h1 : |Real.sin p.1 - Real.sin q.1| ≤ dist p q :=
      (Real.abs_sin_sub_sin_le p.1 q.1).trans (le_max_left _ _)
    have h2 : |Real.cos p.2 - Real.cos q.2| ≤ dist p q :=
      (Real.abs_cos_sub_cos_le p.2 q.2).trans (le_max_right _ _)
    calc dist (Real.sin p.1 * Real.cos p.2) (Real.sin q.1 * Real.cos q.2)
        = |(Real.sin p.1 - Real.sin q.1) * Real.cos p.2 +
            Real.sin q.1 * (Real.cos p.2 - Real.cos q.2)| := by
          rw [Real.dist_eq, hsplit]
      _ ≤ |(Real.sin p.1 - Real.sin q.1) * Real.cos p.2| +
            |Real.sin q.1 * (Real.cos p.2 - Real.cos q.2)| := abs_add_le _ _
      _ = |Real.sin p.1 - Real.sin q.1| * |Real.cos p.2| +
            |Real.sin q.1| * |Real.cos p.2 - Real.cos q.2| := by rw [abs_mul, abs_mul]
      _ ≤ dist p q * 1 + 1 * dist p q := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) dist_nonneg
          · exact mul_le_mul (Real.abs_sin_le_one _) h2 (abs_nonneg _) zero_le_one
      _ = ((2 : ℝ≥0) : ℝ) * dist p q := by norm_num; ring
  have hmain := exists_eps_slowManifold (Y := ℝ) (E := ℝ)
    (lam := 1) one_pos
    (L₀ := 1) (M₀ := 1) hsin_lip (fun y => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one y)
    (Lg := 1) (Mg := 1) hcos_lip (fun p => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one p.2)
    (Lr := 2) (Mr := 1) hr_lip (fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (Real.abs_sin_le_one p.1) (Real.abs_cos_le_one p.2) (abs_nonneg _) zero_le_one)
  obtain ⟨ε₀, hε₀, h⟩ := hmain
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hε_fn, hlip, hbdd, hdist, hinv⟩ := h ε hε
  refine ⟨hε_fn, by simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using hlip,
    by simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using hbdd,
    fun y₀ => by
      have h := hdist y₀
      simpa only [div_one, NNReal.coe_one, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using h,
    fun y₀ => ?_⟩
  obtain ⟨y, hy0, hderiv⟩ := hinv y₀
  exact ⟨y, hy0, fun t => by simpa [smul_eq_mul, one_mul] using hderiv t⟩

end ODE
