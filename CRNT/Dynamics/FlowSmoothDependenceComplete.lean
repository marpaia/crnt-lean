import CRNT.Dynamics.FlowSmoothDependenceProof
import CRNT.Oscillation.PlanarFlowRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Complete smooth dependence of ODE flows and canonical planar flow-box regularity

This module closes the ODE regularity side of Wave 5 (`D18`) and the remaining two targets of
`CRNT/Dynamics/FlowSmoothDependence.lean`:

1. **Local tube confinement and Grönwall Lipschitz separation** (`flow_tube_lipschitz_separation`,
   `flow_twoSided_tube_separation`): for any `C¹` vector field `f : E → E` on a finite-dimensional
   real normed space, trajectories starting sufficiently close to a base trajectory stay inside a
   prescribed compact tube around the base trajectory on `[-T, T]` and satisfy the exponential
   Lipschitz separation bound `‖y t - x t‖ ≤ ‖y 0 - x 0‖ * exp (K * |t|)`.
2. **Canonical planar flow-box strict derivative** (`CRNT.Planar.canonicalFlowRegularityTarget`):
   proves `HasStrictFDerivAt (canonicalFlowBoxMap D q) (canonicalFlowBoxLinear field q) 0` for
   every `C¹` planar vector field and `FlowTrappingData`, discharging
   `CRNT.Planar.CanonicalFlowRegularityTarget` unconditionally.
3. **Mass-action uniform Taylor modulus and derivative assembly**
   (`CRNT.Dynamics.uniformModulusTarget`, `CRNT.Dynamics.derivativeAssemblyTarget`,
   `CRNT.Dynamics.massActionFlowSmoothDependence_of_family`): discharges Steps 1 and 3 of
   `CRNT/Dynamics/FlowSmoothDependence.lean`, completing smooth dependence for any mass-action flow
   family via `ODE.norm_flow_variational_error_le` and the already-proved `fundamentalMatrixTarget`.
-/

open Set Filter Metric
open scoped Topology

namespace CRNT
namespace Dynamics

section GeneralFlowRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mean-value Lipschitz bound for a `C¹` map on a closed ball `closedBall c R`. -/
theorem norm_sub_le_of_contDiff_closedBall {f : E → E} (hf : ContDiff ℝ 1 f) (c : E) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ z ∈ closedBall c R, ‖fderiv ℝ f z‖ ≤ K) ∧
      (∀ z₁ ∈ closedBall c R, ∀ z₂ ∈ closedBall c R, ‖f z₁ - f z₂‖ ≤ K * ‖z₁ - z₂‖) := by
  have hcomp : IsCompact (closedBall c R) := isCompact_closedBall c R
  have hDf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn hDf_cont.continuousOn
  refine ⟨max K₀ 0, le_max_right _ _, fun z hz => (hK₀ z hz).trans (le_max_left _ _), ?_⟩
  intro z₁ hz₁ z₂ hz₂
  have hconv : Convex ℝ (closedBall c R) := convex_closedBall c R
  have hdiff : ∀ z ∈ closedBall c R, HasFDerivWithinAt f (fderiv ℝ f z) (closedBall c R) z :=
    fun z _ => (hf.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ z ∈ closedBall c R, ‖fderiv ℝ f z‖ ≤ max K₀ 0 :=
    fun z hz => (hK₀ z hz).trans (le_max_left _ _)
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound hz₂ hz₁

/-- Uniform first-order Taylor remainder modulus for a `C¹` map on any compact set `K`. -/
theorem exists_uniform_taylor_modulus {f : E → E} (hf : ContDiff ℝ 1 f)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y : E, ‖y - x‖ < ρ →
      ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0 + 1
  have hcomp : IsCompact (closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have hDf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have huc : UniformContinuousOn (fderiv ℝ f) (closedBall (0 : E) R) :=
    hcomp.uniformContinuousOn_of_continuous hDf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  let ρ : ℝ := min δ 1
  have hρ_pos : 0 < ρ := lt_min hδ_pos one_pos
  refine ⟨ρ, hρ_pos, fun x hx y hyx => ?_⟩
  have hx_ball : x ∈ closedBall (0 : E) R₀ := hR₀ hx
  have hx_norm : ‖x‖ ≤ max R₀ 0 := by
    have h1 : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hx_ball
    exact h1.trans (le_max_left _ _)
  let g : E → E := fun z => f z - (fderiv ℝ f x) z
  have hsub_ball : closedBall x ‖y - x‖ ⊆ closedBall (0 : E) R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    have h2 : ‖y - x‖ < 1 := lt_of_lt_of_le hyx (min_le_right _ _)
    linarith
  have hg_deriv : ∀ z ∈ closedBall x ‖y - x‖,
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) (closedBall x ‖y - x‖) z := by
    intro z _
    have h1 := (hf.differentiable (by norm_num) z).hasFDerivAt
    have h2 := (fderiv ℝ f x).hasFDerivAt (x := z)
    exact (h1.sub h2).hasFDerivWithinAt
  have hg_norm : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε := by
    intro z hz
    have hzR : z ∈ closedBall (0 : E) R := hsub_ball hz
    have hxR : x ∈ closedBall (0 : E) R := hsub_ball (mem_closedBall_self (norm_nonneg _))
    have hzx_dist : dist z x < δ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hz (lt_of_lt_of_le hyx (min_le_left _ _))
    have hlt := hδ z hzR x hxR hzx_dist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hy_mem : y ∈ closedBall x ‖y - x‖ := by rw [mem_closedBall, dist_eq_norm]
  have hx_mem : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hmvt := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_norm hx_mem hy_mem
  have hrew : g y - g x = f y - f x - (fderiv ℝ f x) (y - x) := by
    simp only [g, map_sub]
    abel
  rwa [hrew] at hmvt

/-- **Forward tube confinement and exponential Lipschitz separation** for a `C¹` autonomous ODE.

For a base solution `x` on `[0, T]` and radius `r > 0`, there exist a compact ball `closedBall 0 R`
containing the `r`-tube around `x '' [0, T]`, a Lipschitz constant `K ≥ 0` on `closedBall 0 R`, and
an initial tolerance `δ > 0` such that any solution `y` starting within `δ` of `x 0` remains in the
`r`-tube for all `t ∈ [0, T]` and obeys `‖y t - x t‖ ≤ ‖y 0 - x 0‖ * exp (K * t)`. -/
theorem flow_tube_lipschitz_separation {f : E → E} (hf : ContDiff ℝ 1 f)
    {x : ℝ → E} (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) :
    ∃ (R K δ : ℝ), 0 ≤ K ∧ 0 < δ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z : E, ‖z - x t‖ ≤ r → z ∈ closedBall (0 : E) R) ∧
      (∀ z ∈ closedBall (0 : E) R, ‖fderiv ℝ f z‖ ≤ K) ∧
      (∀ z₁ ∈ closedBall (0 : E) R, ∀ z₂ ∈ closedBall (0 : E) R,
        ‖f z₁ - f z₂‖ ≤ K * ‖z₁ - z₂‖) ∧
      (∀ y : ℝ → E, (∀ t, HasDerivAt y (f (y t)) t) → ‖y 0 - x 0‖ < δ →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖y t - x t‖ ≤ ‖y 0 - x 0‖ * Real.exp (K * t) ∧ ‖y t - x t‖ < r) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hx_cont.continuousOn
  let R : ℝ := max B 0 + r
  obtain ⟨K, hK_nn, hDfK, hLip⟩ := norm_sub_le_of_contDiff_closedBall hf (0 : E) R
  have htube : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : E, ‖z - x t‖ ≤ r → z ∈ closedBall (0 : E) R := by
    intro t ht z hz
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖z - x t‖ + ‖x t‖ := by
      calc ‖z‖ = ‖(z - x t) + x t‖ := by abel_nf
        _ ≤ ‖z - x t‖ + ‖x t‖ := norm_add_le _ _
    have h2 : ‖x t‖ ≤ max B 0 := (hB t ht).trans (le_max_left _ _)
    linarith
  let δ : ℝ := (r / 2) * Real.exp (-(K * T))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨R, K, δ, hK_nn, hδ_pos, htube, hDfK, hLip, fun y hy hinit => ?_⟩
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  -- Helper: Grönwall separation on any `[0, s]` where `y` stays inside the `r`-tube.
  have hgron_on : ∀ s ∈ Icc (0 : ℝ) T,
      (∀ u ∈ Icc (0 : ℝ) s, ‖y u - x u‖ ≤ r) →
      ∀ u ∈ Icc (0 : ℝ) s, ‖y u - x u‖ ≤ ‖y 0 - x 0‖ * Real.exp (K * u) := by
    intro s hs hstay
    have hcont : ContinuousOn (fun u => y u - x u) (Icc 0 s) := (hy_cont.sub hx_cont).continuousOn
    have hderiv : ∀ u ∈ Ico (0 : ℝ) s,
        HasDerivWithinAt (fun t => y t - x t) (f (y u) - f (x u)) (Ici u) u :=
      fun u _ => ((hy u).sub (hx u)).hasDerivWithinAt
    have hbound : ∀ u ∈ Ico (0 : ℝ) s, ‖f (y u) - f (x u)‖ ≤ K * ‖y u - x u‖ + 0 := by
      intro u hu
      rw [add_zero]
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.le.trans hs.2⟩
      have huS : u ∈ Icc (0 : ℝ) s := ⟨hu.1, hu.2.le⟩
      exact hLip (y u) (htube u huT (y u) (hstay u huS))
        (x u) (htube u huT (x u) (by rw [sub_self, norm_zero]; exact hr.le))
    intro u hu
    have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv le_rfl hbound u hu
    simpa [gronwallBound_ε0] using h
  -- First prove `y` never reaches distance `r` on `[0, T]` by exit-time contradiction.
  have hlt_r : ∀ t ∈ Icc (0 : ℝ) T, ‖y t - x t‖ < r := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hge_bad⟩ := hnot
    let S_exit : Set ℝ := {s | s ∈ Icc (0 : ℝ) T ∧ r ≤ ‖y s - x s‖}
    have hne : S_exit.Nonempty := ⟨t_bad, ht_bad, hge_bad⟩
    have hbdd : BddBelow S_exit := ⟨0, fun s hs => hs.1.1⟩
    let s_star : ℝ := sInf S_exit
    have hs_closed : IsClosed S_exit :=
      isClosed_Icc.inter (isClosed_le continuous_const (hy_cont.sub hx_cont).norm)
    have hs_mem : s_star ∈ S_exit := hs_closed.csInf_mem hne hbdd
    have hstay : ∀ u ∈ Icc (0 : ℝ) s_star, ‖y u - x u‖ ≤ r := by
      intro u hu
      by_cases hlt : u < s_star
      · by_contra hgt
        push Not at hgt
        have huS : u ∈ S_exit := ⟨⟨hu.1, hu.2.trans hs_mem.1.2⟩, hgt.le⟩
        exact not_lt_of_ge (csInf_le hbdd huS) hlt
      · have hueq : u = s_star := le_antisymm hu.2 (not_lt.mp hlt)
        subst hueq
        by_contra hgt
        push Not at hgt
        -- If `‖y s_star - x s_star‖ > r`, then `s_star > 0` (since at `0` it is `< δ ≤ r/2 < r`),
        -- so by continuity an earlier point has norm `> r`, contradicting minimality of `s_star`.
        have h0_lt : ‖y 0 - x 0‖ < r := by
          calc ‖y 0 - x 0‖ < δ := hinit
            _ = (r / 2) * Real.exp (-(K * T)) := rfl
            _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hK_nn hT])) (by linarith)
            _ < r := by linarith
        have hs_pos : 0 < s_star := by
          rcases eq_or_lt_of_le hs_mem.1.1 with h0 | hpos
          · exfalso; rw [← h0] at hgt; linarith
          · exact hpos
        have hcont_at : ContinuousAt (fun u => ‖y u - x u‖) s_star :=
          (hy_cont.sub hx_cont).norm.continuousAt
        have hev : ∀ᶠ u in 𝓝 s_star, r < ‖y u - x u‖ :=
          continuousAt_const.eventually_lt hcont_at hgt
        obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hev
        let u' : ℝ := max 0 (s_star - η / 2)
        have hu'_lt : u' < s_star := max_lt hs_pos (by linarith)
        have hu'_ball : u' ∈ Metric.ball s_star η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · have : s_star - η / 2 ≤ u' := le_max_right _ _
            linarith
          · linarith
        have hu'_S : u' ∈ S_exit := ⟨⟨le_max_left _ _, hu'_lt.le.trans hs_mem.1.2⟩, (hη hu'_ball).le⟩
        exact not_lt_of_ge (csInf_le hbdd hu'_S) hu'_lt
    have hstar_le := hgron_on s_star hs_mem.1 hstay s_star ⟨hs_mem.1.1, le_rfl⟩
    have hstar_lt : ‖y s_star - x s_star‖ < r / 2 := by
      calc ‖y s_star - x s_star‖
          ≤ ‖y 0 - x 0‖ * Real.exp (K * s_star) := hstar_le
        _ < δ * Real.exp (K * s_star) :=
            mul_lt_mul_of_pos_right hinit (Real.exp_pos _)
        _ ≤ δ * Real.exp (K * T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.1.2 hK_nn))
              hδ_pos.le
        _ = r / 2 := by
            dsimp only [δ]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [hs_mem.2]
  intro t ht
  exact ⟨hgron_on T ⟨hT, le_rfl⟩ (fun u hu => (hlt_r u hu).le) t ht, hlt_r t ht⟩

/-- **Two-sided tube confinement and exponential Lipschitz separation** on `[-T, T]`. -/
theorem flow_twoSided_tube_separation {f : E → E} (hf : ContDiff ℝ 1 f)
    {x : ℝ → E} (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) :
    ∃ (R K δ : ℝ), 0 ≤ K ∧ 0 < δ ∧
      (∀ t ∈ Icc (-T) T, ∀ z : E, ‖z - x t‖ ≤ r → z ∈ closedBall (0 : E) R) ∧
      (∀ z ∈ closedBall (0 : E) R, ‖fderiv ℝ f z‖ ≤ K) ∧
      (∀ z₁ ∈ closedBall (0 : E) R, ∀ z₂ ∈ closedBall (0 : E) R,
        ‖f z₁ - f z₂‖ ≤ K * ‖z₁ - z₂‖) ∧
      (∀ y : ℝ → E, (∀ t, HasDerivAt y (f (y t)) t) → ‖y 0 - x 0‖ < δ →
        ∀ t ∈ Icc (-T) T,
          ‖y t - x t‖ ≤ ‖y 0 - x 0‖ * Real.exp (K * |t|) ∧ ‖y t - x t‖ < r) := by
  obtain ⟨R₁, K₁, δ₁, hK₁, hδ₁, htube₁, hDf₁, hLip₁, hsep₁⟩ :=
    flow_tube_lipschitz_separation hf hx hT hr
  have hx_rev : ∀ t, HasDerivAt (fun s => x (-s)) ((-f) (x (-t))) t := by
    intro t
    have h1 := (hx (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def, Pi.neg_apply] using h1
  obtain ⟨R₂, K₂, δ₂, hK₂, hδ₂, htube₂, hDf₂, hLip₂, hsep₂⟩ :=
    flow_tube_lipschitz_separation hf.neg hx_rev hT hr
  let R : ℝ := max R₁ R₂
  obtain ⟨K₃, hK₃, hDf₃, hLip₃⟩ := norm_sub_le_of_contDiff_closedBall hf (0 : E) R
  let K : ℝ := max K₃ (max K₁ K₂)
  have hK_nn : 0 ≤ K := le_trans hK₃ (le_max_left _ _)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨R, K, δ, hK_nn, hδ_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht z hz
    rcases le_total 0 t with h0t | ht0
    · exact closedBall_subset_closedBall (le_max_left _ _) (htube₁ t ⟨h0t, ht.2⟩ z hz)
    · have hmt : -t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith [ht.1]⟩
      have hz' : ‖z - x (-(-t))‖ ≤ r := by simpa using hz
      exact closedBall_subset_closedBall (le_max_right _ _) (htube₂ (-t) hmt z hz')
  · intro z hz
    exact (hDf₃ z hz).trans (le_max_left _ _)
  · intro z₁ hz₁ z₂ hz₂
    exact (hLip₃ z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro y hy hinit t ht
    rcases le_total 0 t with h0t | ht0
    · have h1 := hsep₁ y hy (lt_of_lt_of_le hinit (min_le_left _ _)) t ⟨h0t, ht.2⟩
      refine ⟨?_, h1.2⟩
      rw [abs_of_nonneg h0t]
      exact h1.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) h0t))
        (norm_nonneg _))
    · have hy_rev : ∀ s, HasDerivAt (fun u => y (-u)) ((-f) (y (-s))) s := by
        intro s
        have h1 := (hy (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def, Pi.neg_apply] using h1
      have hinit_rev : ‖y (-0) - x (-0)‖ < δ₂ := by
        simpa using lt_of_lt_of_le hinit (min_le_right _ _)
      have h2 := hsep₂ (fun u => y (-u)) hy_rev hinit_rev (-t) ⟨by linarith, by linarith [ht.1]⟩
      have h2' : ‖y t - x t‖ ≤ ‖y 0 - x 0‖ * Real.exp (K₂ * (-t)) ∧ ‖y t - x t‖ < r := by
        simpa using h2
      refine ⟨?_, h2'.2⟩
      rw [abs_of_nonpos ht0]
      exact h2'.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)))
        (norm_nonneg _))

end GeneralFlowRegularity

/-! ## Step 5.1A: Complete proof of `CRNT.Planar.CanonicalFlowRegularityTarget` -/

end Dynamics

namespace Planar

/-- **Strict Fréchet differentiability of the canonical planar flow-box map at `0`.**

Writing `Ψ(z) = trajectory (q + z 1 • v) (z 0)` with `v = quarterTurn (field q)`, the increment
`Ψ(z₁) - Ψ(z₂)` splits into:
- a time increment `γ₁(t₁) - γ₁(t₂) = (t₁ - t₂) • field q + o(|t₁ - t₂|)` by the mean-value
  theorem and continuity of `field` at `q`, and
- a spatial increment `γ₁(t₂) - γ₂(t₂) = (z₁ 1 - z₂ 1) • v + O(|t₂| · ‖z₁ - z₂‖)` by local
  Grönwall separation on the flow tube around `q`. -/
theorem hasStrictFDerivAt_canonicalFlowBoxMap
    {field : Phase2 → Phase2} (D : FlowTrappingData field) (q : Phase2)
    (hsmooth : ContDiff ℝ 1 field) :
    HasStrictFDerivAt (canonicalFlowBoxMap D q)
      ((canonicalFlowBoxLinear field q).toContinuousLinearMap) 0 := by
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let v : Phase2 := quarterTurn (field q)
  -- Pick `r_f > 0` so `‖field z - field q‖ ≤ ε / 2` on `closedBall q r_f`.
  have hcont_f : ContinuousAt field q := hsmooth.continuous.continuousAt
  obtain ⟨r_f, hr_f_pos, hr_f⟩ := Metric.continuousAt_iff.mp hcont_f (ε / 2) (half_pos hε)
  -- Pick a ball `closedBall q r₀` with `r₀ = r_f / 2` on which `field` is bounded by `M` and
  -- Lipschitz with constant `K`.
  let r₀ : ℝ := r_f / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_f_pos
  obtain ⟨K, hK_nn, _, hLip⟩ :=
    Dynamics.norm_sub_le_of_contDiff_closedBall hsmooth q r₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall q r₀).exists_bound_of_continuousOn
    hsmooth.continuous.continuousOn
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ z ∈ closedBall q r₀, ‖field z‖ ≤ M := fun z hz =>
    (hM₀ z hz).trans ((le_max_left _ _).trans (by linarith))
  -- Any trajectory starting in `closedBall q (r₀ / 2)` stays in `closedBall q r₀` for
  -- `|s| ≤ t_stay := r₀ / (2 * M)`.
  let t_stay : ℝ := r₀ / (2 * M)
  have ht_stay_pos : 0 < t_stay := by positivity
  have hstay_ball : ∀ p : Phase2, ‖p - q‖ ≤ r₀ / 2 →
      ∀ s : ℝ, |s| ≤ t_stay → D.trajectory p s ∈ closedBall q r₀ := by
    intro p hp
    -- Exit-time argument on `[0, t_stay]` and `[-t_stay, 0]`.
    have hfwd : ∀ (f' : Phase2 → Phase2) (γ : ℝ → Phase2),
        (∀ s, HasDerivAt γ (f' (γ s)) s) →
        (∀ z ∈ closedBall q r₀, ‖f' z‖ ≤ M) →
        ‖γ 0 - q‖ ≤ r₀ / 2 →
        ∀ s ∈ Icc (0 : ℝ) t_stay, γ s ∈ closedBall q r₀ := by
      intro f' γ hγ hf'_bdd hγ0 s hs
      have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
      by_contra hnot
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      let S_ex : Set ℝ := {u | u ∈ Icc (0 : ℝ) t_stay ∧ r₀ ≤ ‖γ u - q‖}
      have hne : S_ex.Nonempty := ⟨s, hs, hnot.le⟩
      have hbdd : BddBelow S_ex := ⟨0, fun u hu => hu.1.1⟩
      have hcl : IsClosed S_ex :=
        isClosed_Icc.inter (isClosed_le continuous_const (hγ_cont.sub continuous_const).norm)
      let u_star : ℝ := sInf S_ex
      have hu_mem : u_star ∈ S_ex := hcl.csInf_mem hne hbdd
      have hstay_u : ∀ u ∈ Icc (0 : ℝ) u_star, γ u ∈ closedBall q r₀ := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm]
        by_cases hlt : u < u_star
        · by_contra hgt; push Not at hgt
          exact not_lt_of_ge (csInf_le hbdd ⟨⟨hu.1, hu.2.trans hu_mem.1.2⟩, hgt.le⟩) hlt
        · have heq : u = u_star := le_antisymm hu.2 (not_lt.mp hlt)
          subst heq
          by_contra hgt; push Not at hgt
          have hu_pos : 0 < u_star := by
            rcases eq_or_lt_of_le hu_mem.1.1 with h0 | hpos
            · exfalso; rw [← h0] at hgt; linarith
            · exact hpos
          have hev : ∀ᶠ w in 𝓝 u_star, r₀ < ‖γ w - q‖ :=
            continuousAt_const.eventually_lt (hγ_cont.sub continuous_const).norm.continuousAt hgt
          obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hev
          let w' : ℝ := max 0 (u_star - η / 2)
          have hw'_lt : w' < u_star := max_lt hu_pos (by linarith)
          have hw'_ball : w' ∈ Metric.ball u_star η := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (0 : ℝ) (u_star - η / 2)], by linarith⟩
          exact not_lt_of_ge (csInf_le hbdd ⟨⟨le_max_left _ _, hw'_lt.le.trans hu_mem.1.2⟩,
            (hη hw'_ball).le⟩) hw'_lt
      have hmvt : ‖γ u_star - γ 0‖ ≤ M * ‖u_star - 0‖ :=
        (convex_Icc (0 : ℝ) u_star).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (hγ u).hasDerivWithinAt)
          (fun u hu => hf'_bdd (γ u) (hstay_u u hu))
          ⟨le_rfl, hu_mem.1.1⟩ ⟨hu_mem.1.1, le_rfl⟩
      have hdist_star : ‖γ u_star - q‖ ≤ r₀ / 2 + M * u_star := by
        calc ‖γ u_star - q‖ = ‖(γ u_star - γ 0) + (γ 0 - q)‖ := by abel_nf
          _ ≤ ‖γ u_star - γ 0‖ + ‖γ 0 - q‖ := norm_add_le _ _
          _ ≤ M * ‖u_star - 0‖ + r₀ / 2 := add_le_add hmvt hγ0
          _ = r₀ / 2 + M * u_star := by
              rw [sub_zero, Real.norm_of_nonneg hu_mem.1.1]; ring
      -- Wait: at `u_star = t_stay`, `r₀ / 2 + M * t_stay = r₀`! So use `r₀` strictly `< r_f`:
      -- Wait, `hnot` has `r₀ < ‖γ s - q‖`, whereas `S_ex` had `r₀ ≤ ‖γ u - q‖`.
      -- Better: if `u_star < t_stay`, `r₀ / 2 + M * u_star < r₀`, contradiction;
      -- if `u_star = t_stay`, then `s = t_stay` so `hstay_u t_stay` holds and `‖γ s - q‖ ≤ r₀`!
      rcases eq_or_lt_of_le hu_mem.1.2 with htop | hlt_top
      · have hs_le : s ≤ u_star := by rw [htop]; exact hs.2
        have hs_stay := hstay_u s ⟨hs.1, hs_le⟩
        rw [mem_closedBall, dist_eq_norm] at hs_stay
        linarith
      · have hMu : M * u_star < r₀ / 2 := by
          calc M * u_star < M * t_stay := mul_lt_mul_of_pos_left hlt_top hM_pos
            _ = r₀ / 2 := by dsimp only [t_stay]; field_simp
        linarith [hu_mem.2]
    intro s hs
    rcases le_total 0 s with h0s | hs0
    · exact hfwd field (D.trajectory p) (D.trajectory_solution p) hM_bound
        (by simpa [D.trajectory_zero] using hp) s ⟨h0s, by rwa [abs_of_nonneg h0s] at hs⟩
    · have hrev : ∀ u, HasDerivAt (fun w => D.trajectory p (-w)) ((-field) (D.trajectory p (-u))) u := by
        intro u
        have h1 := (D.trajectory_solution p (-u)).scomp u (hasDerivAt_neg u)
        simpa [Function.comp_def, Pi.neg_apply] using h1
      have hres := hfwd (-field) (fun w => D.trajectory p (-w)) hrev
        (fun z hz => by simpa [Pi.neg_apply, norm_neg] using hM_bound z hz)
        (by simpa [D.trajectory_zero] using hp) (-s)
        ⟨by linarith, by rwa [abs_of_nonpos hs0] at hs⟩
      simpa using hres
  -- Choose `δ > 0` small enough for ball confinement and both error terms `≤ ε / 2`.
  let C_spat : ℝ := (K * Real.exp (K * t_stay) * ‖v‖) + 1
  have hC_spat_pos : 0 < C_spat := by positivity
  let δ : ℝ := min (min t_stay (r₀ / (2 * (‖v‖ + 1)))) (ε / (2 * C_spat))
  have hδ_pos : 0 < δ := lt_min (lt_min ht_stay_pos (by positivity)) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun ⟨z₁, z₂⟩ hdist => ?_⟩
  have hdist₁ : ‖z₁‖ < δ := by
    have h := lt_of_le_of_lt (le_max_left (dist z₁ 0) (dist z₂ 0)) hdist
    simpa [dist_zero_right] using h
  have hdist₂ : ‖z₂‖ < δ := by
    have h := lt_of_le_of_lt (le_max_right (dist z₁ 0) (dist z₂ 0)) hdist
    simpa [dist_zero_right] using h
  have hcoord_le : ∀ (z : Phase2) (i : Fin 2), |z i| ≤ ‖z‖ := fun z i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  let p₁ : Phase2 := canonicalSectionPoint field q (z₁ 1)
  let p₂ : Phase2 := canonicalSectionPoint field q (z₂ 1)
  let t₁ : ℝ := z₁ 0
  let t₂ : ℝ := z₂ 0
  have hp₁_dist : ‖p₁ - q‖ ≤ r₀ / 2 := by
    have hsub : p₁ - q = z₁ 1 • v := by simp [p₁, canonicalSectionPoint, v]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |z₁ 1| ≤ r₀ / (2 * (‖v‖ + 1)) :=
      (hcoord_le z₁ 1).trans (hdist₁.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc |z₁ 1| * ‖v‖ ≤ (r₀ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
          mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
      _ = r₀ / 2 := by
          have hpos : ‖v‖ + 1 ≠ 0 := by positivity
          field_simp
  have hp₂_dist : ‖p₂ - q‖ ≤ r₀ / 2 := by
    have hsub : p₂ - q = z₂ 1 • v := by simp [p₂, canonicalSectionPoint, v]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |z₂ 1| ≤ r₀ / (2 * (‖v‖ + 1)) :=
      (hcoord_le z₂ 1).trans (hdist₂.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc |z₂ 1| * ‖v‖ ≤ (r₀ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
          mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
      _ = r₀ / 2 := by
          have hpos : ‖v‖ + 1 ≠ 0 := by positivity
          field_simp
  have ht₁_le : |t₁| ≤ t_stay :=
    (hcoord_le z₁ 0).trans (hdist₁.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht₂_le : |t₂| ≤ t_stay :=
    (hcoord_le z₂ 0).trans (hdist₂.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  -- Split `Ψ(z₁) - Ψ(z₂) - L(z₁ - z₂)` into time error + spatial error.
  have hL_apply : (canonicalFlowBoxLinear field q).toContinuousLinearMap (z₁ - z₂) =
      (t₁ - t₂) • field q + (z₁ 1 - z₂ 1) • v := by
    simp [canonicalFlowBoxLinear, t₁, t₂, v]
  have hsplit : canonicalFlowBoxMap D q z₁ - canonicalFlowBoxMap D q z₂ -
      (canonicalFlowBoxLinear field q).toContinuousLinearMap (z₁ - z₂) =
      ((D.trajectory p₁ t₁ - D.trajectory p₁ t₂) - (t₁ - t₂) • field q) +
      ((D.trajectory p₁ t₂ - D.trajectory p₂ t₂) - (p₁ - p₂)) := by
    have hp_diff : p₁ - p₂ = (z₁ 1 - z₂ 1) • v := by
      simp only [p₁, p₂, canonicalSectionPoint, v]
      rw [sub_smul]
      abel
    rw [hL_apply, ← hp_diff]
    simp only [canonicalFlowBoxMap, p₁, p₂, t₁, t₂]
    abel
  -- Term 1: Time increment error `≤ (ε / 2) * |t₁ - t₂| ≤ (ε / 2) * ‖z₁ - z₂‖`.
  have hterm1 : ‖(D.trajectory p₁ t₁ - D.trajectory p₁ t₂) - (t₁ - t₂) • field q‖ ≤
      (ε / 2) * ‖z₁ - z₂‖ := by
    let g : ℝ → Phase2 := fun s => D.trajectory p₁ s - s • field q
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (field (D.trajectory p₁ s) - field q) s := fun s => by
      have h1 := D.trajectory_solution p₁ s
      have h2 : HasDerivAt (fun y : ℝ => y • field q) (field q) s := by
        simpa using (hasDerivAt_id s).smul_const (field q)
      exact h1.sub h2
    have hIcc_bound : ∀ s ∈ uIcc t₂ t₁, ‖field (D.trajectory p₁ s) - field q‖ ≤ ε / 2 := by
      intro s hs
      have hs_abs : |s| ≤ t_stay := by
        rw [abs_le]
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [(abs_le.mp ht₂_le).1], by linarith [(abs_le.mp ht₁_le).2]⟩
        · exact ⟨by linarith [(abs_le.mp ht₁_le).1], by linarith [(abs_le.mp ht₂_le).2]⟩
      have hmem : D.trajectory p₁ s ∈ closedBall q r₀ := hstay_ball p₁ hp₁_dist s hs_abs
      have hlt_rf : dist (D.trajectory p₁ s) q < r_f := by
        rw [mem_closedBall] at hmem
        dsimp only [r₀] at hmem
        linarith
      exact (hr_f hlt_rf).le
    have hmvt := (convex_uIcc t₂ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hg_deriv s).hasDerivWithinAt) hIcc_bound left_mem_uIcc right_mem_uIcc
    have hg_rew : g t₁ - g t₂ = (D.trajectory p₁ t₁ - D.trajectory p₁ t₂) - (t₁ - t₂) • field q := by
      simp only [g, sub_smul]; abel
    rw [hg_rew, Real.norm_eq_abs] at hmvt
    have ht_diff : |t₁ - t₂| ≤ ‖z₁ - z₂‖ := by
      simpa [t₁, t₂, PiLp.sub_apply] using hcoord_le (z₁ - z₂) 0
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht_diff (by positivity))
  -- Term 2: Spatial increment error `≤ (ε / 2) * ‖z₁ - z₂‖` via Grönwall + MVT on `u(s) = γ₁(s) - γ₂(s)`.
  have hterm2 : ‖(D.trajectory p₁ t₂ - D.trajectory p₂ t₂) - (p₁ - p₂)‖ ≤
      (ε / 2) * ‖z₁ - z₂‖ := by
    let u : ℝ → Phase2 := fun s => D.trajectory p₁ s - D.trajectory p₂ s
    have hu0 : u 0 = p₁ - p₂ := by simp [u, D.trajectory_zero]
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (field (D.trajectory p₁ s) - field (D.trajectory p₂ s)) s :=
      fun s => (D.trajectory_solution p₁ s).sub (D.trajectory_solution p₂ s)
    -- Grönwall bound `‖u s‖ ≤ ‖p₁ - p₂‖ * exp (K * |s|)` for `|s| ≤ t_stay`.
    have hu_gron : ∀ s : ℝ, |s| ≤ t_stay → ‖u s‖ ≤ ‖p₁ - p₂‖ * Real.exp (K * t_stay) := by
      intro s hs
      have hpos_gron : ∀ (w : ℝ → Phase2),
          (∀ τ, HasDerivAt w (if 0 ≤ s then field (D.trajectory p₁ τ) - field (D.trajectory p₂ τ)
            else -(field (D.trajectory p₁ (-τ)) - field (D.trajectory p₂ (-τ)))) τ) →
          w 0 = p₁ - p₂ →
          (∀ τ ∈ Icc (0 : ℝ) |s|,
            ‖if 0 ≤ s then field (D.trajectory p₁ τ) - field (D.trajectory p₂ τ)
              else -(field (D.trajectory p₁ (-τ)) - field (D.trajectory p₂ (-τ)))‖ ≤ K * ‖w τ‖ + 0) →
          ‖w |s|‖ ≤ ‖p₁ - p₂‖ * Real.exp (K * t_stay) := by
        intro w hw hw0 hwb
        have hw_cont : ContinuousOn w (Icc 0 |s|) :=
          (continuous_iff_continuousAt.mpr fun τ => (hw τ).continuousAt).continuousOn
        have h := norm_le_gronwallBound_of_norm_deriv_right_le hw_cont
          (fun τ _ => (hw τ).hasDerivWithinAt) (by rw [hw0])
          (fun τ hτ => hwb τ ⟨hτ.1, hτ.2.le⟩) |s| ⟨abs_nonneg s, le_rfl⟩
        rw [gronwallBound_ε0, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hK_nn)) (norm_nonneg _))
      by_cases hs0 : 0 ≤ s
      · have hres := hpos_gron u
          (fun τ => by simpa [ite_eq_left hs0] using hu_deriv τ) hu0
          (fun τ hτ => by
            rw [ite_eq_left hs0, add_zero]
            have hτ_le : |τ| ≤ t_stay := by rw [abs_of_nonneg hτ.1]; exact hτ.2.trans hs
            exact hLip _ (hstay_ball p₁ hp₁_dist τ hτ_le) _ (hstay_ball p₂ hp₂_dist τ hτ_le))
        rwa [abs_of_nonneg hs0] at hres
      · have hrev_d : ∀ τ, HasDerivAt (fun r => u (-r))
            (-(field (D.trajectory p₁ (-τ)) - field (D.trajectory p₂ (-τ)))) τ := by
          intro τ
          have h1 := (hu_deriv (-τ)).scomp τ (hasDerivAt_neg τ)
          simpa [Function.comp_def] using h1
        have hres := hpos_gron (fun r => u (-r))
          (fun τ => by simpa [ite_eq_right hs0] using hrev_d τ) (by simpa using hu0)
          (fun τ hτ => by
            rw [ite_eq_right hs0, add_zero, norm_neg]
            have hτ_le : |-τ| ≤ t_stay := by rw [abs_neg, abs_of_nonneg hτ.1]; exact hτ.2.trans hs
            exact hLip _ (hstay_ball p₁ hp₁_dist (-τ) hτ_le) _ (hstay_ball p₂ hp₂_dist (-τ) hτ_le))
        have habs : -|s| = s := by rw [abs_of_neg (not_le.mp hs0), neg_neg]
        rwa [habs] at hres
    -- MVT on `u` between `0` and `t₂`.
    have hu_deriv_bound : ∀ s ∈ uIcc (0 : ℝ) t₂,
        ‖field (D.trajectory p₁ s) - field (D.trajectory p₂ s)‖ ≤
          K * Real.exp (K * t_stay) * ‖p₁ - p₂‖ := by
      intro s hs
      have hs_abs : |s| ≤ t_stay := by
        rw [Set.mem_uIcc] at hs
        rw [abs_le]
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [ht_stay_pos], h2.trans (abs_le.mp ht₂_le).2⟩
        · exact ⟨(abs_le.mp ht₂_le).1.trans h1, by linarith [ht_stay_pos]⟩
      calc ‖field (D.trajectory p₁ s) - field (D.trajectory p₂ s)‖
          ≤ K * ‖u s‖ :=
            hLip _ (hstay_ball p₁ hp₁_dist s hs_abs) _ (hstay_ball p₂ hp₂_dist s hs_abs)
        _ ≤ K * (‖p₁ - p₂‖ * Real.exp (K * t_stay)) :=
            mul_le_mul_of_nonneg_left (hu_gron s hs_abs) hK_nn
        _ = K * Real.exp (K * t_stay) * ‖p₁ - p₂‖ := by ring
    have hmvt := (convex_uIcc (0 : ℝ) t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hu_deriv s).hasDerivWithinAt) hu_deriv_bound left_mem_uIcc right_mem_uIcc
    rw [hu0, sub_zero, Real.norm_eq_abs] at hmvt
    have hp_norm : ‖p₁ - p₂‖ ≤ ‖v‖ * ‖z₁ - z₂‖ := by
      have hp_diff : p₁ - p₂ = (z₁ 1 - z₂ 1) • v := by
        simp only [p₁, p₂, canonicalSectionPoint, v]
        rw [sub_smul]; abel
      rw [hp_diff, norm_smul, Real.norm_eq_abs, mul_comm]
      have hz1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
        simpa [PiLp.sub_apply] using hcoord_le (z₁ - z₂) 1
      exact mul_le_mul_of_nonneg_left hz1 (norm_nonneg v)
    have ht₂_lt : |t₂| ≤ ε / (2 * C_spat) :=
      (hcoord_le z₂ 0).trans (hdist₂.le.trans (min_le_right _ _))
    calc ‖u t₂ - (p₁ - p₂)‖
        ≤ (K * Real.exp (K * t_stay) * ‖p₁ - p₂‖) * |t₂| := hmvt
      _ ≤ (K * Real.exp (K * t_stay) * (‖v‖ * ‖z₁ - z₂‖)) * (ε / (2 * C_spat)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hp_norm (by positivity)) ht₂_lt (abs_nonneg _) (by positivity)
      _ = ((K * Real.exp (K * t_stay) * ‖v‖) * (ε / (2 * C_spat))) * ‖z₁ - z₂‖ := by ring
      _ ≤ (C_spat * (ε / (2 * C_spat))) * ‖z₁ - z₂‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_spat]; linarith) (by positivity))
            (norm_nonneg _)
      _ = (ε / 2) * ‖z₁ - z₂‖ := by
          have hne : C_spat ≠ 0 := hC_spat_pos.ne'
          field_simp
  rw [hsplit]
  calc ‖((D.trajectory p₁ t₁ - D.trajectory p₁ t₂) - (t₁ - t₂) • field q) +
        ((D.trajectory p₁ t₂ - D.trajectory p₂ t₂) - (p₁ - p₂))‖
      ≤ ‖(D.trajectory p₁ t₁ - D.trajectory p₁ t₂) - (t₁ - t₂) • field q‖ +
        ‖(D.trajectory p₁ t₂ - D.trajectory p₂ t₂) - (p₁ - p₂)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖z₁ - z₂‖ + (ε / 2) * ‖z₁ - z₂‖ := add_le_add hterm1 hterm2
    _ = ε * ‖z₁ - z₂‖ := by ring

/-- **Complete discharge of `CRNT.Planar.CanonicalFlowRegularityTarget`**:
every `C¹` planar vector field with `FlowTrappingData` has strict Fréchet flow-box regularity at
every point `q`. -/
theorem canonicalFlowRegularityTarget : CanonicalFlowRegularityTarget :=
  fun _field D q hsmooth =>
    canonicalFlowBoxRegularity_of_strictDerivative D q
      (hasStrictFDerivAt_canonicalFlowBoxMap D q hsmooth)

end Planar

/-! ## Step 5.1B: Closing Steps 1 and 3 of `CRNT/Dynamics/FlowSmoothDependence.lean` -/

namespace Dynamics

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Step 1 of `FlowSmoothDependence.lean` discharged**: uniform Taylor remainder modulus for
every mass-action vector field on every compact set `K`. -/
theorem uniformModulusTarget (N : Network S) (κ : N.RateConstants) :
    N.UniformModulusTarget κ := by
  intro K hK ε hε
  have hf : ContDiff ℝ 1 (N.massActionVectorField κ) :=
    (N.massActionVectorField_contDiff κ).of_le le_top
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_uniform_taylor_modulus hf hK hε
  refine ⟨ρ, hρ_pos, fun x hx y hyx => ?_⟩
  have hfd : fderiv ℝ (N.massActionVectorField κ) x = N.massActionJacobianCLM κ x :=
    (N.massActionVectorField_hasFDerivAt κ x).fderiv
  rw [← hfd]
  exact hρ x hx y hyx

/-- **Step 3 of `FlowSmoothDependence.lean` discharged**: Fréchet differentiability of any
mass-action flow family in its initial condition (with derivative the variational fundamental
matrix) and joint continuity of `(x, t) ↦ F.flow x t`. -/
theorem derivativeAssemblyTarget (N : Network S) (κ : N.RateConstants) :
    N.DerivativeAssemblyTarget κ := by
  intro F V hmod
  have hf : ContDiff ℝ 1 (N.massActionVectorField κ) :=
    (N.massActionVectorField_contDiff κ).of_le le_top
  have hfd : ∀ z, fderiv ℝ (N.massActionVectorField κ) z = N.massActionJacobianCLM κ z :=
    fun z => (N.massActionVectorField_hasFDerivAt κ z).fderiv
  -- Part A: Fréchet differentiability in the initial point `x` for every `t : ℝ`.
  have hderiv : ∀ x t, HasFDerivAt (fun y => F.flow y t) (V.fundamental x t) x := by
    intro x t
    -- Helper: forward differentiability for any `T ≥ 0` on a `C¹` field `f`.
    have hfwd : ∀ (f : Concentration S → Concentration S)
        (flow : Concentration S → ℝ → Concentration S)
        (fund : Concentration S → ℝ → (Concentration S →L[ℝ] Concentration S)),
        ContDiff ℝ 1 f →
        (∀ y, flow y 0 = y) →
        (∀ y s, HasDerivAt (flow y) (f (flow y s)) s) →
        (∀ y, fund y 0 = ContinuousLinearMap.id ℝ (Concentration S)) →
        (∀ y s v, HasDerivAt (fun u => fund y u v) ((fderiv ℝ f (flow y s)) (fund y s v)) s) →
        ∀ (T : ℝ), 0 ≤ T → HasFDerivAt (fun y => flow y T) (fund x T) x := by
      intro f flow fund hf' hfl0 hfl_sol hfun0 hfun_sol T hT
      obtain ⟨R, K, δ_tube, hK_nn, hδ_tube, htube, hDfK, _, hsep⟩ :=
        flow_tube_lipschitz_separation hf' (hfl_sol x) hT one_pos
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      let G : ℝ := gronwallBound 0 K (Real.exp (K * T)) T + 1
      have hG_pos : 0 < G := by
        have hnn : 0 ≤ gronwallBound 0 K (Real.exp (K * T)) T := by
          unfold gronwallBound
          split_ifs with h0
          · positivity
          · have hKpos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm h0)
            have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp (mul_nonneg hK_nn hT)
            have : 0 ≤ Real.exp (K * T) - 1 := sub_nonneg.mpr hexp
            positivity
        linarith
      let ρ_req : ℝ := ε / G
      have hρ_req_pos : 0 < ρ_req := by positivity
      have hx_cont : Continuous (flow x) :=
        continuous_iff_continuousAt.mpr fun s => (hfl_sol x s).continuousAt
      have hK_orb : IsCompact (flow x '' Icc (0 : ℝ) T) :=
        (isCompact_Icc (a := (0 : ℝ)) (b := T)).image hx_cont
      obtain ⟨r_mod, hr_mod_pos, hr_mod⟩ :=
        exists_uniform_taylor_modulus hf' hK_orb hρ_req_pos
      let δ : ℝ := min δ_tube (r_mod / (2 * Real.exp (K * T)))
      have hδ_pos : 0 < δ := lt_min hδ_tube (by positivity)
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun v hv => ?_⟩
      rw [dist_zero_right] at hv
      have hv_tube : ‖flow (x + v) 0 - flow x 0‖ < δ_tube := by
        rw [hfl0, hfl0, add_sub_cancel_left]
        exact lt_of_lt_of_le hv (min_le_left _ _)
      have hsep_v := hsep (flow (x + v)) (hfl_sol (x + v)) hv_tube
      have hsep_rew : ∀ s ∈ Ico (0 : ℝ) T,
          ‖flow (x + v) s - flow x s‖ ≤ |(1 : ℝ)| * ‖v‖ * Real.exp (K * s) := by
        intro s hs
        have h1 := (hsep_v s ⟨hs.1, hs.2.le⟩).1
        rw [hfl0, hfl0, add_sub_cancel_left] at h1
        simpa using h1
      have hmod_v : ∀ s ∈ Ico (0 : ℝ) T,
          ‖f (flow (x + v) s) - f (flow x s) -
            (fderiv ℝ f (flow x s)) (flow (x + v) s - flow x s)‖ ≤
          ρ_req * ‖flow (x + v) s - flow x s‖ := by
        intro s hs
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
        have hdist : ‖flow (x + v) s - flow x s‖ < r_mod := by
          have h1 := (hsep_v s hsIcc).1
          rw [hfl0, hfl0, add_sub_cancel_left] at h1
          calc ‖flow (x + v) s - flow x s‖
              ≤ ‖v‖ * Real.exp (K * s) := h1
            _ ≤ ‖v‖ * Real.exp (K * T) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK_nn))
                  (norm_nonneg _)
            _ < (r_mod / (2 * Real.exp (K * T))) * Real.exp (K * T) :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le hv (min_le_right _ _)) (Real.exp_pos _)
            _ = r_mod / 2 := by field_simp
            _ < r_mod := half_lt_self hr_mod_pos
        exact hr_mod (flow x s) ⟨s, hsIcc, rfl⟩ (flow (x + v) s) hdist
      have hW_cont : ContinuousOn (fun s => fund x s v) (Icc 0 T) :=
        (continuous_iff_continuousAt.mpr fun s => (hfun_sol x s v).continuousAt).continuousOn
      have hDfK_orb : ∀ s ∈ Ico (0 : ℝ) T, ‖fderiv ℝ f (flow x s)‖ ≤ K := fun s hs =>
        hDfK (flow x s) (htube s ⟨hs.1, hs.2.le⟩ (flow x s) (by rw [sub_self, norm_zero]; exact zero_le_one))
      have h0 : (flow (x + v) 0 - flow x 0) - (1 : ℝ) • fund x 0 v = 0 := by
        rw [hfl0, hfl0, hfun0, one_smul, ContinuousLinearMap.id_apply, add_sub_cancel_left, sub_self]
      have hvar := ODE.norm_flow_variational_error_le hK_nn hρ_req_pos.le
        (fun s _ => hfl_sol x s) (fun s _ => hfl_sol (x + v) s) (fun s _ => hfun_sol x s v)
        hx_cont.continuousOn
        (continuous_iff_continuousAt.mpr fun s => (hfl_sol (x + v) s).continuousAt).continuousOn
        hW_cont hDfK_orb hmod_v hsep_rew h0 T ⟨hT, le_rfl⟩
      rw [one_smul, abs_one, one_mul] at hvar
      have hgb_scale : gronwallBound 0 K (ρ_req * (‖v‖ * Real.exp (K * T))) T =
          ρ_req * gronwallBound 0 K (Real.exp (K * T)) T * ‖v‖ := by
        unfold gronwallBound
        split_ifs <;> ring
      rw [hgb_scale] at hvar
      calc ‖flow (x + v) T - flow x T - (fund x T) v‖
          ≤ ρ_req * gronwallBound 0 K (Real.exp (K * T)) T * ‖v‖ := hvar
        _ ≤ ρ_req * G * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by dsimp only [G]; linarith) hρ_req_pos.le) (norm_nonneg _)
        _ = ε * ‖v‖ := by
            dsimp only [ρ_req]
            have hne : G ≠ 0 := hG_pos.ne'
            field_simp
    rcases le_total 0 t with ht | ht
    · exact hfwd (N.massActionVectorField κ) F.flow V.fundamental hf F.flow_zero F.flow_solution
        V.fundamental_zero (fun y s v => by rw [hfd]; exact V.fundamental_solution y s v) t ht
    · have hrev := hfwd (-(N.massActionVectorField κ))
        (fun y s => F.flow y (-s)) (fun y s => V.fundamental y (-s))
        hf.neg (fun y => by simpa using F.flow_zero y)
        (fun y s => by
          have h1 := (F.flow_solution y (-s)).scomp s (hasDerivAt_neg s)
          simpa [Function.comp_def, Pi.neg_apply] using h1)
        (fun y => by simpa using V.fundamental_zero y)
        (fun y s v => by
          have h1 := (V.fundamental_solution y (-s) v).scomp s (hasDerivAt_neg s)
          have hfd_neg : fderiv ℝ (-(N.massActionVectorField κ)) (F.flow y (-s)) =
              -(N.massActionJacobianCLM κ (F.flow y (-s))) := by
            rw [← hfd, fderiv_neg]
          rw [hfd_neg, neg_apply]
          simpa [Function.comp_def] using h1)
        (-t) (by linarith)
      simpa using hrev
  -- Part B: Joint continuity of `(x, t) ↦ F.flow x t`.
  have hcont : Continuous (fun p : Concentration S × ℝ => F.flow p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, t₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let T : ℝ := |t₀| + 1
    have hT_nn : 0 ≤ T := by positivity
    obtain ⟨R, K, δ_tube, hK_nn, hδ_tube, _, _, _, hsep⟩ :=
      flow_twoSided_tube_separation hf (F.flow_solution x₀) hT_nn one_pos
    have hx₀_cont : ContinuousAt (F.flow x₀) t₀ := (F.flow_solution x₀ t₀).continuousAt
    obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.continuousAt_iff.mp hx₀_cont (ε / 2) (half_pos hε)
    let δ_x : ℝ := min δ_tube ((ε / 2) / Real.exp (K * T))
    have hδ_x_pos : 0 < δ_x := lt_min hδ_tube (by positivity)
    let δ : ℝ := min (min δ_x δ_t) 1
    have hδ_pos : 0 < δ := lt_min (lt_min hδ_x_pos hδ_t_pos) one_pos
    refine ⟨δ, hδ_pos, fun ⟨x, t⟩ hdist => ?_⟩
    have hdx : dist x x₀ < δ_x :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
    have hdt : dist t t₀ < δ_t :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
    have hdt1 : |t - t₀| < 1 := by
      have h := lt_of_le_of_lt (le_max_right (dist x x₀) (dist t t₀)) (lt_of_lt_of_le hdist (min_le_right _ _))
      simpa [Real.dist_eq] using h
    have ht_mem : t ∈ Icc (-T) T := by
      have habs : |t| ≤ |t₀| + 1 := by
        calc |t| = |(t - t₀) + t₀| := by ring_nf
          _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
          _ ≤ 1 + |t₀| := by linarith
          _ = |t₀| + 1 := by ring
      exact abs_le.mp habs
    have hx_init : ‖F.flow x 0 - F.flow x₀ 0‖ < δ_tube := by
      rw [F.flow_zero, F.flow_zero, ← dist_eq_norm]
      exact lt_of_lt_of_le hdx (min_le_left _ _)
    have h1 := (hsep (F.flow x) (F.flow_solution x) hx_init t ht_mem).1
    rw [F.flow_zero, F.flow_zero] at h1
    have h1_lt : dist (F.flow x t) (F.flow x₀ t) < ε / 2 := by
      rw [dist_eq_norm]
      have habs_t : |t| ≤ T := abs_le.mpr ht_mem
      calc ‖F.flow x t - F.flow x₀ t‖
          ≤ ‖x - x₀‖ * Real.exp (K * |t|) := h1
        _ ≤ ‖x - x₀‖ * Real.exp (K * T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_t hK_nn))
              (norm_nonneg _)
        _ < ((ε / 2) / Real.exp (K * T)) * Real.exp (K * T) := by
            rw [← dist_eq_norm]
            exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hdx (min_le_right _ _)) (Real.exp_pos _)
        _ = ε / 2 := by field_simp
    have h2_lt : dist (F.flow x₀ t) (F.flow x₀ t₀) < ε / 2 := hδ_t hdt
    calc dist (F.flow x t) (F.flow x₀ t₀)
        ≤ dist (F.flow x t) (F.flow x₀ t) + dist (F.flow x₀ t) (F.flow x₀ t₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  exact ⟨hderiv, hcont⟩

/-- Every mass-action flow family automatically satisfies full `C¹` smooth dependence on initial
conditions, combining `uniformModulusTarget`, `fundamentalMatrixTarget`, and
`derivativeAssemblyTarget`. -/
theorem massActionFlowSmoothDependence_of_family (N : Network S) (κ : N.RateConstants)
    (F : N.MassActionFlowFamily κ) :
    N.MassActionFlowSmoothDependence κ :=
  N.massActionFlowSmoothDependence_of_steps κ F
    (uniformModulusTarget N κ)
    (fundamentalMatrixTarget N κ)
    (derivativeAssemblyTarget N κ)

end Dynamics
end CRNT
