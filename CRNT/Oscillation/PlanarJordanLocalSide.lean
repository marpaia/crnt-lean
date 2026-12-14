import CRNT.Topology.JordanCurveMaehara
import CRNT.Dynamics.FlowSmoothDependenceComplete
import CRNT.Oscillation.MinimalSetClassification

/-!
# Straight-edge local Jordan side, chronological return ordering, and unconditional Poincaré–Bendixson

This module completes the planar Poincaré–Bendixson kernel (`D18`) with **zero** remaining
topological or analytic hypotheses:

1. **Straight-edge local Jordan side** (`basicStraightEdgeJordanSideTarget`):
   Along the relative interior of any nondegenerate straight affine segment `q₀ + u • v`
   (`u ∈ uIcc a b`) contained in a simple planar loop `L.trace`, `L.exists_two_arcs_between`
   decomposes `L.trace` into the segment itself and a compact complementary arc disjoint from the
   open segment.  Around every interior point, a small open ball splits along the segment into two
   convex open half-disks avoiding `L.trace`; common frontier `frontier J.interior = frontier J.exterior = L.trace`
   forces the two half-disks into opposite Jordan components, and connectedness of `uIoo a b` fixes
   a global sign `σ ∈ {±1}`.

2. **Chronological return ordering** (`consecutiveCrossings_laterReturn_same_sign`,
   `localReturnTripleIncrementTarget`, `consecutiveReturnOrderFromStepsTarget`,
   `straightEdgeJordanSideTarget`):
   For any consecutive local crossings `A` (`t₁ < t₂`, scalars `u₁ ≠ u₂`) on a positively oriented
   canonical transversal window `[-rho, rho]`, closing the orbit arc `[t₁, t₂]` by the straight
   segment `uIcc u₁ u₂` forms a simple planar loop `L`.  Near `x(t₂)`, the open positive half-disk
   avoids `L.trace` and connects `x(t₂ + ε)` into the positive-side component `C_pos`; positive
   normal speed `horient` + aperiodicity trap the entire forward orbit `{x(t) : t > t₂}` inside
   `C_pos`.  Symmetrically, near `x(t₁)`, the open negative half-disk puts the entire `u₁`-side ray
   of `[-rho, rho] \ uIcc u₁ u₂` into `C_neg`.  Hence every later local return `H_next` (`t₂ < H_next.time`)
   satisfies `0 < (u₂ - u₁) * (H_next.scalar - u₂)`.

3. **Unconditional Poincaré–Bendixson closure** (`canonicalPoincareBendixsonKernelBundle`):
   Combines `CRNT.Planar.canonicalFlowRegularityTarget`, `CRNT.Planar.jordanSeparationTarget`, and
   `CRNT.Planar.straightEdgeJordanSideTarget` into a zero-hypothesis `PoincareBendixsonKernelBundle`,
   discharging the full planar omega-limit classification and Lotka–Volterra CRN periodic-orbit /
   minimal-set classification unconditionally.
-/

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace CRNT
namespace Planar

/-! ## 1. Elementary 2D orthogonal decomposition and straight-edge local Jordan side -/

/-- Any vector `y : Phase2` orthogonal to a nonzero vector `w : Phase2` is a scalar multiple of any
nonzero vector `v : Phase2` orthogonal to `w`. -/
theorem eq_smul_of_inner_eq_zero_phase2 {v w y : Phase2}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : ⟪v, w⟫_ℝ = 0) (hyw : ⟪y, w⟫_ℝ = 0) :
    ∃ t : ℝ, y = t • v := by
  have hvw_c : v 0 * w 0 + v 1 * w 1 = 0 := by
    have h := hvw
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at h
    linarith
  have hyw_c : y 0 * w 0 + y 1 * w 1 = 0 := by
    have h := hyw
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at h
    linarith
  have hdet : y 0 * v 1 - y 1 * v 0 = 0 := by
    have h0 : (y 0 * v 1 - y 1 * v 0) * w 0 = 0 := by linear_combination v 1 * hyw_c - y 1 * hvw_c
    have h1 : (y 0 * v 1 - y 1 * v 0) * w 1 = 0 := by linear_combination -v 0 * hyw_c + y 0 * hvw_c
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h => hw (eq_of_coords hw0 h)
      exact (mul_eq_zero.mp h1).resolve_right hw1
    · exact (mul_eq_zero.mp h0).resolve_right hw0
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h => hv (eq_of_coords hv0 h)
    refine ⟨y 1 / v 1, eq_of_coords ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, hv0, mul_zero]
      have : y 0 * v 1 = 0 := by linear_combination hdet + y 1 * hv0
      exact (mul_eq_zero.mp this).resolve_right hv1
    · simp only [PiLp.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ (y 1) hv1).symm
  · refine ⟨y 0 / v 0, eq_of_coords ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ (y 0) hv0).symm
    · simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hv0]
      linarith

/-- If a simple planar loop `L` contains a nondegenerate straight affine segment
`edge '' uIcc a b`, then `L.trace` decomposes as `edge '' uIcc a b ∪ K` where `K` is compact
and disjoint from the open segment `edge '' uIoo a b`. -/
theorem SimplePlanarLoop.exists_compact_compl_of_straight_edge
    (L : SimplePlanarLoop) {q₀ v : Phase2} {a b : ℝ}
    (hab : a ≠ b) (hv : v ≠ 0)
    (hedge : ∀ u ∈ Set.uIcc a b, q₀ + u • v ∈ L.trace) :
    let u₁ := min a b
    let u₂ := max a b
    ∃ K : Set Phase2, IsCompact K ∧
      L.trace = ((fun u : ℝ => q₀ + u • v) '' Icc u₁ u₂) ∪ K ∧
      Disjoint K ((fun u : ℝ => q₀ + u • v) '' Ioo u₁ u₂) := by
  intro u₁ u₂
  let edge : ℝ → Phase2 := fun u => q₀ + u • v
  have hu_lt : u₁ < u₂ := by
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [u₁, u₂, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [u₁, u₂, min_eq_right h.le, max_eq_left h.le]; exact h
  have hedge_cont : Continuous edge :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hedge_inj : Function.Injective edge := by
    intro s t hst
    have hsub : (s - t) • v = 0 := by
      rw [sub_smul]
      have : s • v = t • v := add_left_cancel hst
      rw [this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have hp1_mem : edge u₁ ∈ L.trace := hedge u₁ ⟨le_rfl, hu_lt.le⟩
  have hp2_mem : edge u₂ ∈ L.trace := hedge u₂ ⟨hu_lt.le, le_rfl⟩
  have hp12_ne : edge u₁ ≠ edge u₂ := fun h => hu_lt.ne (hedge_inj h)
  obtain ⟨γ₁, γ₂, hγ₁_cont, hγ₁_inj, hγ₁0, hγ₁1, hγ₂_cont, hγ₂_inj, hγ₂0, hγ₂1, hunion, hinter⟩ :=
    L.exists_two_arcs_between hp1_mem hp2_mem hp12_ne
  -- Helper: if `edge '' Ioo u₁ u₂ ⊆ α '' Icc 0 1` for a simple arc `α` from `edge u₁` to `edge u₂`,
  -- then in fact `α '' Icc 0 1 = edge '' Icc u₁ u₂`.
  have harc_eq : ∀ (α : ℝ → Phase2), ContinuousOn α (Icc (0 : ℝ) 1) → InjOn α (Icc (0 : ℝ) 1) →
      α 0 = edge u₁ → α 1 = edge u₂ →
      edge '' Ioo u₁ u₂ ⊆ α '' Icc (0 : ℝ) 1 →
      α '' Icc (0 : ℝ) 1 = edge '' Icc u₁ u₂ := by
    intro α hα_cont hα_inj hα0 hα1 hsub_open
    have hsub : edge '' Icc u₁ u₂ ⊆ α '' Icc (0 : ℝ) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu1
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hα0⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hu2
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hα1⟩
        · exact hsub_open ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine subset_antisymm ?_ hsub
    -- Suppose some `t₀ ∈ Ioo 0 1` had `α t₀ ∉ edge '' Icc u₁ u₂`.
    -- Then `α '' [0, t₀)` and `α '' (t₀, 1]` are disjoint relatively closed sets covering `edge '' [u₁, u₂]`,
    -- contradicting connectedness of `edge '' [u₁, u₂]`!
    rintro p ⟨t₀, ht₀, rfl⟩
    by_contra hnot
    have ht₀_gt0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h => hnot ⟨u₁, ⟨le_rfl, hu_lt.le⟩, by rw [← h, hα0]⟩
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hnot ⟨u₂, ⟨hu_lt.le, le_rfl⟩, by rw [h, hα1]⟩
    let C₁ : Set Phase2 := α '' Icc (0 : ℝ) t₀
    let C₂ : Set Phase2 := α '' Icc t₀ (1 : ℝ)
    have hC₁_cl : IsClosed C₁ := (isCompact_Icc.image_of_continuousOn
      (hα_cont.mono (Icc_subset_Icc_right ht₀.2))).isClosed
    have hC₂_cl : IsClosed C₂ := (isCompact_Icc.image_of_continuousOn
      (hα_cont.mono (Icc_subset_Icc_left ht₀.1))).isClosed
    have hE_conn : IsPreconnected (edge '' Icc u₁ u₂) := isPreconnected_Icc.image _ hedge_cont.continuousOn
    have hE_sub : edge '' Icc u₁ u₂ ⊆ C₂ᶜ ∪ C₁ᶜ := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := hsub hx
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · left; rintro ⟨s, hs, hseq⟩
        have := hα_inj ⟨ht₀.1.trans hs.1, hs.2⟩ ht hseq
        linarith [hs.1]
      · exact absurd hx hnot
      · right; rintro ⟨s, hs, hseq⟩
        have := hα_inj ⟨hs.1, hs.2.trans ht₀.2⟩ ht hseq
        linarith [hs.2]
    have hne1 : ((edge '' Icc u₁ u₂) ∩ C₂ᶜ).Nonempty := by
      refine ⟨edge u₁, ⟨u₁, ⟨le_rfl, hu_lt.le⟩, rfl⟩, ?_⟩
      rintro ⟨s, hs, hseq⟩
      have := hα_inj ⟨ht₀.1.trans hs.1, hs.2⟩ ⟨le_rfl, zero_le_one⟩ (hseq.trans hα0.symm)
      linarith [hs.1]
    have hne2 : ((edge '' Icc u₁ u₂) ∩ C₁ᶜ).Nonempty := by
      refine ⟨edge u₂, ⟨u₂, ⟨hu_lt.le, le_rfl⟩, rfl⟩, ?_⟩
      rintro ⟨s, hs, hseq⟩
      have := hα_inj ⟨hs.1, hs.2.trans ht₀.2⟩ ⟨zero_le_one, le_rfl⟩ (hseq.trans hα1.symm)
      linarith [hs.2]
    obtain ⟨x, hxE, hxnot2, hxnot1⟩ := hE_conn C₂ᶜ C₁ᶜ hC₂_cl.isOpen_compl hC₁_cl.isOpen_compl hE_sub hne1 hne2
    obtain ⟨t, ht, rfl⟩ := hsub hxE
    rcases le_total t t₀ with hle | hge
    · exact hxnot1 ⟨t, ⟨ht.1, hle⟩, rfl⟩
    · exact hxnot2 ⟨t, ⟨hge, ht.2⟩, rfl⟩
  -- Connectedness of `edge '' Ioo u₁ u₂` forces it entirely into `γ₁ '' Icc 0 1` or `γ₂ '' Icc 0 1`.
  let K₁ : Set Phase2 := γ₁ '' Icc (0 : ℝ) 1
  let K₂ : Set Phase2 := γ₂ '' Icc (0 : ℝ) 1
  have hK₁_comp : IsCompact K₁ := isCompact_Icc.image_of_continuousOn hγ₁_cont
  have hK₂_comp : IsCompact K₂ := isCompact_Icc.image_of_continuousOn hγ₂_cont
  have hopen_sub_trace : edge '' Ioo u₁ u₂ ⊆ L.trace := by
    rintro _ ⟨u, hu, rfl⟩
    exact hedge u ⟨hu.1.le, hu.2.le⟩
  have hopen_disj_ends : ∀ x ∈ edge '' Ioo u₁ u₂, x ≠ edge u₁ ∧ x ≠ edge u₂ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨fun h => hu.1.ne' (hedge_inj h), fun h => hu.2.ne (hedge_inj h)⟩
  have hopen_side : edge '' Ioo u₁ u₂ ⊆ K₁ ∨ edge '' Ioo u₁ u₂ ⊆ K₂ := by
    have hconn : IsPreconnected (edge '' Ioo u₁ u₂) := isPreconnected_Ioo.image _ hedge_cont.continuousOn
    have hcov : edge '' Ioo u₁ u₂ ⊆ K₂ᶜ ∪ K₁ᶜ := by
      intro x hx
      by_contra hnot
      obtain ⟨hnot2, hnot1⟩ := not_or.mp hnot
      have hmem : x ∈ K₁ ∩ K₂ := ⟨not_not.mp hnot1, not_not.mp hnot2⟩
      rw [hinter] at hmem
      rcases hmem with h1 | h2
      · exact (hopen_disj_ends x hx).1 h1
      · exact (hopen_disj_ends x hx).2 h2
    by_cases h1 : ((edge '' Ioo u₁ u₂) ∩ K₂ᶜ).Nonempty
    · by_cases h2 : ((edge '' Ioo u₁ u₂) ∩ K₁ᶜ).Nonempty
      · obtain ⟨x, hxE, hxnot2, hxnot1⟩ :=
          hconn K₂ᶜ K₁ᶜ hK₂_comp.isClosed.isOpen_compl hK₁_comp.isClosed.isOpen_compl hcov h1 h2
        have hmem : x ∈ K₁ ∪ K₂ := by dsimp only [K₁, K₂]; rw [hunion]; exact hopen_sub_trace hxE
        exact (hmem.elim hxnot1 hxnot2).elim
      · left
        intro x hx
        by_contra hxnot1
        exact h2 ⟨x, hx, hxnot1⟩
    · right
      intro x hx
      by_contra hxnot2
      exact h1 ⟨x, hx, hxnot2⟩
  rcases hopen_side with hsub1 | hsub2
  · have hK₁_eq : K₁ = edge '' Icc u₁ u₂ := harc_eq γ₁ hγ₁_cont hγ₁_inj hγ₁0 hγ₁1 hsub1
    refine ⟨K₂, hK₂_comp, ?_, ?_⟩
    · rw [← hunion]; exact congrArg (· ∪ K₂) hK₁_eq
    · rw [Set.disjoint_left]
      intro x hxK₂ hxopen
      have hxK₁ : x ∈ K₁ := hsub1 hxopen
      have hmem : x ∈ K₁ ∩ K₂ := ⟨hxK₁, hxK₂⟩
      rw [hinter] at hmem
      rcases hmem with h1 | h2
      · exact (hopen_disj_ends x hxopen).1 h1
      · exact (hopen_disj_ends x hxopen).2 h2
  · have hK₂_eq : K₂ = edge '' Icc u₁ u₂ := harc_eq γ₂ hγ₂_cont hγ₂_inj hγ₂0 hγ₂1 hsub2
    refine ⟨K₁, hK₁_comp, ?_, ?_⟩
    · rw [← hunion, union_comm]; exact congrArg (· ∪ K₁) hK₂_eq
    · rw [Set.disjoint_left]
      intro x hxK₁ hxopen
      have hxK₂ : x ∈ K₂ := hsub2 hxopen
      have hmem : x ∈ K₁ ∩ K₂ := ⟨hxK₁, hxK₂⟩
      rw [hinter] at hmem
      rcases hmem with h1 | h2
      · exact (hopen_disj_ends x hxopen).1 h1
      · exact (hopen_disj_ends x hxopen).2 h2

/-- **Proof of `BasicStraightEdgeJordanSideTarget`**: every straight affine segment in a Jordan
loop has a consistent local interior/exterior side along its relative interior. -/
theorem basicStraightEdgeJordanSideTarget : BasicStraightEdgeJordanSideTarget := by
  intro L J q₀ v w a b hab hv hw hvw hedge
  let u₁ := min a b
  let u₂ := max a b
  let edge : ℝ → Phase2 := fun u => q₀ + u • v
  let ncoord : Phase2 → ℝ := fun x => ⟪x - q₀, w⟫_ℝ
  have hu_lt : u₁ < u₂ := by
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [u₁, u₂, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [u₁, u₂, min_eq_right h.le, max_eq_left h.le]; exact h
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hncoord_edge : ∀ u : ℝ, ncoord (edge u) = 0 := fun u => by
    dsimp only [ncoord, edge]
    rw [add_sub_cancel_left, real_inner_smul_left, hvw, mul_zero]
  have hncoord_cont : Continuous ncoord :=
    (continuous_id.sub continuous_const).inner continuous_const
  obtain ⟨K, hK_comp, htrace_eq, hK_disj⟩ :=
    L.exists_compact_compl_of_straight_edge hab hv hedge
  -- Local ball around `edge u` (`u ∈ Ioo u₁ u₂`) avoiding `K` and containing only `edge '' Ioo u₁ u₂`
  -- on `{ncoord = 0}`.
  have hball_clean : ∀ u ∈ Ioo u₁ u₂, ∃ r > (0 : ℝ),
      Disjoint (ball (edge u) r) K ∧
      (∀ x ∈ ball (edge u) r, x ∈ L.trace ↔ ncoord x = 0) := by
    intro u hu
    have hu_notK : edge u ∉ K := fun hK =>
      Set.disjoint_left.mp hK_disj hK ⟨u, hu, rfl⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl (edge u) hu_notK
    let r : ℝ := min r₁ (min (u - u₁) (u₂ - u) * ‖v‖)
    have hr_pos : 0 < r := lt_min hr₁_pos (mul_pos (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)) hv_pos)
    refine ⟨r, hr_pos, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxB hxK
      exact hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hxB) hxK
    · intro x hxB
      constructor
      · intro hxL
        rw [htrace_eq] at hxL
        rcases hxL with ⟨s, _, rfl⟩ | hxK
        · exact hncoord_edge s
        · exact absurd hxK (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hxB))
      · intro hzero
        obtain ⟨t, ht⟩ := eq_smul_of_inner_eq_zero_phase2 hv hw hvw hzero
        have hx_eq : x = edge t := by
          dsimp only [edge]
          exact eq_add_of_sub_eq' ht
        have hdist : |t - u| * ‖v‖ < r := by
          have h1 : dist x (edge u) < r := hxB
          rw [hx_eq, dist_eq_norm] at h1
          have hsub : edge t - edge u = (t - u) • v := by
            dsimp only [edge]; rw [sub_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs] at h1
          exact h1
        have hlt_min : |t - u| < min (u - u₁) (u₂ - u) := by
          have hle : r ≤ min (u - u₁) (u₂ - u) * ‖v‖ := min_le_right _ _
          have hmul : |t - u| * ‖v‖ < min (u - u₁) (u₂ - u) * ‖v‖ := lt_of_lt_of_le hdist hle
          exact lt_of_mul_lt_mul_right hmul hv_pos.le
        have ht_mem : t ∈ Ioo u₁ u₂ := by
          have habs := abs_lt.mp hlt_min
          exact ⟨by linarith [min_le_left (u - u₁) (u₂ - u)],
                 by linarith [min_le_right (u - u₁) (u₂ - u)]⟩
        rw [hx_eq]
        exact hedge t ⟨ht_mem.1.le, ht_mem.2.le⟩
  -- At every `u ∈ Ioo u₁ u₂`, there is a local sign `σ ∈ {1, -1}` and radius `r > 0` separating the
  -- two open half-disks into `J.interior` and `J.exterior`.
  have hlocal : ∀ u ∈ Ioo u₁ u₂, ∃ (σ : ℝ) (r : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < r ∧
      (∀ x ∈ ball (edge u) r, x ∈ J.interior ↔ 0 < σ * ncoord x) ∧
      (∀ x ∈ ball (edge u) r, x ∈ J.exterior ↔ σ * ncoord x < 0) := by
    intro u hu
    obtain ⟨r, hr_pos, _, htrace_iff⟩ := hball_clean u hu
    let Hpos : Set Phase2 := ball (edge u) r ∩ {x | 0 < ncoord x}
    let Hneg : Set Phase2 := ball (edge u) r ∩ {x | ncoord x < 0}
    have hHpos_conv : Convex ℝ Hpos := by
      refine (convex_ball (edge u) r).inter fun x hx y hy a b ha hb hab => ?_
      change 0 < ⟪x - q₀, w⟫_ℝ at hx
      change 0 < ⟪y - q₀, w⟫_ℝ at hy
      change 0 < ⟪(a • x + b • y) - q₀, w⟫_ℝ
      have hrew : (a • x + b • y) - q₀ = a • (x - q₀) + b • (y - q₀) := by
        have hq : q₀ = (a + b) • q₀ := by rw [hab, one_smul]
        conv_lhs => rw [hq]
        rw [add_smul, smul_sub, smul_sub]; abel
      rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    have hHneg_conv : Convex ℝ Hneg := by
      refine (convex_ball (edge u) r).inter fun x hx y hy a b ha hb hab => ?_
      change ⟪x - q₀, w⟫_ℝ < 0 at hx
      change ⟪y - q₀, w⟫_ℝ < 0 at hy
      change ⟪(a • x + b • y) - q₀, w⟫_ℝ < 0
      have hrew : (a • x + b • y) - q₀ = a • (x - q₀) + b • (y - q₀) := by
        have hq : q₀ = (a + b) • q₀ := by rw [hab, one_smul]
        conv_lhs => rw [hq]
        rw [add_smul, smul_sub, smul_sub]; abel
      rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    let p_plus : Phase2 := edge u + (r / (2 * ‖w‖)) • w
    let p_minus : Phase2 := edge u - (r / (2 * ‖w‖)) • w
    have hp_plus_mem : p_plus ∈ Hpos := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hsub : p_plus - edge u = (r / (2 * ‖w‖)) • w := by dsimp only [p_plus]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
        linarith
      · change 0 < ⟪p_plus - q₀, w⟫_ℝ
        have hsub : p_plus - q₀ = (edge u - q₀) + (r / (2 * ‖w‖)) • w := by dsimp only [p_plus]; abel
        rw [hsub, inner_add_left, show ⟪edge u - q₀, w⟫_ℝ = 0 from hncoord_edge u, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity
    have hp_minus_mem : p_minus ∈ Hneg := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hsub : p_minus - edge u = -((r / (2 * ‖w‖)) • w) := by dsimp only [p_minus]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
        linarith
      · change ⟪p_minus - q₀, w⟫_ℝ < 0
        have hsub : p_minus - q₀ = (edge u - q₀) - (r / (2 * ‖w‖)) • w := by dsimp only [p_minus]; abel
        rw [hsub, inner_sub_left, show ⟪edge u - q₀, w⟫_ℝ = 0 from hncoord_edge u, zero_sub,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        have : 0 < r / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
        linarith
    have hHpos_sub : Hpos ⊆ J.interior ∪ J.exterior := fun x hx => by
      have hnotL : x ∉ L.trace := fun h => (ne_of_gt hx.2) ((htrace_iff x hx.1).mp h)
      have hcov := J.cover ▸ mem_univ x
      rcases hcov with (h | h) | h
      · exact Or.inl h
      · exact absurd h hnotL
      · exact Or.inr h
    have hHneg_sub : Hneg ⊆ J.interior ∪ J.exterior := fun x hx => by
      have hnotL : x ∉ L.trace := fun h => (ne_of_lt hx.2) ((htrace_iff x hx.1).mp h)
      have hcov := J.cover ▸ mem_univ x
      rcases hcov with (h | h) | h
      · exact Or.inl h
      · exact absurd h hnotL
      · exact Or.inr h
    have hHpos_side : Hpos ⊆ J.interior ∨ Hpos ⊆ J.exterior := by
      rcases hHpos_sub hp_plus_mem with h | h
      · left; exact hHpos_conv.isPreconnected.subset_left_of_subset_union J.interior_open J.exterior_open
          J.disjoint_components hHpos_sub ⟨p_plus, hp_plus_mem, h⟩
      · right; exact hHpos_conv.isPreconnected.subset_right_of_subset_union J.interior_open J.exterior_open
          J.disjoint_components hHpos_sub ⟨p_plus, hp_plus_mem, h⟩
    have hHneg_side : Hneg ⊆ J.interior ∨ Hneg ⊆ J.exterior := by
      rcases hHneg_sub hp_minus_mem with h | h
      · left; exact hHneg_conv.isPreconnected.subset_left_of_subset_union J.interior_open J.exterior_open
          J.disjoint_components hHneg_sub ⟨p_minus, hp_minus_mem, h⟩
      · right; exact hHneg_conv.isPreconnected.subset_right_of_subset_union J.interior_open J.exterior_open
          J.disjoint_components hHneg_sub ⟨p_minus, hp_minus_mem, h⟩
    -- Both `J.interior` and `J.exterior` meet `ball (edge u) r` because `edge u ∈ L.trace = frontier`.
    have hedge_u_trace : edge u ∈ L.trace := hedge u ⟨hu.1.le, hu.2.le⟩
    obtain ⟨xi, hxi_ball, hxi_int⟩ := _root_.mem_closure_iff.mp
      (J.frontier_interior.symm ▸ hedge_u_trace).1 (ball (edge u) r) isOpen_ball (mem_ball_self hr_pos)
    obtain ⟨xe, hxe_ball, hxe_ext⟩ := _root_.mem_closure_iff.mp
      (J.frontier_exterior.symm ▸ hedge_u_trace).1 (ball (edge u) r) isOpen_ball (mem_ball_self hr_pos)
    rcases hHpos_side with hpos_int | hpos_ext <;> rcases hHneg_side with hneg_int | hneg_ext
    · -- Both half-disks in `J.interior`: contradicts `xe ∈ J.exterior ∩ ball`!
      exfalso
      have hne0 : ncoord xe ≠ 0 := fun h0 =>
        Set.disjoint_left.mp J.disjoint_exterior_trace hxe_ext ((htrace_iff xe hxe_ball).mpr h0)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Set.disjoint_left.mp J.disjoint_components (hneg_int ⟨hxe_ball, hlt⟩) hxe_ext
      · exact Set.disjoint_left.mp J.disjoint_components (hpos_int ⟨hxe_ball, hgt⟩) hxe_ext
    · refine ⟨1, r, Or.inl rfl, hr_pos, ?_, ?_⟩
      · intro x hxB
        constructor
        · intro hxI
          have hne0 : ncoord x ≠ 0 := fun h0 =>
            Set.disjoint_left.mp J.disjoint_interior_trace hxI ((htrace_iff x hxB).mpr h0)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact absurd (hneg_ext ⟨hxB, hlt⟩) (Set.disjoint_left.mp J.disjoint_components hxI)
          · simpa using hgt
        · intro hpos
          exact hpos_int ⟨hxB, by simpa using hpos⟩
      · intro x hxB
        constructor
        · intro hxE
          have hne0 : ncoord x ≠ 0 := fun h0 =>
            Set.disjoint_left.mp J.disjoint_exterior_trace hxE ((htrace_iff x hxB).mpr h0)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · simpa using hlt
          · exact absurd hxE (Set.disjoint_left.mp J.disjoint_components (hpos_int ⟨hxB, hgt⟩))
        · intro hneg
          exact hneg_ext ⟨hxB, by simpa using hneg⟩
    · refine ⟨-1, r, Or.inr rfl, hr_pos, ?_, ?_⟩
      · intro x hxB
        constructor
        · intro hxI
          have hne0 : ncoord x ≠ 0 := fun h0 =>
            Set.disjoint_left.mp J.disjoint_interior_trace hxI ((htrace_iff x hxB).mpr h0)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · simp only [neg_one_mul, Left.neg_pos_iff]; exact hlt
          · exact absurd (hpos_ext ⟨hxB, hgt⟩) (Set.disjoint_left.mp J.disjoint_components hxI)
        · intro hpos
          exact hneg_int ⟨hxB, by change ncoord x < 0; linarith⟩
      · intro x hxB
        constructor
        · intro hxE
          have hne0 : ncoord x ≠ 0 := fun h0 =>
            Set.disjoint_left.mp J.disjoint_exterior_trace hxE ((htrace_iff x hxB).mpr h0)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact absurd hxE (Set.disjoint_left.mp J.disjoint_components (hneg_int ⟨hxB, hlt⟩))
          · linarith
        · intro hneg
          exact hpos_ext ⟨hxB, by change 0 < ncoord x; linarith⟩
    · -- Both half-disks in `J.exterior`: contradicts `xi ∈ J.interior ∩ ball`!
      exfalso
      have hne0 : ncoord xi ≠ 0 := fun h0 =>
        Set.disjoint_left.mp J.disjoint_interior_trace hxi_int ((htrace_iff xi hxi_ball).mpr h0)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Set.disjoint_left.mp J.disjoint_components hxi_int (hneg_ext ⟨hxi_ball, hlt⟩)
      · exact Set.disjoint_left.mp J.disjoint_components hxi_int (hpos_ext ⟨hxi_ball, hgt⟩)
  -- Connectedness of `Ioo u₁ u₂` makes the local sign globally constant!
  let Upos : Set ℝ := {u : ℝ | ∃ r > (0 : ℝ),
    (∀ x ∈ ball (edge u) r, x ∈ J.interior ↔ 0 < ncoord x) ∧
    (∀ x ∈ ball (edge u) r, x ∈ J.exterior ↔ ncoord x < 0)}
  let Uneg : Set ℝ := {u : ℝ | ∃ r > (0 : ℝ),
    (∀ x ∈ ball (edge u) r, x ∈ J.interior ↔ ncoord x < 0) ∧
    (∀ x ∈ ball (edge u) r, x ∈ J.exterior ↔ 0 < ncoord x)}
  have hUpos_open : IsOpen Upos := by
    rw [Metric.isOpen_iff]
    rintro u ⟨r, hr_pos, hi, he⟩
    refine ⟨r / (2 * ‖v‖), by positivity, fun u' hu' => ?_⟩
    have hdist : dist (edge u') (edge u) < r / 2 := by
      rw [dist_eq_norm]
      have hsub : edge u' - edge u = (u' - u) • v := by dsimp only [edge]; rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have h1 : |u' - u| < r / (2 * ‖v‖) := by simpa [Metric.mem_ball, Real.dist_eq] using hu'
      calc |u' - u| * ‖v‖ < (r / (2 * ‖v‖)) * ‖v‖ := mul_lt_mul_of_pos_right h1 hv_pos
        _ = r / 2 := by field_simp
    refine ⟨r / 2, half_pos hr_pos, fun x hx => ?_, fun x hx => ?_⟩
    · exact hi x (lt_of_le_of_lt (dist_triangle x (edge u') (edge u)) (by rw [mem_ball] at hx; linarith))
    · exact he x (lt_of_le_of_lt (dist_triangle x (edge u') (edge u)) (by rw [mem_ball] at hx; linarith))
  have hUneg_open : IsOpen Uneg := by
    rw [Metric.isOpen_iff]
    rintro u ⟨r, hr_pos, hi, he⟩
    refine ⟨r / (2 * ‖v‖), by positivity, fun u' hu' => ?_⟩
    have hdist : dist (edge u') (edge u) < r / 2 := by
      rw [dist_eq_norm]
      have hsub : edge u' - edge u = (u' - u) • v := by dsimp only [edge]; rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have h1 : |u' - u| < r / (2 * ‖v‖) := by simpa [Metric.mem_ball, Real.dist_eq] using hu'
      calc |u' - u| * ‖v‖ < (r / (2 * ‖v‖)) * ‖v‖ := mul_lt_mul_of_pos_right h1 hv_pos
        _ = r / 2 := by field_simp
    refine ⟨r / 2, half_pos hr_pos, fun x hx => ?_, fun x hx => ?_⟩
    · exact hi x (lt_of_le_of_lt (dist_triangle x (edge u') (edge u)) (by rw [mem_ball] at hx; linarith))
    · exact he x (lt_of_le_of_lt (dist_triangle x (edge u') (edge u)) (by rw [mem_ball] at hx; linarith))
  have hU_disj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]
    rintro u ⟨r₁, hr₁, hi₁, _⟩ ⟨r₂, hr₂, _, he₂⟩
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let p : Phase2 := edge u + (r / (2 * ‖w‖)) • w
    have hp_dist : dist p (edge u) < r := by
      rw [dist_eq_norm]
      have hsub : p - edge u = (r / (2 * ‖w‖)) • w := by dsimp only [p]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
      linarith
    have hp_pos : 0 < ncoord p := by
      change 0 < ⟪p - q₀, w⟫_ℝ
      have hsub : p - q₀ = (edge u - q₀) + (r / (2 * ‖w‖)) • w := by dsimp only [p]; abel
      rw [hsub, inner_add_left, show ⟪edge u - q₀, w⟫_ℝ = 0 from hncoord_edge u, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    exact Set.disjoint_left.mp J.disjoint_components
      ((hi₁ p (lt_of_lt_of_le hp_dist (min_le_left _ _))).mpr hp_pos)
      ((he₂ p (lt_of_lt_of_le hp_dist (min_le_right _ _))).mpr hp_pos)
  have hU_cov : Ioo u₁ u₂ ⊆ Upos ∪ Uneg := by
    intro u hu
    obtain ⟨σ, r, hσ, hr_pos, hi, he⟩ := hlocal u hu
    rcases hσ with rfl | rfl
    · left; exact ⟨r, hr_pos, fun x hx => by simpa using hi x hx, fun x hx => by simpa using he x hx⟩
    · right
      refine ⟨r, hr_pos, fun x hx => ?_, fun x hx => ?_⟩
      · simpa [neg_one_mul, Left.neg_pos_iff] using hi x hx
      · simpa [neg_one_mul, neg_lt_zero] using he x hx
  let u_mid : ℝ := (u₁ + u₂) / 2
  have hu_mid : u_mid ∈ Ioo u₁ u₂ := ⟨by dsimp only [u_mid]; linarith, by dsimp only [u_mid]; linarith⟩
  rcases hU_cov hu_mid with hmid_pos | hmid_neg
  · have hall : Ioo u₁ u₂ ⊆ Upos :=
      isPreconnected_Ioo.subset_left_of_subset_union hUpos_open hUneg_open hU_disj hU_cov
        ⟨u_mid, hu_mid, hmid_pos⟩
    refine ⟨{
      sign := 1
      sign_sq := by norm_num
      edge_in_trace := hedge
      coord_edge := hncoord_edge
      local_side := fun u hu => ?_ }⟩
    have hu' : u ∈ Ioo u₁ u₂ := by simpa [Set.uIoo, u₁, u₂] using hu
    obtain ⟨r, hr_pos, hi, he⟩ := hall hu'
    exact ⟨ball (edge u) r, ball_mem_nhds _ hr_pos,
      fun x hx => by simpa using hi x hx, fun x hx => by simpa using he x hx⟩
  · have hall : Ioo u₁ u₂ ⊆ Uneg :=
      isPreconnected_Ioo.subset_right_of_subset_union hUpos_open hUneg_open hU_disj hU_cov
        ⟨u_mid, hu_mid, hmid_neg⟩
    refine ⟨{
      sign := -1
      sign_sq := by norm_num
      edge_in_trace := hedge
      coord_edge := hncoord_edge
      local_side := fun u hu => ?_ }⟩
    have hu' : u ∈ Ioo u₁ u₂ := by simpa [Set.uIoo, u₁, u₂] using hu
    obtain ⟨r, hr_pos, hi, he⟩ := hall hu'
    refine ⟨ball (edge u) r, ball_mem_nhds _ hr_pos, fun x hx => ?_, fun x hx => ?_⟩
    · simpa [neg_one_mul, Left.neg_pos_iff] using hi x hx
    · simpa [neg_one_mul, neg_lt_zero] using he x hx

/-! ## 2. Oriented crossing monotonicity for consecutive local crossings -/

/-- **Master Jordan trapping lemma for consecutive local crossings**:
given any consecutive local crossings `A` (`t₁ < t₂`, scalars `u₁, u₂ ∈ [-rho, rho]`) of an
aperiodic `C¹` planar trajectory on a positively oriented canonical transversal window `[-rho, rho]`,
**every** later local return `H` (`t₂ < H.time`) lies strictly beyond `u₂` on the same side as `u₂`
is of `u₁`: `0 < (u₂ - u₁) * (H.scalar - u₂)`. -/
theorem consecutiveCrossings_laterReturn_same_sign
    (hJordan : SimplePlanarLoop.JordanSeparationTarget)
    (hside : BasicStraightEdgeJordanSideTarget)
    {field : Phase2 → Phase2} {D : FlowTrappingData field}
    {q : Phase2} {rho : ℝ}
    (hsmooth : ContDiff ℝ 1 field) (hne : field q ≠ 0)
    (horient : ∀ u ∈ Set.Icc (-rho) rho,
      0 < ⟪field (canonicalSectionPoint field q u), field q⟫_ℝ)
    (haper : ¬ HasPeriodicTrajectoryThrough field q)
    (A : ConsecutiveLocalCrossings D q rho)
    (H : LocalCanonicalReturn D q rho) (htime : A.second.time < H.time) :
    0 < (A.second.scalar - A.first.scalar) * (H.scalar - A.second.scalar) := by
  have hscalar_ne : A.first.scalar ≠ A.second.scalar := A.scalar_ne hsmooth hne haper
  let L : SimplePlanarLoop := A.toSimplePlanarLoop hsmooth hne haper
  obtain ⟨J⟩ := hJordan L
  have hedge_sub : ∀ u ∈ Set.uIcc A.first.scalar A.second.scalar,
      q + u • quarterTurn (field q) ∈ L.trace := fun u hu =>
    A.closingEdge_subset_trace hsmooth hne haper ⟨u, hu, rfl⟩
  obtain ⟨S⟩ := hside L J q (quarterTurn (field q)) (field q) A.first.scalar A.second.scalar
    hscalar_ne (quarterTurn_ne_zero hne) hne (real_inner_quarterTurn_self (field q)) hedge_sub
  -- Split `L.traceᶜ` into the positive-side component `Cpos` and negative-side component `Cneg`.
  have hsign_cases : S.sign = 1 ∨ S.sign = -1 := sq_eq_one_iff.mp S.sign_sq
  let Cpos : Set Phase2 := if S.sign = 1 then J.interior else J.exterior
  let Cneg : Set Phase2 := if S.sign = 1 then J.exterior else J.interior
  have hCpos_open : IsOpen Cpos := by dsimp only [Cpos]; split_ifs <;> [exact J.interior_open; exact J.exterior_open]
  have hCneg_open : IsOpen Cneg := by dsimp only [Cneg]; split_ifs <;> [exact J.exterior_open; exact J.interior_open]
  have hCpos_disj_L : Disjoint Cpos L.trace := by
    dsimp only [Cpos]; split_ifs <;> [exact J.disjoint_interior_trace; exact J.disjoint_exterior_trace]
  have hCneg_disj_L : Disjoint Cneg L.trace := by
    dsimp only [Cneg]; split_ifs <;> [exact J.disjoint_exterior_trace; exact J.disjoint_interior_trace]
  have hC_disj : Disjoint Cpos Cneg := by
    dsimp only [Cpos, Cneg]; split_ifs <;> [exact J.disjoint_components; exact J.disjoint_components.symm]
  have hC_cover : Cpos ∪ L.trace ∪ Cneg = Set.univ := by
    dsimp only [Cpos, Cneg]
    split_ifs
    · exact J.cover
    · ext x; have := J.cover ▸ mem_univ x; simp only [mem_union, mem_univ, iff_true] at this ⊢; tauto
  have hCpos_front : frontier Cpos = L.trace := by
    dsimp only [Cpos]; split_ifs <;> [exact J.frontier_interior; exact J.frontier_exterior]
  have hlocal_pos : ∀ u ∈ Set.uIoo A.first.scalar A.second.scalar,
      ∃ U ∈ 𝓝 (canonicalSectionPoint field q u),
        (∀ x ∈ U, x ∈ Cpos ↔ 0 < canonicalSectionCoord field q x) ∧
        (∀ x ∈ U, x ∈ Cneg ↔ canonicalSectionCoord field q x < 0) := by
    intro u hu
    obtain ⟨U, hU, hI, hE⟩ := S.local_side u hu
    refine ⟨U, hU, ?_, ?_⟩
    · rcases hsign_cases with h1 | hneg
      · dsimp only [Cpos]; rw [ite_eq_left h1]
        intro x hx; simpa [h1, canonicalSectionCoord] using hI x hx
      · dsimp only [Cpos]; rw [ite_eq_right (by linarith : S.sign ≠ 1)]
        intro x hx; simpa [hneg, canonicalSectionCoord, neg_one_mul, neg_lt_zero] using hE x hx
    · rcases hsign_cases with h1 | hneg
      · dsimp only [Cneg]; rw [ite_eq_left h1]
        intro x hx; simpa [h1, canonicalSectionCoord] using hE x hx
      · dsimp only [Cneg]; rw [ite_eq_right (by linarith : S.sign ≠ 1)]
        intro x hx; simpa [hneg, canonicalSectionCoord, neg_one_mul, Left.neg_pos_iff] using hI x hx
  -- Helper: every point of `L.trace` is either on the orbit arc `[t₁, t₂]` or on the closing edge.
  have hL_cases : ∀ x ∈ L.trace,
      (∃ t ∈ Icc A.first.time A.second.time, D.trajectory q t = x) ∨
      (∃ u ∈ Set.uIcc A.first.scalar A.second.scalar, canonicalSectionPoint field q u = x) := by
    rintro x ⟨s, hs, rfl⟩
    by_cases hlt : s < 1 / 2
    · left
      have ht := A.orbitTime_mem_Ico ⟨hs.1, lt_of_lt_of_le hlt (by norm_num)⟩ hlt
      refine ⟨A.orbitTime s, ⟨ht.1, ht.2.le⟩, ?_⟩
      change D.trajectory q (A.orbitTime s) = A.loopCurve s
      rw [ConsecutiveLocalCrossings.loopCurve, ite_eq_left hlt]
    · right
      have hu := A.edgeScalar_mem_between ⟨by linarith, hs.2⟩
      refine ⟨A.edgeScalar s, hu, ?_⟩
      change canonicalSectionPoint field q (A.edgeScalar s) = A.loopCurve s
      rw [ConsecutiveLocalCrossings.loopCurve, ite_eq_right hlt]
  have htraj_cont : Continuous (D.trajectory q) :=
    continuous_iff_continuousAt.mpr fun t => (D.trajectory_solution q t).continuousAt
  have hspeed_cont : Continuous (fun t : ℝ => ⟪field (D.trajectory q t), field q⟫_ℝ) :=
    (hsmooth.continuous.comp htraj_cont).inner continuous_const
  have hfq_pos : 0 < ‖field q‖ := norm_pos_iff.mpr hne
  -- Step A: Near `p₂ = x(t₂)`, the positive open half-disk avoids `L.trace` and lies in `Cpos`,
  -- putting `x(t)` in `Cpos` for all `t ∈ (t₂, t₂ + ε]`.
  let t₁ := A.first.time
  let t₂ := A.second.time
  let u₁ := A.first.scalar
  let u₂ := A.second.scalar
  let p₁ := canonicalSectionPoint field q u₁
  let p₂ := canonicalSectionPoint field q u₂
  have hspeed2 : 0 < ⟪field (D.trajectory q t₂), field q⟫_ℝ := by
    rw [A.second.hit]; exact horient u₂ A.second.scalar_mem
  obtain ⟨δ₂', hδ₂'_pos, hδ₂'⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt hspeed_cont.continuousAt hspeed2)
  let δ₂ : ℝ := min (δ₂' / 2) ((t₂ - t₁) / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₂'_pos) (half_pos (sub_pos.mpr A.ordered))
  have hmono2 : StrictMonoOn (sectionCrossingFunction D q) (Icc (t₂ - δ₂) (t₂ + δ₂)) := by
    refine strictMonoOn_sectionCrossingFunction D q fun t ht => hδ₂' ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ₂ ≤ δ₂' / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hzero2 : sectionCrossingFunction D q t₂ = 0 := by
    rw [sectionCrossingFunction_eq_zero_iff, A.second.hit]
    exact canonicalSectionPoint_mem field q u₂
  have hfar2_comp : IsCompact (D.trajectory q '' Icc t₁ (t₂ - δ₂)) :=
    isCompact_Icc.image htraj_cont
  have hp2_not_far2 : p₂ ∉ D.trajectory q '' Icc t₁ (t₂ - δ₂) := by
    rintro ⟨t, ht, hteq⟩
    have hle : t ≤ t₂ := by linarith [ht.2]
    have hEq := A.orbitArc_injective hsmooth hne haper ⟨ht.1, hle⟩ ⟨A.ordered.le, le_rfl⟩
      (hteq.trans A.second.hit.symm)
    linarith [ht.2]
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hfar2_comp.isClosed.isOpen_compl p₂ hp2_not_far2
  let H2pos : Set Phase2 := ball p₂ r₂ ∩ {x | 0 < canonicalSectionCoord field q x}
  have hH2_conv : Convex ℝ H2pos := by
    refine (convex_ball p₂ r₂).inter fun x hx y hy a b ha hb hab => ?_
    change 0 < ⟪x - q, field q⟫_ℝ at hx
    change 0 < ⟪y - q, field q⟫_ℝ at hy
    change 0 < ⟪(a • x + b • y) - q, field q⟫_ℝ
    have hrew : (a • x + b • y) - q = a • (x - q) + b • (y - q) := by
      have hq : q = (a + b) • q := by rw [hab, one_smul]
      conv_lhs => rw [hq]
      rw [add_smul, smul_sub, smul_sub]; abel
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hH2_disj_L : Disjoint H2pos L.trace := by
    rw [Set.disjoint_left]
    rintro x ⟨hxB, hxpos⟩ hxL
    change 0 < canonicalSectionCoord field q x at hxpos
    rcases hL_cases x hxL with ⟨t, ht, rfl⟩ | ⟨u, _, rfl⟩
    · by_cases hlt : t ≤ t₂ - δ₂
      · exact hr₂_sub hxB ⟨t, ⟨ht.1, hlt⟩, rfl⟩
      · have ht_mem : t ∈ Icc (t₂ - δ₂) (t₂ + δ₂) := ⟨by linarith, by linarith [ht.2]⟩
        have hle0 : sectionCrossingFunction D q t ≤ 0 := by
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · exact hzero2.le
          · have hlt' := hmono2 ht_mem ⟨by linarith, by linarith⟩ ht_lt
            rw [hzero2] at hlt'; exact hlt'.le
        exact not_lt_of_ge hle0 hxpos
    · have h0 : canonicalSectionCoord field q (canonicalSectionPoint field q u) = 0 :=
        canonicalSectionPoint_mem field q u
      linarith
  have hH2_sub_Cpos : H2pos ⊆ Cpos := by
    -- Pick `u* ∈ uIoo u₁ u₂` close to `u₂` so `canonicalSectionPoint field q u* ∈ ball p₂ r₂`.
    have hqt_pos : 0 < ‖quarterTurn (field q)‖ := norm_pos_iff.mpr (quarterTurn_ne_zero hne)
    let θ : ℝ := min (1 / 2) (r₂ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖))
    have hu12_pos : 0 < |u₂ - u₁| := abs_pos.mpr (sub_ne_zero.mpr hscalar_ne.symm)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let u_star : ℝ := u₂ + θ * (u₁ - u₂)
    have hu_star_mem : u_star ∈ Set.uIoo u₁ u₂ := by
      rcases lt_or_gt_of_ne hscalar_ne with hlt | hgt
      · have hlt' : u₁ < u₂ := hlt
        simp only [Set.uIoo, min_eq_left hlt'.le, max_eq_right hlt'.le, mem_Ioo]
        exact ⟨by dsimp only [u_star]; nlinarith, by dsimp only [u_star]; nlinarith⟩
      · have hgt' : u₂ < u₁ := hgt
        simp only [Set.uIoo, min_eq_right hgt'.le, max_eq_left hgt'.le, mem_Ioo]
        exact ⟨by dsimp only [u_star]; nlinarith, by dsimp only [u_star]; nlinarith⟩
    let p_star : Phase2 := canonicalSectionPoint field q u_star
    have hp_star_ball : p_star ∈ ball p₂ (r₂ / 2) := by
      rw [mem_ball, dist_eq_norm]
      have hsub : p_star - p₂ = (θ * (u₁ - u₂)) • quarterTurn (field q) := by
        dsimp only [p_star, p₂, canonicalSectionPoint, u_star]
        rw [add_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ_pos, abs_sub_comm]
      have hθ_le : θ ≤ r₂ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖) := min_le_right _ _
      calc θ * |u₂ - u₁| * ‖quarterTurn (field q)‖
          ≤ (r₂ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖)) * |u₂ - u₁| * ‖quarterTurn (field q)‖ := by
            gcongr
        _ = r₂ / 4 := by field_simp
        _ < r₂ / 2 := by linarith
    obtain ⟨U, hU, hU_pos, _⟩ := hlocal_pos u_star hu_star_mem
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.mem_nhds_iff.mp hU
    let η : ℝ := min (r₂ / 4) (r_u / 2) / ‖field q‖
    have hη_pos : 0 < η := by positivity
    let z : Phase2 := p_star + η • field q
    have hz_U : z ∈ U := by
      apply hr_u_sub
      rw [mem_ball, dist_eq_norm]
      have hsub : z - p_star = η • field q := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc η * ‖field q‖ = min (r₂ / 4) (r_u / 2) := by dsimp only [η]; field_simp
        _ ≤ r_u / 2 := min_le_right _ _
        _ < r_u := half_lt_self hr_u_pos
    have hz_ball : z ∈ ball p₂ r₂ := by
      have h1 : dist z p_star ≤ r₂ / 4 := by
        rw [dist_eq_norm]
        have hsub : z - p_star = η • field q := by dsimp only [z]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le]
        calc η * ‖field q‖ = min (r₂ / 4) (r_u / 2) := by dsimp only [η]; field_simp
          _ ≤ r₂ / 4 := min_le_left _ _
      rw [mem_ball] at hp_star_ball ⊢
      linarith [dist_triangle z p_star p₂]
    have hz_coord : 0 < canonicalSectionCoord field q z := by
      change 0 < ⟪z - q, field q⟫_ℝ
      have hsub : z - q = (p_star - q) + η • field q := by dsimp only [z]; abel
      have hp0 : ⟪p_star - q, field q⟫_ℝ = 0 := canonicalSectionPoint_mem field q u_star
      rw [hsub, inner_add_left, hp0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    have hz_Cpos : z ∈ Cpos := (hU_pos z hz_U).mpr hz_coord
    have hH2_sub_union : H2pos ⊆ Cpos ∪ Cneg := fun x hx => by
      have hcov := hC_cover ▸ mem_univ x
      rcases hcov with (h | h) | h
      · exact Or.inl h
      · exact absurd h (Set.disjoint_left.mp hH2_disj_L hx)
      · exact Or.inr h
    exact hH2_conv.isPreconnected.subset_left_of_subset_union hCpos_open hCneg_open hC_disj
      hH2_sub_union ⟨z, ⟨hz_ball, hz_coord⟩, hz_Cpos⟩
  -- Hence `D.trajectory q t ∈ Cpos` for ALL `t > t₂`!
  have hforward_Cpos : ∀ t : ℝ, t₂ < t → D.trajectory q t ∈ Cpos := by
    obtain ⟨δ_hit, hδ_hit_pos, hδ_hit⟩ := Metric.continuousAt_iff.mp (htraj_cont.continuousAt (x := t₂)) r₂ hr₂_pos
    intro T hT
    by_contra hnot_Cpos
    let ε : ℝ := min (min (δ₂ / 2) (δ_hit / 2)) ((T - t₂) / 2)
    have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ₂_pos) (half_pos hδ_hit_pos)) (half_pos (sub_pos.mpr hT))
    have hinit_Cpos : ∀ t ∈ Ioc t₂ (t₂ + ε), D.trajectory q t ∈ Cpos := by
      intro t ht
      apply hH2_sub_Cpos
      refine ⟨?_, ?_⟩
      · have hdist : dist t t₂ < δ_hit := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have h1 : ε ≤ δ_hit / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [ht.2]
        have h := hδ_hit hdist
        rwa [A.second.hit] at h
      · have hle : ε ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have ht_mem : t ∈ Icc (t₂ - δ₂) (t₂ + δ₂) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact hzero2 ▸ hmono2 ⟨by linarith, by linarith⟩ ht_mem ht.1
    let A_exit : Set ℝ := Ici (t₂ + ε) ∩ {t : ℝ | D.trajectory q t ∉ Cpos}
    have hA_cl : IsClosed A_exit := isClosed_Ici.inter (hCpos_open.isClosed_compl.preimage htraj_cont)
    have hT_mem : T ∈ A_exit := ⟨by show t₂ + ε ≤ T; have : ε ≤ (T - t₂) / 2 := min_le_right _ _; linarith, hnot_Cpos⟩
    let t_star : ℝ := sInf A_exit
    have ht_star_mem : t_star ∈ A_exit := hA_cl.csInf_mem ⟨T, hT_mem⟩ ⟨t₂ + ε, fun _ h => h.1⟩
    have ht_star_gt : t₂ + ε < t_star := lt_of_le_of_ne ht_star_mem.1 fun heq =>
      ht_star_mem.2 (hinit_Cpos t_star ⟨by linarith [hε_pos, heq], heq.ge⟩)
    have hbefore_Cpos : ∀ t ∈ Ioo t₂ t_star, D.trajectory q t ∈ Cpos := by
      intro t ht
      by_cases hle : t ≤ t₂ + ε
      · exact hinit_Cpos t ⟨ht.1, hle⟩
      · by_contra hnot
        have hgt_eps : t₂ + ε ≤ t := le_of_not_ge hle
        exact not_lt_of_ge (csInf_le (s := A_exit) ⟨t₂ + ε, fun _ h => h.1⟩ ⟨hgt_eps, hnot⟩) ht.2
    -- `x(t_star) ∈ frontier Cpos = L.trace`.
    have hx_front : D.trajectory q t_star ∈ L.trace := by
      rw [← hCpos_front, hCpos_open.frontier_eq]
      refine ⟨?_, ht_star_mem.2⟩
      rw [_root_.mem_closure_iff]
      intro V hV_open hxV
      obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ := Metric.continuousAt_iff.mp (htraj_cont.continuousAt (x := t_star))
        (Classical.choose (Metric.isOpen_iff.mp hV_open _ hxV))
        (Classical.choose_spec (Metric.isOpen_iff.mp hV_open _ hxV)).1
      let t' : ℝ := max (t₂ + ε / 2) (t_star - δ_v / 2)
      have ht'_mem : t' ∈ Ioo t₂ t_star :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      have ht'_dist : dist t' t_star < δ_v := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_mem.2)]
        have : t_star - δ_v / 2 ≤ t' := le_max_right _ _
        linarith
      exact ⟨D.trajectory q t', (Classical.choose_spec (Metric.isOpen_iff.mp hV_open _ hxV)).2 (hδ_v ht'_dist),
        hbefore_Cpos t' ht'_mem⟩
    -- Cannot lie on the orbit arc `[t₁, t₂]` by aperiodicity; must lie on open edge `uIoo u₁ u₂`!
    rcases hL_cases _ hx_front with ⟨t', ht', hteq⟩ | ⟨u_star, hu_star, hueq⟩
    · exact haper (D.periodicTrajectory_of_selfIntersection hsmooth
        (lt_of_le_of_lt ht'.2 (by linarith)) hteq hne)
    · have hu_open : u_star ∈ Set.uIoo u₁ u₂ := by
        have hne1 : u_star ≠ u₁ := fun h => by
          rw [h, ← A.first.hit] at hueq
          exact haper (D.periodicTrajectory_of_selfIntersection hsmooth (by linarith [A.ordered]) hueq hne)
        have hne2 : u_star ≠ u₂ := fun h => by
          rw [h, ← A.second.hit] at hueq
          exact haper (D.periodicTrajectory_of_selfIntersection hsmooth (by linarith) hueq hne)
        rcases Set.mem_uIcc.mp hu_star with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : u₁ < u₂ := lt_of_lt_of_le (lt_of_le_of_ne h1 hne1.symm) h2
          simp only [Set.uIoo, min_eq_left hlt.le, max_eq_right hlt.le, mem_Ioo]
          exact ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩
        · have hgt : u₂ < u₁ := lt_of_lt_of_le (lt_of_le_of_ne h1 hne2.symm) h2
          simp only [Set.uIoo, min_eq_right hgt.le, max_eq_left hgt.le, mem_Ioo]
          exact ⟨lt_of_le_of_ne h1 hne2.symm, lt_of_le_of_ne h2 hne1⟩
      -- Positive derivative of `sectionCrossingFunction` at `t_star` contradicts `x(t) ∈ Cpos` for `t < t_star`!
      have hderiv_pos : 0 < ⟪field (D.trajectory q t_star), field q⟫_ℝ := by
        rw [← hueq]
        exact horient u_star (Set.uIcc_subset_Icc A.first.scalar_mem A.second.scalar_mem hu_star)
      obtain ⟨U, hU, hU_pos, _⟩ := hlocal_pos u_star hu_open
      rw [hueq] at hU
      have hev_U : ∀ᶠ t in 𝓝 t_star, D.trajectory q t ∈ U :=
        (htraj_cont.continuousAt (x := t_star)).eventually hU
      have hev_speed : ∀ᶠ t in 𝓝 t_star, 0 < ⟪field (D.trajectory q t), field q⟫_ℝ :=
        continuousAt_const.eventually_lt (hspeed_cont.continuousAt (x := t_star)) hderiv_pos
      obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.mem_nhds_iff.mp (hev_U.and hev_speed)
      let t_lo : ℝ := max (t₂ + ε / 2) (t_star - δ_s / 2)
      have ht_lo_lt : t_lo < t_star := max_lt (by linarith) (by linarith)
      have ht_lo_gt : t₂ < t_lo := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hmono_s : StrictMonoOn (sectionCrossingFunction D q) (Icc t_lo t_star) := by
        refine strictMonoOn_sectionCrossingFunction D q fun t ht => (hδ_s ?_).2
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hlo_ge : t_star - δ_s / 2 ≤ t_lo := le_max_right _ _
        constructor <;> linarith [ht.1, ht.2]
      have hzero_s : sectionCrossingFunction D q t_star = 0 := by
        rw [sectionCrossingFunction_eq_zero_iff, ← hueq]
        exact canonicalSectionPoint_mem field q u_star
      have hneg_lo : sectionCrossingFunction D q t_lo < 0 :=
        hzero_s ▸ hmono_s ⟨le_rfl, ht_lo_lt.le⟩ ⟨ht_lo_lt.le, le_rfl⟩ ht_lo_lt
      have hU_lo : D.trajectory q t_lo ∈ U := by
        refine (hδ_s ?_).1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (t₂ + ε / 2) (t_star - δ_s / 2), ht_lo_lt]
      have hpos_lo : 0 < sectionCrossingFunction D q t_lo :=
        (hU_pos _ hU_lo).mp (hbefore_Cpos t_lo ⟨ht_lo_gt, ht_lo_lt⟩)
      linarith
  -- Step B: Near `p₁ = x(t₁)`, the negative open half-disk avoids `L.trace` and lies in `Cneg`.
  have hspeed1 : 0 < ⟪field (D.trajectory q t₁), field q⟫_ℝ := by
    rw [A.first.hit]; exact horient u₁ A.first.scalar_mem
  obtain ⟨δ₁', hδ₁'_pos, hδ₁'⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (hspeed_cont.continuousAt (x := t₁)) hspeed1)
  let δ₁ : ℝ := min (δ₁' / 2) ((t₂ - t₁) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₁'_pos) (half_pos (sub_pos.mpr A.ordered))
  have hmono1 : StrictMonoOn (sectionCrossingFunction D q) (Icc t₁ (t₁ + δ₁)) := by
    refine strictMonoOn_sectionCrossingFunction D q fun t ht => hδ₁' ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ₁ ≤ δ₁' / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hzero1 : sectionCrossingFunction D q t₁ = 0 := by
    rw [sectionCrossingFunction_eq_zero_iff, A.first.hit]
    exact canonicalSectionPoint_mem field q u₁
  have hfar1_comp : IsCompact (D.trajectory q '' Icc (t₁ + δ₁) t₂) :=
    isCompact_Icc.image htraj_cont
  have hp1_not_far1 : p₁ ∉ D.trajectory q '' Icc (t₁ + δ₁) t₂ := by
    rintro ⟨t, ht, hteq⟩
    have hge : t₁ ≤ t := by linarith [ht.1]
    have hEq := A.orbitArc_injective hsmooth hne haper ⟨hge, ht.2⟩ ⟨le_rfl, A.ordered.le⟩
      (hteq.trans A.first.hit.symm)
    linarith [ht.1]
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hfar1_comp.isClosed.isOpen_compl p₁ hp1_not_far1
  let H1neg : Set Phase2 := ball p₁ r₁ ∩ {x | canonicalSectionCoord field q x < 0}
  have hH1_conv : Convex ℝ H1neg := by
    refine (convex_ball p₁ r₁).inter fun x hx y hy a b ha hb hab => ?_
    change ⟪x - q, field q⟫_ℝ < 0 at hx
    change ⟪y - q, field q⟫_ℝ < 0 at hy
    change ⟪(a • x + b • y) - q, field q⟫_ℝ < 0
    have hrew : (a • x + b • y) - q = a • (x - q) + b • (y - q) := by
      have hq : q = (a + b) • q := by rw [hab, one_smul]
      conv_lhs => rw [hq]
      rw [add_smul, smul_sub, smul_sub]; abel
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hH1_disj_L : Disjoint H1neg L.trace := by
    rw [Set.disjoint_left]
    rintro x ⟨hxB, hxneg⟩ hxL
    change canonicalSectionCoord field q x < 0 at hxneg
    rcases hL_cases x hxL with ⟨t, ht, rfl⟩ | ⟨u, _, rfl⟩
    · by_cases hge : t₁ + δ₁ ≤ t
      · exact hr₁_sub hxB ⟨t, ⟨hge, ht.2⟩, rfl⟩
      · have ht_mem : t ∈ Icc t₁ (t₁ + δ₁) := ⟨ht.1, by linarith⟩
        have hge0 : 0 ≤ sectionCrossingFunction D q t := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
          · exact hzero1.ge
          · have hlt' := hmono1 ⟨le_rfl, by linarith⟩ ht_mem ht_gt
            rw [hzero1] at hlt'; exact hlt'.le
        exact not_lt_of_ge hge0 hxneg
    · have h0 : canonicalSectionCoord field q (canonicalSectionPoint field q u) = 0 :=
        canonicalSectionPoint_mem field q u
      linarith
  have hH1_sub_Cneg : H1neg ⊆ Cneg := by
    have hqt_pos : 0 < ‖quarterTurn (field q)‖ := norm_pos_iff.mpr (quarterTurn_ne_zero hne)
    let θ : ℝ := min (1 / 2) (r₁ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖))
    have hu12_pos : 0 < |u₂ - u₁| := abs_pos.mpr (sub_ne_zero.mpr hscalar_ne.symm)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let u_star : ℝ := u₁ + θ * (u₂ - u₁)
    have hu_star_mem : u_star ∈ Set.uIoo u₁ u₂ := by
      rcases lt_or_gt_of_ne hscalar_ne with hlt | hgt
      · have hlt' : u₁ < u₂ := hlt
        simp only [Set.uIoo, min_eq_left hlt'.le, max_eq_right hlt'.le, mem_Ioo]
        exact ⟨by dsimp only [u_star]; nlinarith, by dsimp only [u_star]; nlinarith⟩
      · have hgt' : u₂ < u₁ := hgt
        simp only [Set.uIoo, min_eq_right hgt'.le, max_eq_left hgt'.le, mem_Ioo]
        exact ⟨by dsimp only [u_star]; nlinarith, by dsimp only [u_star]; nlinarith⟩
    let p_star : Phase2 := canonicalSectionPoint field q u_star
    have hp_star_ball : p_star ∈ ball p₁ (r₁ / 2) := by
      rw [mem_ball, dist_eq_norm]
      have hsub : p_star - p₁ = (θ * (u₂ - u₁)) • quarterTurn (field q) := by
        dsimp only [p_star, p₁, canonicalSectionPoint, u_star]
        rw [add_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ_pos]
      have hθ_le : θ ≤ r₁ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖) := min_le_right _ _
      calc θ * |u₂ - u₁| * ‖quarterTurn (field q)‖
          ≤ (r₁ / (4 * |u₂ - u₁| * ‖quarterTurn (field q)‖)) * |u₂ - u₁| * ‖quarterTurn (field q)‖ := by
            gcongr
        _ = r₁ / 4 := by field_simp
        _ < r₁ / 2 := by linarith
    obtain ⟨U, hU, _, hU_neg⟩ := hlocal_pos u_star hu_star_mem
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.mem_nhds_iff.mp hU
    let η : ℝ := min (r₁ / 4) (r_u / 2) / ‖field q‖
    have hη_pos : 0 < η := by positivity
    let z : Phase2 := p_star - η • field q
    have hz_U : z ∈ U := by
      apply hr_u_sub
      rw [mem_ball, dist_eq_norm]
      have hsub : z - p_star = -(η • field q) := by dsimp only [z]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc η * ‖field q‖ = min (r₁ / 4) (r_u / 2) := by dsimp only [η]; field_simp
        _ ≤ r_u / 2 := min_le_right _ _
        _ < r_u := half_lt_self hr_u_pos
    have hz_ball : z ∈ ball p₁ r₁ := by
      have h1 : dist z p_star ≤ r₁ / 4 := by
        rw [dist_eq_norm]
        have hsub : z - p_star = -(η • field q) := by dsimp only [z]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
        calc η * ‖field q‖ = min (r₁ / 4) (r_u / 2) := by dsimp only [η]; field_simp
          _ ≤ r₁ / 4 := min_le_left _ _
      rw [mem_ball] at hp_star_ball ⊢
      linarith [dist_triangle z p_star p₁]
    have hz_coord : canonicalSectionCoord field q z < 0 := by
      change ⟪z - q, field q⟫_ℝ < 0
      have hsub : z - q = (p_star - q) - η • field q := by dsimp only [z]; abel
      have hp0 : ⟪p_star - q, field q⟫_ℝ = 0 := canonicalSectionPoint_mem field q u_star
      rw [hsub, inner_sub_left, hp0, zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have : 0 < η * ‖field q‖ ^ 2 := by positivity
      linarith
    have hz_Cneg : z ∈ Cneg := (hU_neg z hz_U).mpr hz_coord
    have hH1_sub_union : H1neg ⊆ Cneg ∪ Cpos := fun x hx => by
      have hcov := hC_cover ▸ mem_univ x
      rcases hcov with (h | h) | h
      · exact Or.inr h
      · exact absurd h (Set.disjoint_left.mp hH1_disj_L hx)
      · exact Or.inl h
    exact hH1_conv.isPreconnected.subset_left_of_subset_union hCneg_open hCpos_open hC_disj.symm
      hH1_sub_union ⟨z, ⟨hz_ball, hz_coord⟩, hz_Cneg⟩
  -- Step C: `H.hit` lies in `Cpos`, so `H.scalar ∉ uIcc u₁ u₂` AND `H.scalar` cannot lie on the `u₁`-side!
  let u₃ := H.scalar
  have hp3_Cpos : canonicalSectionPoint field q u₃ ∈ Cpos := by
    rw [← H.hit]; exact hforward_Cpos H.time htime
  have hu3_not_edge : u₃ ∉ Set.uIcc u₁ u₂ := fun hu =>
    Set.disjoint_left.mp hCpos_disj_L hp3_Cpos (hedge_sub u₃ hu)
  -- Helper: any point `canonicalSectionPoint field q u` with `u ∈ [-rho, rho]` and `u ∉ uIcc u₁ u₂` avoids `L.trace`!
  have hsec_avoid_L : ∀ u ∈ Set.Icc (-rho) rho, u ∉ Set.uIcc u₁ u₂ →
      canonicalSectionPoint field q u ∉ L.trace := by
    intro u hu_win hu_not hL
    rcases hL_cases _ hL with ⟨t, ht, hteq⟩ | ⟨v', hv', hveq⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht1
      · rw [A.first.hit] at hteq
        have := canonicalSectionPoint_injective hne hteq
        exact hu_not (this ▸ Set.left_mem_uIcc)
      · rcases eq_or_lt_of_le ht.2 with rfl | ht2
        · rw [A.second.hit] at hteq
          have := canonicalSectionPoint_injective hne hteq
          exact hu_not (this ▸ Set.right_mem_uIcc)
        · exact A.noLocalBetween t ht1 ht2 ⟨lt_of_le_of_lt A.first.time_nonneg ht1, ⟨u, hu_win, hteq.symm⟩⟩
    · have := canonicalSectionPoint_injective hne hveq
      exact hu_not (this ▸ hv')
  -- Helper: if an interval `I` (with `u₃ ∈ I`, `I ⊆ [-rho, rho] \ uIcc u₁ u₂`, preconnected, and containing
  -- points arbitrarily close to `u₁`) exists, then `canonicalSectionPoint field q u₃ ∈ Cneg`, contradiction!
  have hno_u1_side : ∀ (I : Set ℝ), IsPreconnected I → u₃ ∈ I →
      (∀ u ∈ I, u ∈ Set.Icc (-rho) rho ∧ u ∉ Set.uIcc u₁ u₂) →
      (∀ δ > (0 : ℝ), ∃ u ∈ I, |u - u₁| < δ) → False := by
    intro I hI_conn hu₃I hI_prop hI_near
    have hqt_pos : 0 < ‖quarterTurn (field q)‖ := norm_pos_iff.mpr (quarterTurn_ne_zero hne)
    obtain ⟨u_out, hu_out_I, hu_out_near⟩ := hI_near (r₁ / (2 * ‖quarterTurn (field q)‖)) (by positivity)
    let p_out : Phase2 := canonicalSectionPoint field q u_out
    have hp_out_ball : p_out ∈ ball p₁ (r₁ / 2) := by
      rw [mem_ball, dist_eq_norm]
      have hsub : p_out - p₁ = (u_out - u₁) • quarterTurn (field q) := by
        dsimp only [p_out, p₁, canonicalSectionPoint]; rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |u_out - u₁| * ‖quarterTurn (field q)‖
          < (r₁ / (2 * ‖quarterTurn (field q)‖)) * ‖quarterTurn (field q)‖ :=
            mul_lt_mul_of_pos_right hu_out_near hqt_pos
        _ = r₁ / 2 := by field_simp
    -- Drop vertically from `p_out` into `H1neg ⊆ Cneg` via `s ↦ p_out - s • field q` (`s ∈ [0, η]`).
    let η : ℝ := r₁ / (4 * ‖field q‖)
    have hη_pos : 0 < η := by positivity
    let drop : Set Phase2 := (fun s : ℝ => p_out - s • field q) '' Icc (0 : ℝ) η
    have hdrop_conn : IsPreconnected drop := isPreconnected_Icc.image _
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
    have hdrop_sub : drop ⊆ Cneg ∪ Cpos := by
      rintro _ ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp only [zero_smul, sub_zero]
        have hnotL := hsec_avoid_L u_out (hI_prop u_out hu_out_I).1 (hI_prop u_out hu_out_I).2
        have hcov := hC_cover ▸ mem_univ p_out
        rcases hcov with (h | h) | h
        · exact Or.inr h
        · exact absurd h hnotL
        · exact Or.inl h
      · left
        apply hH1_sub_Cneg
        refine ⟨?_, ?_⟩
        · have h1 : dist (p_out - s • field q) p_out ≤ r₁ / 4 := by
            rw [dist_eq_norm]
            have hsub : (p_out - s • field q) - p_out = -(s • field q) := by abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
            calc s * ‖field q‖ ≤ η * ‖field q‖ := mul_le_mul_of_nonneg_right hs.2 hfq_pos.le
              _ = r₁ / 4 := by dsimp only [η]; field_simp
          rw [mem_ball] at hp_out_ball ⊢
          linarith [dist_triangle (p_out - s • field q) p_out p₁]
        · change ⟪(p_out - s • field q) - q, field q⟫_ℝ < 0
          have hsub : (p_out - s • field q) - q = (p_out - q) - s • field q := by abel
          have hp0 : ⟪p_out - q, field q⟫_ℝ = 0 := canonicalSectionPoint_mem field q u_out
          rw [hsub, inner_sub_left, hp0, zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
          have : 0 < s * ‖field q‖ ^ 2 := by positivity
          linarith
    have hdrop_end_Cneg : p_out - η • field q ∈ Cneg := by
      apply hH1_sub_Cneg
      refine ⟨?_, ?_⟩
      · have h1 : dist (p_out - η • field q) p_out = r₁ / 4 := by
          rw [dist_eq_norm]
          have hsub : (p_out - η • field q) - p_out = -(η • field q) := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
          dsimp only [η]; field_simp
        rw [mem_ball] at hp_out_ball ⊢
        linarith [dist_triangle (p_out - η • field q) p_out p₁]
      · change ⟪(p_out - η • field q) - q, field q⟫_ℝ < 0
        have hsub : (p_out - η • field q) - q = (p_out - q) - η • field q := by abel
        have hp0 : ⟪p_out - q, field q⟫_ℝ = 0 := canonicalSectionPoint_mem field q u_out
        rw [hsub, inner_sub_left, hp0, zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have : 0 < η * ‖field q‖ ^ 2 := by positivity
        linarith
    have hp_out_Cneg : p_out ∈ Cneg :=
      hdrop_conn.subset_left_of_subset_union hCneg_open hCpos_open hC_disj.symm hdrop_sub
        ⟨p_out - η • field q, ⟨η, ⟨hη_pos.le, le_rfl⟩, rfl⟩, hdrop_end_Cneg⟩
        ⟨0, ⟨le_rfl, hη_pos.le⟩, by simp⟩
    -- Now the entire connected image `canonicalSectionPoint field q '' I` lies in `Cneg`!
    have hI_img_conn : IsPreconnected (canonicalSectionPoint field q '' I) :=
      hI_conn.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hI_img_sub : canonicalSectionPoint field q '' I ⊆ Cneg ∪ Cpos := by
      rintro _ ⟨u, huI, rfl⟩
      have hnotL := hsec_avoid_L u (hI_prop u huI).1 (hI_prop u huI).2
      have hcov := hC_cover ▸ mem_univ (canonicalSectionPoint field q u)
      rcases hcov with (h | h) | h
      · exact Or.inr h
      · exact absurd h hnotL
      · exact Or.inl h
    have hp3_Cneg : canonicalSectionPoint field q u₃ ∈ Cneg :=
      hI_img_conn.subset_left_of_subset_union hCneg_open hCpos_open hC_disj.symm hI_img_sub
        ⟨p_out, ⟨u_out, hu_out_I, rfl⟩, hp_out_Cneg⟩ ⟨u₃, hu₃I, rfl⟩
    exact Set.disjoint_left.mp hC_disj hp3_Cpos hp3_Cneg
  -- Conclude `0 < (u₂ - u₁) * (u₃ - u₂)` by checking the two cases `u₁ < u₂` and `u₂ < u₁`!
  rcases lt_or_gt_of_ne hscalar_ne with hlt | hgt
  · have hu3_gt2 : u₂ < u₃ := by
      by_contra hnot
      have hle2 : u₃ ≤ u₂ := le_of_not_gt hnot
      have hu3_lt1 : u₃ < u₁ := by
        by_contra hge1
        exact hu3_not_edge (Set.mem_uIcc.mpr (Or.inl ⟨le_of_not_gt hge1, hle2⟩))
      exact hno_u1_side (Ico u₃ u₁) isPreconnected_Ico ⟨le_rfl, hu3_lt1⟩
        (fun u hu => ⟨⟨le_trans H.scalar_mem.1 hu.1, le_trans hu.2.le A.first.scalar_mem.2⟩,
          fun hmem => by
            rcases Set.mem_uIcc.mp hmem with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hu.2]⟩)
        (fun δ hδ => ⟨max u₃ (u₁ - δ / 2), ⟨le_max_left _ _, max_lt hu3_lt1 (by linarith)⟩,
          by rw [abs_lt]; constructor <;> linarith [le_max_right u₃ (u₁ - δ / 2), max_lt hu3_lt1 (by linarith : u₁ - δ / 2 < u₁)]⟩)
    exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hu3_gt2)
  · have hu3_lt2 : u₃ < u₂ := by
      by_contra hnot
      have hge2 : u₂ ≤ u₃ := le_of_not_gt hnot
      have hu3_gt1 : u₁ < u₃ := by
        by_contra hle1
        exact hu3_not_edge (Set.mem_uIcc.mpr (Or.inr ⟨hge2, le_of_not_gt hle1⟩))
      exact hno_u1_side (Ioc u₁ u₃) isPreconnected_Ioc ⟨hu3_gt1, le_rfl⟩
        (fun u hu => ⟨⟨le_trans A.first.scalar_mem.1 hu.1.le, le_trans hu.2 H.scalar_mem.2⟩,
          fun hmem => by
            rcases Set.mem_uIcc.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hu.1]⟩)
        (fun δ hδ => ⟨min u₃ (u₁ + δ / 2), ⟨lt_min hu3_gt1 (by linarith), min_le_left _ _⟩,
          by rw [abs_lt]; constructor <;> linarith [min_le_right u₃ (u₁ + δ / 2), lt_min hu3_gt1 (by linarith : u₁ < u₁ + δ / 2)]⟩)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr hu3_lt2)

/-- **Proof of `LocalReturnTripleIncrementTarget`**: every consecutive return triple preserves
the sign of its scalar increments. -/
theorem localReturnTripleIncrementTarget : LocalReturnTripleIncrementTarget := by
  intro hJordan hside field D _M q rho _hq _hrho hsmooth hne horient haper T
  have htime : T.first_middle.toConsecutiveCrossings.second.time < T.last.time := by
    change T.first_middle.second.time < T.last.time
    rw [T.fm_second, ← T.ml_first, ← T.ml_second]
    exact T.middle_last.ordered
  have h1 := consecutiveCrossings_laterReturn_same_sign hJordan hside hsmooth hne horient haper
    T.first_middle.toConsecutiveCrossings T.last htime
  simpa [ConsecutiveLocalReturns.toConsecutiveCrossings, LocalCanonicalReturn.toLocalCrossing,
    T.fm_first, T.fm_second] using h1

/-- **Proof of `ConsecutiveReturnOrderFromStepsTarget`**: every return after the first local return
lies strictly farther from scalar `0` in the direction of the first return. -/
theorem consecutiveReturnOrderFromStepsTarget : ConsecutiveReturnOrderFromStepsTarget := by
  intro field D M q rho hq hsmooth horient haper _hstep H₁ H₂ htime
  have hne : field q ≠ 0 := M.equilibriumFree q hq
  have hrho_nn : 0 ≤ rho := by linarith [H₁.scalar_mem.1, H₁.scalar_mem.2]
  have hpos := consecutiveCrossings_laterReturn_same_sign jordanSeparationTarget
    basicStraightEdgeJordanSideTarget hsmooth hne horient haper
    (H₁.toConsecutiveCrossings hrho_nn) H₂ htime
  have hprod : 0 < H₁.scalar * (H₂.scalar - H₁.scalar) := by
    simpa [FirstLocalReturn.toConsecutiveCrossings, initialLocalCrossing,
      LocalCanonicalReturn.toLocalCrossing] using hpos
  rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by linarith⟩
  · exact Or.inr ⟨h1, by linarith⟩

/-- **Complete `StraightEdgeJordanSideTarget`** (all three components proved unconditionally). -/
theorem straightEdgeJordanSideTarget : StraightEdgeJordanSideTarget :=
  ⟨basicStraightEdgeJordanSideTarget, localReturnTripleIncrementTarget,
    consecutiveReturnOrderFromStepsTarget⟩

/-! ## 3. Unconditional Poincaré–Bendixson Kernel Bundle and Corollaries -/

/-- **Unconditional `PoincareBendixsonKernelBundle`**: discharges all three universal planar
Poincaré–Bendixson kernel obligations (`flowRegularity`, `jordanSeparation`, `straightEdgeLocalSide`)
with zero axioms and zero remaining hypotheses. -/
theorem canonicalPoincareBendixsonKernelBundle : PoincareBendixsonKernelBundle where
  flowRegularity := canonicalFlowRegularityTarget
  jordanSeparation := jordanSeparationTarget
  straightEdgeLocalSide := straightEdgeJordanSideTarget

/-- **Unconditional Planar Poincaré–Bendixson Theorem (ω-limit periodic orbit)**:
the ω-limit set of any trapped equilibrium-free `C¹` planar orbit contains a nonconstant periodic
orbit. -/
theorem unconditional_omegaSet_contains_periodicOrbit {field : Phase2 → Phase2}
    (D : FlowTrappingData field) (hsmooth : ContDiff ℝ 1 field) :
    ∃ P : PeriodicTrajectory field, P.orbitSet ⊆ D.omegaSet :=
  omegaSet_contains_periodicOrbit canonicalPoincareBendixsonKernelBundle D hsmooth

/-- **Unconditional Planar Poincaré–Bendixson Theorem (minimal-set classification)**:
every nonempty compact closed invariant minimal subset of the ω-limit set of a trapped
equilibrium-free `C¹` planar orbit is a single nonconstant periodic orbit. -/
theorem unconditional_eq_orbitSet_of_minimal_invariant_subset {field : Phase2 → Phase2}
    (D : FlowTrappingData field) (hsmooth : ContDiff ℝ 1 field)
    {C : Set Phase2} (hCne : C.Nonempty) (hCcpt : IsCompact C)
    (hCcl : IsClosed C) (hCinv : IsInvariant D.flow C) (hCsub : C ⊆ D.omegaSet)
    (hCmin : Minimal (fun E => E.Nonempty ∧ IsCompact E ∧ IsClosed E ∧ IsInvariant D.flow E) C) :
    ∃ P : PeriodicTrajectory field, C = P.orbitSet :=
  eq_orbitSet_of_minimal_invariant_subset canonicalPoincareBendixsonKernelBundle D hsmooth
    hCne hCcpt hCcl hCinv hCsub hCmin

/-- **Unconditional Planar Poincaré–Bendixson Theorem (no nonregular minimal subset)**. -/
theorem unconditional_omegaSet_no_nonregular_minimal_subset {field : Phase2 → Phase2}
    (D : FlowTrappingData field) (hsmooth : ContDiff ℝ 1 field) :
    ¬ HasNonregularMinimalSubset field D.flow D.omegaSet :=
  omegaSet_no_nonregular_minimal_subset canonicalPoincareBendixsonKernelBundle D hsmooth

end Planar

namespace Oscillation

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Unconditional rank-two CRN planar minimal-set classification** (no kernel bundle required). -/
theorem unconditional_rankTwo_no_nonregular_minimal_subset (N : Network S)
    (h : N.stoichRank = 2) (κ : N.RateConstants) (x₀ : Concentration S)
    (D : Planar.FlowTrappingData (N.rankTwoReducedField h κ x₀))
    (hsmooth : ContDiff ℝ 1 (N.rankTwoReducedField h κ x₀)) :
    ¬ Planar.HasNonregularMinimalSubset (N.rankTwoReducedField h κ x₀) D.flow D.omegaSet :=
  rankTwo_no_nonregular_minimal_subset Planar.canonicalPoincareBendixsonKernelBundle N h κ x₀ D hsmooth

/-- **Unconditional Lotka–Volterra CRN non-vacuity instantiation**: for every positive rate
vector `κ`, the Lotka–Volterra CRN admits a genuine positive periodic orbit and an equilibrium-free
trapping region whose ω-limit set has no nonregular minimal subset, proved directly via
`canonicalPoincareBendixsonKernelBundle`. -/
theorem unconditional_lotka_longTimeBehaviour_is_periodicOrbit
    (κ : Examples.Lotka.N.RateConstants)
    (h0 : 0 < κ.k Examples.Lotka.grow) (h1 : 0 < κ.k Examples.Lotka.prey)
    (h2 : 0 < κ.k Examples.Lotka.decay) :
    Examples.Lotka.N.HasPositivePeriodicOrbit κ ∧
      (∃ (lo hi : ℝ) (D : Planar.FlowTrappingData (lotkaClampedField κ lo hi)),
        ¬ Planar.HasNonregularMinimalSubset (lotkaClampedField κ lo hi) D.flow D.omegaSet) :=
  lotka_longTimeBehaviour_is_periodicOrbit Planar.canonicalPoincareBendixsonKernelBundle κ h0 h1 h2

end Oscillation
end CRNT
