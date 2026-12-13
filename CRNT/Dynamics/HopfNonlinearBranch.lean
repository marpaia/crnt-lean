import CRNT.Oscillation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Nonlinear Hopf bifurcation: Poincaré return-map fixed points and full-nonlinear ODE cycles

This module advances leaf **D16** (Hopf bifurcation) beyond the cubic truncated normal form in
three directions:

1. **Unconditional nonlinear Poincaré return-map Hopf bifurcation**
   (`HopfReturnMapData.exists_fixedPoint_branch`, `HopfReturnMapData.exists_fixedPoint_near_sqrt`):
   for any parameter-dependent continuous return map `P μ r = r + r * (a μ + b μ * r^2 + E μ r)`
   on `[0, r_max]` with transversal linear crossing (`a μ₀ = 0`, `a'(μ₀) ≠ 0`), nonzero first
   Lyapunov coefficient (`b μ₀ ≠ 0`, handling both supercritical `b μ₀ < 0` and subcritical
   `b μ₀ > 0` uniformly), and a uniform quartic remainder bound `|E μ r| ≤ C * r^3` (`O(r^4)`
   tail in `P μ r`), the intermediate value theorem produces a genuine strictly positive fixed
   point `r*(μ) ∈ (0, r_max)` of the **full nonlinear return map** `P μ (r*(μ)) = r*(μ)` for every
   parameter `μ` sufficiently close to `μ₀` on the bifurcating side (`a μ * b μ₀ < 0`), satisfying
   the exact square-root Hopf scaling `(1 - ε) √(-a μ / b μ₀) < r*(μ) < (1 + ε) √(-a μ / b μ₀)`.
2. **Flow-to-`PeriodicTrajectory` bridge** (`HopfReturnMapFlow.exists_periodicTrajectory_branch`):
   combining the nonlinear return-map fixed point with a flow semigroup `Φ μ` whose first-return
   map on a section `s ↦ sectionPt s` is `P μ` produces a genuine nonconstant
   `CRNT.PeriodicTrajectory` of the full nonlinear ODE for every parameter near `μ₀` on the
   bifurcating side.
3. **Full nonlinear (non-truncated) planar Hopf ODE periodic-orbit branch**
   (`FullNonlinearHopfODE.exists_periodicTrajectory_branch`) and a **concrete quintic-tail
   instantiation** (`QuinticHopfExample.exists_periodicTrajectory`): exact nonconstant
   `CRNT.PeriodicTrajectory` solutions of a planar ODE with arbitrary continuous higher-order
   radial tail `h(μ, r²) = O(r⁴)` and nonlinear amplitude-dependent frequency `Ω(μ, r²)`.
-/

open Filter Set Topology

namespace CRNT.Hopf

/-! ## Part 1: Unconditional nonlinear Poincaré return-map Hopf bifurcation -/

/-- A parameter-dependent scalar Poincaré return map `P μ r = r + r * (a μ + b μ * r² + E μ r)`
undergoing a nondegenerate Hopf bifurcation at `μ = μ₀` with an `O(r⁴)` nonlinear remainder. -/
structure HopfReturnMapData where
  /-- Critical bifurcation parameter. -/
  μ₀ : ℝ
  /-- Maximum section radius. -/
  r_max : ℝ
  r_max_pos : 0 < r_max
  /-- Linear radial growth coefficient (e.g., `exp(2π α(μ)/ω) - 1`). -/
  a : ℝ → ℝ
  /-- Cubic (first Lyapunov) coefficient `b μ` with `b μ₀ ≠ 0`. -/
  b : ℝ → ℝ
  /-- Higher-order remainder `E μ r` in `P μ r = r + r * (a μ + b μ * r² + E μ r)`. -/
  E : ℝ → ℝ → ℝ
  /-- Critical crossing `a μ₀ = 0`. -/
  a_zero : a μ₀ = 0
  /-- Continuity of `a` at `μ₀`. -/
  a_continuousAt : ContinuousAt a μ₀
  /-- Continuity of `b` at `μ₀`. -/
  b_continuousAt : ContinuousAt b μ₀
  /-- Nonzero first Lyapunov coefficient at criticality. -/
  b_ne_zero : b μ₀ ≠ 0
  /-- Continuity of the displacement `r ↦ a μ + b μ * r² + E μ r` on `[0, r_max]`. -/
  E_continuousOn : ∀ μ : ℝ, ContinuousOn (E μ) (Set.Icc 0 r_max)
  /-- Uniform cubic bound on `E` near `μ₀` (so `r * E μ r = O(r⁴)`). -/
  δ_rem : ℝ
  δ_rem_pos : 0 < δ_rem
  C_rem : ℝ
  C_rem_nonneg : 0 ≤ C_rem
  E_bound : ∀ μ : ℝ, |μ - μ₀| < δ_rem → ∀ r ∈ Set.Icc 0 r_max, |E μ r| ≤ C_rem * r ^ 3

namespace HopfReturnMapData

/-- The full nonlinear Poincaré return map `P μ r = r + r * (a μ + b μ * r² + E μ r)`. -/
def returnMap (H : HopfReturnMapData) (μ r : ℝ) : ℝ :=
  r + r * (H.a μ + H.b μ * r ^ 2 + H.E μ r)

/-- The reduced displacement `g μ r = a μ + b μ * r² + E μ r`, whose positive roots are the
strictly positive fixed points of `H.returnMap μ`. -/
def reducedDisp (H : HopfReturnMapData) (μ r : ℝ) : ℝ :=
  H.a μ + H.b μ * r ^ 2 + H.E μ r

theorem returnMap_eq_self_iff_reducedDisp_eq_zero (H : HopfReturnMapData) (μ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    H.returnMap μ r = r ↔ H.reducedDisp μ r = 0 := by
  unfold returnMap reducedDisp
  constructor
  · intro h
    have hmul : r * (H.a μ + H.b μ * r ^ 2 + H.E μ r) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
  · intro h
    rw [h, mul_zero, add_zero]

/-- **Unconditional nonlinear Hopf fixed-point branch with sharp `√(-a(μ)/b(μ₀))` scaling.**
For every relative tolerance `ε ∈ (0, 1)`, there exists `δ > 0` such that for every `μ` with
`|μ - μ₀| < δ` on the bifurcating side (`H.a μ * H.b μ₀ < 0`), there exists a strictly positive
fixed point `r* ∈ (0, r_max)` of the full nonlinear return map `H.returnMap μ r* = r*` satisfying
`(1 - ε) * √(-a μ / b μ₀) < r* < (1 + ε) * √(-a μ / b μ₀)`. -/
theorem exists_fixedPoint_near_sqrt (H : HopfReturnMapData) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - H.μ₀| < δ → H.a μ * H.b H.μ₀ < 0 →
      ∃ r ∈ Set.Ioo (0 : ℝ) H.r_max,
        H.returnMap μ r = r ∧
        (1 - ε) * Real.sqrt (-(H.a μ / H.b H.μ₀)) < r ∧
        r < (1 + ε) * Real.sqrt (-(H.a μ / H.b H.μ₀)) := by
  set b₀ : ℝ := H.b H.μ₀
  have hb₀_abs : 0 < |b₀| := abs_pos.mpr H.b_ne_zero
  -- Choose `η > 0` small enough so `2 * η * (1 - ε)² ≤ ε * (2 - ε)` and `2 * η * (1 + ε)² ≤ ε * (2 + ε)`
  let η : ℝ := min (ε * (2 - ε) / 4) (ε * (2 + ε) / 8)
  have hη_pos : 0 < η := lt_min (by nlinarith) (by nlinarith)
  -- Continuity of `b` near `μ₀`: `|b μ - b₀| ≤ η * |b₀|`
  have hb_ev : ∀ᶠ μ in 𝓝 H.μ₀, |H.b μ - b₀| < η * |b₀| := by
    have hball : Metric.ball b₀ (η * |b₀|) ∈ 𝓝 b₀ :=
      Metric.ball_mem_nhds b₀ (mul_pos hη_pos hb₀_abs)
    filter_upwards [H.b_continuousAt hball] with μ hμ
    simpa [Real.dist_eq] using hμ
  -- Continuity of `a` near `μ₀`: keep `(1 + ε) * √(|a μ| / |b₀|) < r_max` and `C_rem * r_hi < η * |b₀|`
  let M_a : ℝ := min ((H.r_max / (2 * (1 + ε))) ^ 2 * |b₀|)
    ((η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε))) ^ 2 * |b₀|)
  have hMa_pos : 0 < M_a := by
    refine lt_min (mul_pos (sq_pos_of_pos (div_pos H.r_max_pos (by linarith))) hb₀_abs) ?_
    refine mul_pos (sq_pos_of_pos (div_pos (mul_pos hη_pos hb₀_abs) ?_)) hb₀_abs
    have h1 : 0 < H.C_rem + 1 := by linarith [H.C_rem_nonneg]
    nlinarith
  have ha_ev : ∀ᶠ μ in 𝓝 H.μ₀, |H.a μ| < M_a := by
    have hball : Metric.ball (0 : ℝ) M_a ∈ 𝓝 (H.a H.μ₀) := by
      rw [H.a_zero]
      exact Metric.ball_mem_nhds 0 hMa_pos
    filter_upwards [H.a_continuousAt hball] with μ hμ
    simpa [Real.dist_eq] using hμ
  have hrem_ev : ∀ᶠ μ in 𝓝 H.μ₀, |μ - H.μ₀| < H.δ_rem := by
    filter_upwards [Metric.ball_mem_nhds H.μ₀ H.δ_rem_pos] with μ hμ
    simpa [Real.dist_eq] using hμ
  have hall := (hb_ev.and (ha_ev.and hrem_ev))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ_pos, hδ⟩ := hall
  refine ⟨δ, hδ_pos, fun μ hμ_dist hsign => ?_⟩
  have hμ_props := hδ (by simpa [Real.dist_eq] using hμ_dist)
  have hb_close : |H.b μ - b₀| < η * |b₀| := hμ_props.1
  have ha_small : |H.a μ| < M_a := hμ_props.2.1
  have hμ_rem : |μ - H.μ₀| < H.δ_rem := hμ_props.2.2
  -- Define `R₀ = √(-a μ / b₀) > 0`, `r_lo = (1 - ε) R₀`, `r_hi = (1 + ε) R₀`
  have hdiv_neg : H.a μ / b₀ < 0 := by
    rcases lt_or_gt_of_ne H.b_ne_zero with hbneg | hbpos
    · have ha_pos : 0 < H.a μ := by nlinarith
      exact div_neg_of_pos_of_neg ha_pos hbneg
    · have ha_neg : H.a μ < 0 := by nlinarith
      exact div_neg_of_neg_of_pos ha_neg hbpos
  have hq_pos : 0 < -(H.a μ / b₀) := by linarith
  let R₀ : ℝ := Real.sqrt (-(H.a μ / b₀))
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hq_pos
  have hR₀_sq : R₀ ^ 2 = -(H.a μ / b₀) := Real.sq_sqrt hq_pos.le
  have hR₀_sq_eq : |H.a μ| / |b₀| = R₀ ^ 2 := by
    rw [← abs_div, abs_of_neg hdiv_neg, hR₀_sq]
  let r_lo : ℝ := (1 - ε) * R₀
  let r_hi : ℝ := (1 + ε) * R₀
  have hr_lo_pos : 0 < r_lo := mul_pos (by linarith) hR₀_pos
  have hr_lo_lt_hi : r_lo < r_hi := by dsimp [r_lo, r_hi]; nlinarith
  -- Show `r_hi < H.r_max`
  have hr_hi_lt_max : r_hi < H.r_max := by
    have ha1 : |H.a μ| < (H.r_max / (2 * (1 + ε))) ^ 2 * |b₀| :=
      lt_of_lt_of_le ha_small (min_le_left _ _)
    have hR₀_sq_lt : R₀ ^ 2 < (H.r_max / (2 * (1 + ε))) ^ 2 := by
      rw [← hR₀_sq_eq, div_lt_iff₀ hb₀_abs]
      exact ha1
    have hR₀_lt : R₀ < H.r_max / (2 * (1 + ε)) := by
      have hpos_rhs : 0 ≤ H.r_max / (2 * (1 + ε)) := by
        exact div_nonneg H.r_max_pos.le (by linarith)
      nlinarith
    have h2 : (1 + ε) * R₀ < H.r_max / 2 := by
      have h1e : 0 < 1 + ε := by linarith
      have := mul_lt_mul_of_pos_left hR₀_lt h1e
      have hsimp : (1 + ε) * (H.r_max / (2 * (1 + ε))) = H.r_max / 2 := by field_simp
      linarith
    dsimp [r_hi]
    linarith [H.r_max_pos]
  -- Show `H.C_rem * r_hi < η * |b₀|`
  have hC_rhi : H.C_rem * r_hi < η * |b₀| := by
    have ha2 : |H.a μ| < (η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε))) ^ 2 * |b₀| :=
      lt_of_lt_of_le ha_small (min_le_right _ _)
    have hR₀_sq_lt : R₀ ^ 2 < (η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε))) ^ 2 := by
      rw [← hR₀_sq_eq, div_lt_iff₀ hb₀_abs]
      exact ha2
    have hden_pos : 0 < 2 * (H.C_rem + 1) * (1 + ε) := by
      have : 0 < H.C_rem + 1 := by linarith [H.C_rem_nonneg]
      nlinarith
    have hR₀_lt : R₀ < η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε)) := by
      have hpos_rhs : 0 ≤ η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε)) :=
        div_nonneg (mul_pos hη_pos hb₀_abs).le hden_pos.le
      nlinarith
    have hrhi_lt : r_hi < η * |b₀| / (2 * (H.C_rem + 1)) := by
      have h1e : 0 < 1 + ε := by linarith
      have := mul_lt_mul_of_pos_left hR₀_lt h1e
      have hsimp : (1 + ε) * (η * |b₀| / (2 * (H.C_rem + 1) * (1 + ε))) =
          η * |b₀| / (2 * (H.C_rem + 1)) := by field_simp
      dsimp [r_hi]
      linarith
    have hmul : (H.C_rem + 1) * r_hi < η * |b₀| / 2 := by
      have hc1 : 0 < H.C_rem + 1 := by linarith [H.C_rem_nonneg]
      have := mul_lt_mul_of_pos_left hrhi_lt hc1
      have hsimp : (H.C_rem + 1) * (η * |b₀| / (2 * (H.C_rem + 1))) = η * |b₀| / 2 := by
        field_simp
      linarith
    have hpos_rhi : 0 < r_hi := lt_trans hr_lo_pos hr_lo_lt_hi
    nlinarith [mul_pos hη_pos hb₀_abs]
  -- Evaluate `reducedDisp` at `r_lo` and `r_hi`
  have hE_lo : |H.E μ r_lo| ≤ H.C_rem * r_lo ^ 3 :=
    H.E_bound μ hμ_rem r_lo ⟨hr_lo_pos.le, hr_lo_lt_hi.le.trans hr_hi_lt_max.le⟩
  have hE_hi : |H.E μ r_hi| ≤ H.C_rem * r_hi ^ 3 :=
    H.E_bound μ hμ_rem r_hi ⟨(lt_trans hr_lo_pos hr_lo_lt_hi).le, hr_hi_lt_max.le⟩
  have hE_lo' : |H.E μ r_lo| < η * |b₀| * r_lo ^ 2 := by
    have h1 : H.C_rem * r_lo ^ 3 = (H.C_rem * r_lo) * r_lo ^ 2 := by ring
    have h2 : H.C_rem * r_lo ≤ H.C_rem * r_hi :=
      mul_le_mul_of_nonneg_left hr_lo_lt_hi.le H.C_rem_nonneg
    have h3 : H.C_rem * r_lo < η * |b₀| := lt_of_le_of_lt h2 hC_rhi
    have hsq : 0 < r_lo ^ 2 := sq_pos_of_pos hr_lo_pos
    calc |H.E μ r_lo| ≤ (H.C_rem * r_lo) * r_lo ^ 2 := h1 ▸ hE_lo
      _ < (η * |b₀|) * r_lo ^ 2 := mul_lt_mul_of_pos_right h3 hsq
  have hE_hi' : |H.E μ r_hi| < η * |b₀| * r_hi ^ 2 := by
    have h1 : H.C_rem * r_hi ^ 3 = (H.C_rem * r_hi) * r_hi ^ 2 := by ring
    have hsq : 0 < r_hi ^ 2 := sq_pos_of_pos (lt_trans hr_lo_pos hr_lo_lt_hi)
    calc |H.E μ r_hi| ≤ (H.C_rem * r_hi) * r_hi ^ 2 := h1 ▸ hE_hi
      _ < (η * |b₀|) * r_hi ^ 2 := mul_lt_mul_of_pos_right hC_rhi hsq
  -- Key algebra: `a μ = -b₀ * R₀²`, so `reducedDisp μ r = b₀ * (r² - R₀²) + (b μ - b₀) * r² + E μ r`
  have ha_eq : H.a μ = -b₀ * R₀ ^ 2 := by
    rw [hR₀_sq]
    have hb0 : b₀ ≠ 0 := H.b_ne_zero
    field_simp [hb0]
  have hlo_err : |(H.b μ - b₀) * r_lo ^ 2 + H.E μ r_lo| < 2 * η * |b₀| * r_lo ^ 2 := by
    have hsq : 0 < r_lo ^ 2 := sq_pos_of_pos hr_lo_pos
    have h1 : |(H.b μ - b₀) * r_lo ^ 2| < η * |b₀| * r_lo ^ 2 := by
      rw [abs_mul, abs_of_pos hsq]
      exact mul_lt_mul_of_pos_right hb_close hsq
    calc |(H.b μ - b₀) * r_lo ^ 2 + H.E μ r_lo|
        ≤ |(H.b μ - b₀) * r_lo ^ 2| + |H.E μ r_lo| := abs_add_le _ _
      _ < η * |b₀| * r_lo ^ 2 + η * |b₀| * r_lo ^ 2 := add_lt_add h1 hE_lo'
      _ = 2 * η * |b₀| * r_lo ^ 2 := by ring
  have hhi_err : |(H.b μ - b₀) * r_hi ^ 2 + H.E μ r_hi| < 2 * η * |b₀| * r_hi ^ 2 := by
    have hsq : 0 < r_hi ^ 2 := sq_pos_of_pos (lt_trans hr_lo_pos hr_lo_lt_hi)
    have h1 : |(H.b μ - b₀) * r_hi ^ 2| < η * |b₀| * r_hi ^ 2 := by
      rw [abs_mul, abs_of_pos hsq]
      exact mul_lt_mul_of_pos_right hb_close hsq
    calc |(H.b μ - b₀) * r_hi ^ 2 + H.E μ r_hi|
        ≤ |(H.b μ - b₀) * r_hi ^ 2| + |H.E μ r_hi| := abs_add_le _ _
      _ < η * |b₀| * r_hi ^ 2 + η * |b₀| * r_hi ^ 2 := add_lt_add h1 hE_hi'
      _ = 2 * η * |b₀| * r_hi ^ 2 := by ring
  -- Compare `2 * η * r_lo²` with `R₀² - r_lo² = ε (2 - ε) R₀²`, and `2 * η * r_hi²` with `r_hi² - R₀²`
  have hlo_gap : 2 * η * r_lo ^ 2 ≤ R₀ ^ 2 - r_lo ^ 2 := by
    have hη1 : η ≤ ε * (2 - ε) / 4 := min_le_left _ _
    have hle1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    have hrlo_sq : r_lo ^ 2 = (1 - ε) ^ 2 * R₀ ^ 2 := by dsimp [r_lo]; ring
    rw [hrlo_sq]
    have hRsq : 0 ≤ R₀ ^ 2 := sq_nonneg R₀
    have h1 : 2 * η * (1 - ε) ^ 2 ≤ 1 - (1 - ε) ^ 2 := by
      have h2 : 2 * η * (1 - ε) ^ 2 ≤ 2 * η * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by linarith)
      have h3 : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hRsq
    linarith
  have hhi_gap : 2 * η * r_hi ^ 2 ≤ r_hi ^ 2 - R₀ ^ 2 := by
    have hη2 : η ≤ ε * (2 + ε) / 8 := min_le_right _ _
    have hle4 : (1 + ε) ^ 2 ≤ 4 := by nlinarith
    have hrhi_sq : r_hi ^ 2 = (1 + ε) ^ 2 * R₀ ^ 2 := by dsimp [r_hi]; ring
    rw [hrhi_sq]
    have hRsq : 0 ≤ R₀ ^ 2 := sq_nonneg R₀
    have h1 : 2 * η * (1 + ε) ^ 2 ≤ (1 + ε) ^ 2 - 1 := by
      have h2 : 2 * η * (1 + ε) ^ 2 ≤ 2 * η * 4 :=
        mul_le_mul_of_nonneg_left hle4 (by linarith)
      have h3 : 2 * η * 4 ≤ ε * (2 + ε) := by linarith
      have h4 : (1 + ε) ^ 2 - 1 = ε * (2 + ε) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hRsq
    linarith
  -- Continuity of `H.reducedDisp μ` on `[r_lo, r_hi]`
  have hcont : ContinuousOn (H.reducedDisp μ) (Set.Icc r_lo r_hi) := by
    have hsub : Set.Icc r_lo r_hi ⊆ Set.Icc 0 H.r_max :=
      Set.Icc_subset_Icc hr_lo_pos.le hr_hi_lt_max.le
    exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2))).add
      ((H.E_continuousOn μ).mono hsub)
  -- Apply IVT in both cases (`b₀ < 0` supercritical, `b₀ > 0` subcritical)
  rcases lt_or_gt_of_ne H.b_ne_zero with hbneg | hbpos
  · have habs : |b₀| = -b₀ := abs_of_neg hbneg
    have hg_lo : 0 < H.reducedDisp μ r_lo := by
      have hrew : H.reducedDisp μ r_lo =
          (-b₀) * (R₀ ^ 2 - r_lo ^ 2) + ((H.b μ - b₀) * r_lo ^ 2 + H.E μ r_lo) := by
        unfold reducedDisp; rw [ha_eq]; ring
      rw [hrew]
      have herr := (abs_lt.mp hlo_err).1
      rw [habs] at herr
      have hgap := mul_le_mul_of_nonneg_left hlo_gap (by linarith : 0 ≤ -b₀)
      linarith
    have hg_hi : H.reducedDisp μ r_hi < 0 := by
      have hrew : H.reducedDisp μ r_hi =
          b₀ * (r_hi ^ 2 - R₀ ^ 2) + ((H.b μ - b₀) * r_hi ^ 2 + H.E μ r_hi) := by
        unfold reducedDisp; rw [ha_eq]; ring
      rw [hrew]
      have herr := (abs_lt.mp hhi_err).2
      rw [habs] at herr
      have hgap := mul_le_mul_of_nonneg_left hhi_gap (by linarith : 0 ≤ -b₀)
      linarith
    obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc' hr_lo_lt_hi.le hcont ⟨hg_hi.le, hg_lo.le⟩
    have hr_gt : r_lo < r := by
      rcases eq_or_lt_of_le hr_mem.1 with h | h
      · exfalso; rw [← h] at hr0; linarith
      · exact h
    have hr_lt : r < r_hi := by
      rcases eq_or_lt_of_le hr_mem.2 with h | h
      · exfalso; rw [h] at hr0; linarith
      · exact h
    have hr_pos : 0 < r := lt_trans hr_lo_pos hr_gt
    exact ⟨r, ⟨hr_pos, lt_trans hr_lt hr_hi_lt_max⟩,
      (H.returnMap_eq_self_iff_reducedDisp_eq_zero μ hr_pos).mpr hr0, hr_gt, hr_lt⟩
  · have habs : |b₀| = b₀ := abs_of_pos hbpos
    have hg_lo : H.reducedDisp μ r_lo < 0 := by
      have hrew : H.reducedDisp μ r_lo =
          -b₀ * (R₀ ^ 2 - r_lo ^ 2) + ((H.b μ - b₀) * r_lo ^ 2 + H.E μ r_lo) := by
        unfold reducedDisp; rw [ha_eq]; ring
      rw [hrew]
      have herr := (abs_lt.mp hlo_err).2
      rw [habs] at herr
      have hgap := mul_le_mul_of_nonneg_left hlo_gap hbpos.le
      linarith
    have hg_hi : 0 < H.reducedDisp μ r_hi := by
      have hrew : H.reducedDisp μ r_hi =
          b₀ * (r_hi ^ 2 - R₀ ^ 2) + ((H.b μ - b₀) * r_hi ^ 2 + H.E μ r_hi) := by
        unfold reducedDisp; rw [ha_eq]; ring
      rw [hrew]
      have herr := (abs_lt.mp hhi_err).1
      rw [habs] at herr
      have hgap := mul_le_mul_of_nonneg_left hhi_gap hbpos.le
      linarith
    obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc hr_lo_lt_hi.le hcont ⟨hg_lo.le, hg_hi.le⟩
    have hr_gt : r_lo < r := by
      rcases eq_or_lt_of_le hr_mem.1 with h | h
      · exfalso; rw [← h] at hr0; linarith
      · exact h
    have hr_lt : r < r_hi := by
      rcases eq_or_lt_of_le hr_mem.2 with h | h
      · exfalso; rw [h] at hr0; linarith
      · exact h
    have hr_pos : 0 < r := lt_trans hr_lo_pos hr_gt
    exact ⟨r, ⟨hr_pos, lt_trans hr_lt hr_hi_lt_max⟩,
      (H.returnMap_eq_self_iff_reducedDisp_eq_zero μ hr_pos).mpr hr0, hr_gt, hr_lt⟩

/-- **Existence of a bifurcating fixed-point branch of the full nonlinear Poincaré return map**
(specialized to `ε = 1/2`: amplitude lies in `(1/2, 3/2) · √(-a(μ)/b(μ₀))`). -/
theorem exists_fixedPoint_branch (H : HopfReturnMapData) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - H.μ₀| < δ → H.a μ * H.b H.μ₀ < 0 →
      ∃ r ∈ Set.Ioo (0 : ℝ) H.r_max, H.returnMap μ r = r := by
  obtain ⟨δ, hδ, h⟩ := H.exists_fixedPoint_near_sqrt (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨δ, hδ, fun μ hμ hs => by
    obtain ⟨r, hr, hfix, _, _⟩ := h μ hμ hs
    exact ⟨r, hr, hfix⟩⟩

end HopfReturnMapData

/-! ## Part 2: Flow-to-`PeriodicTrajectory` bridge for nonlinear Hopf return maps -/

/-- A parameter-dependent flow semigroup on a Banach space `E` realizing a nonlinear Hopf
Poincaré return map `H` on a transversal curve `r ↦ sectionPt μ r`. -/
structure HopfReturnMapFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying nonlinear Hopf return-map expansion. -/
  data : HopfReturnMapData
  /-- Parameter-dependent autonomous vector field. -/
  field : ℝ → E → E
  /-- Parameter-dependent flow `Φ μ x t`. -/
  flow : ℝ → E → ℝ → E
  /-- Section coordinate curve `r ↦ sectionPt μ r` on `(0, r_max)`. -/
  sectionPt : ℝ → ℝ → E
  /-- Positive first-return time `τ μ r > 0`. -/
  returnTime : ℝ → ℝ → ℝ
  returnTime_pos : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max, 0 < returnTime μ r
  /-- Flow initial condition `Φ μ x 0 = x`. -/
  flow_zero : ∀ μ : ℝ, ∀ x : E, flow μ x 0 = x
  /-- Flow ODE solution property. -/
  flow_solution : ∀ μ : ℝ, ∀ x : E, ∀ t : ℝ, HasDerivAt (flow μ x) (field μ (flow μ x t)) t
  /-- Flow semigroup law. -/
  flow_semigroup : ∀ μ : ℝ, ∀ x : E, ∀ s t : ℝ, flow μ x (s + t) = flow μ (flow μ x s) t
  /-- Return-map realization: flowing `sectionPt μ r` for `returnTime μ r` lands at
  `sectionPt μ (data.returnMap μ r)`. -/
  realizes : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max,
    flow μ (sectionPt μ r) (returnTime μ r) = sectionPt μ (data.returnMap μ r)
  /-- Transversality / non-equilibrium on the open section `(0, r_max)`. -/
  field_ne_zero : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max, field μ (sectionPt μ r) ≠ 0

/-- **Nonlinear Hopf periodic-orbit branch from a flow realizing a Poincaré return map.**
For every parameter `μ` sufficiently close to `μ₀` on the bifurcating side, the full nonlinear
vector field `F.field μ` admits a genuine nonconstant `PeriodicTrajectory`. -/
theorem HopfReturnMapFlow.exists_periodicTrajectory_branch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : HopfReturnMapFlow E) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - F.data.μ₀| < δ → F.data.a μ * F.data.b F.data.μ₀ < 0 →
      Nonempty (PeriodicTrajectory (F.field μ)) := by
  obtain ⟨δ, hδ, hfix⟩ := F.data.exists_fixedPoint_branch
  refine ⟨δ, hδ, fun μ hμ hsign => ?_⟩
  obtain ⟨r, hr, hPr⟩ := hfix μ hμ hsign
  let x₀ : E := F.sectionPt μ r
  let T : ℝ := F.returnTime μ r
  have hT_pos : 0 < T := F.returnTime_pos μ r hr
  have hclose : F.flow μ x₀ T = x₀ := by
    dsimp [x₀, T]
    rw [F.realizes μ r hr, hPr]
  have hper : Function.Periodic (F.flow μ x₀) T := by
    intro t
    calc F.flow μ x₀ (t + T)
        = F.flow μ x₀ (T + t) := by rw [add_comm]
      _ = F.flow μ (F.flow μ x₀ T) t := F.flow_semigroup μ x₀ T t
      _ = F.flow μ x₀ t := by rw [hclose]
  have hnonconst : ∃ t : ℝ, F.flow μ x₀ t ≠ F.flow μ x₀ 0 := by
    by_contra hcon
    push Not at hcon
    have hconst : F.flow μ x₀ = fun _ => F.flow μ x₀ 0 := funext hcon
    have hd1 : HasDerivAt (F.flow μ x₀) (F.field μ (F.flow μ x₀ 0)) 0 := F.flow_solution μ x₀ 0
    have hd0 : HasDerivAt (F.flow μ x₀) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have h0 : F.field μ (F.flow μ x₀ 0) = 0 := hd1.unique hd0
    rw [F.flow_zero] at h0
    exact F.field_ne_zero μ r hr h0
  exact ⟨{
    orbit := F.flow μ x₀
    period := T
    period_pos := hT_pos
    solution := F.flow_solution μ x₀
    periodic := hper
    nonconstant := hnonconst
  }⟩

/-! ## Part 3: Full nonlinear (non-truncated) planar Hopf ODE periodic-orbit branch -/

/-- A full nonlinear (non-truncated) planar Hopf ODE family on `ℝ × ℝ`:
`x' = (α(μ) + ℓ₁ (x² + y²) + h(μ, x² + y²)) x - Ω(μ, x² + y²) y`,
`y' = Ω(μ, x² + y²) x + (α(μ) + ℓ₁ (x² + y²) + h(μ, x² + y²)) y`,
where `h(μ, s) = O(s²)` is an arbitrary continuous higher-order radial nonlinearity (`O(r⁵)` in
Cartesian coordinates) and `Ω(μ, s) ≠ 0` is an amplitude-dependent angular frequency. -/
structure FullNonlinearHopfODE where
  μ₀ : ℝ
  r_max : ℝ
  r_max_pos : 0 < r_max
  α : ℝ → ℝ
  α_zero : α μ₀ = 0
  α_continuousAt : ContinuousAt α μ₀
  ℓ₁ : ℝ
  ℓ₁_ne_zero : ℓ₁ ≠ 0
  h : ℝ → ℝ → ℝ
  h_continuousOn : ∀ μ : ℝ, ContinuousOn (fun r => h μ (r ^ 2)) (Set.Icc 0 r_max)
  δ_rem : ℝ
  δ_rem_pos : 0 < δ_rem
  C_rem : ℝ
  C_rem_nonneg : 0 ≤ C_rem
  h_bound : ∀ μ : ℝ, |μ - μ₀| < δ_rem → ∀ r ∈ Set.Icc 0 r_max, |h μ (r ^ 2)| ≤ C_rem * r ^ 3
  Ω : ℝ → ℝ → ℝ
  Ω_ne_zero : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) r_max, Ω μ (r ^ 2) ≠ 0

namespace FullNonlinearHopfODE

/-- The full nonlinear planar vector field on `ℝ × ℝ`. -/
def vectorField (G : FullNonlinearHopfODE) (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let s := p.1 ^ 2 + p.2 ^ 2
  let ρ := G.α μ + G.ℓ₁ * s + G.h μ s
  let ω := G.Ω μ s
  (ρ * p.1 - ω * p.2, ω * p.1 + ρ * p.2)

/-- The radial-amplitude return-map data associated to `G`. -/
def toReturnMapData (G : FullNonlinearHopfODE) : HopfReturnMapData where
  μ₀ := G.μ₀
  r_max := G.r_max
  r_max_pos := G.r_max_pos
  a := G.α
  b := fun _ => G.ℓ₁
  E := fun μ r => G.h μ (r ^ 2)
  a_zero := G.α_zero
  a_continuousAt := G.α_continuousAt
  b_continuousAt := continuousAt_const
  b_ne_zero := G.ℓ₁_ne_zero
  E_continuousOn := G.h_continuousOn
  δ_rem := G.δ_rem
  δ_rem_pos := G.δ_rem_pos
  C_rem := G.C_rem
  C_rem_nonneg := G.C_rem_nonneg
  E_bound := G.h_bound

/-- **Exact nonconstant `PeriodicTrajectory` branch for the full nonlinear planar Hopf ODE.**
For every relative tolerance `ε ∈ (0, 1)`, there exists `δ > 0` such that for every `μ` with
`|μ - μ₀| < δ` on the bifurcating side (`α μ * ℓ₁ < 0`), the full nonlinear ODE `G.vectorField μ`
admits a genuine nonconstant periodic solution `P` whose constant Euclidean radius `r` satisfies
`(1 - ε) √(-α μ / ℓ₁) < r < (1 + ε) √(-α μ / ℓ₁)`. -/
theorem exists_periodicTrajectory_branch (G : FullNonlinearHopfODE) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - G.μ₀| < δ → G.α μ * G.ℓ₁ < 0 →
      ∃ (r : ℝ) (P : PeriodicTrajectory (G.vectorField μ)),
        r ∈ Set.Ioo (0 : ℝ) G.r_max ∧
        (1 - ε) * Real.sqrt (-(G.α μ / G.ℓ₁)) < r ∧
        r < (1 + ε) * Real.sqrt (-(G.α μ / G.ℓ₁)) ∧
        (∀ t : ℝ, (P.orbit t).1 ^ 2 + (P.orbit t).2 ^ 2 = r ^ 2) := by
  obtain ⟨δ, hδ, hfix⟩ := G.toReturnMapData.exists_fixedPoint_near_sqrt hε0 hε1
  refine ⟨δ, hδ, fun μ hμ hsign => ?_⟩
  obtain ⟨r, hr, hPr, hlo, hhi⟩ := hfix μ hμ hsign
  have hrad0 : G.α μ + G.ℓ₁ * r ^ 2 + G.h μ (r ^ 2) = 0 :=
    (G.toReturnMapData.returnMap_eq_self_iff_reducedDisp_eq_zero μ hr.1).mp hPr
  let ω : ℝ := G.Ω μ (r ^ 2)
  have hω : ω ≠ 0 := G.Ω_ne_zero μ r hr
  let T : ℝ := 2 * Real.pi / |ω|
  have hT_pos : 0 < T := div_pos (by positivity) (abs_pos.mpr hω)
  let orbit : ℝ → ℝ × ℝ := fun t => (r * Real.cos (ω * t), r * Real.sin (ω * t))
  have hradius : ∀ t : ℝ, (orbit t).1 ^ 2 + (orbit t).2 ^ 2 = r ^ 2 := fun t => by
    dsimp [orbit]
    have hsc := Real.cos_sq_add_sin_sq (ω * t)
    nlinarith
  have hsol : ∀ t : ℝ, HasDerivAt orbit (G.vectorField μ (orbit t)) t := by
    intro t
    have hmul : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 : HasDerivAt (fun s => r * Real.cos (ω * s)) (-r * ω * Real.sin (ω * t)) t := by
      have hrc := ((Real.hasDerivAt_cos (ω * t)).comp t hmul).const_mul r
      have hring : r * (-Real.sin (ω * t) * ω) = -r * ω * Real.sin (ω * t) := by ring
      rw [hring] at hrc
      exact hrc
    have h2 : HasDerivAt (fun s => r * Real.sin (ω * s)) (r * ω * Real.cos (ω * t)) t := by
      have hrs := ((Real.hasDerivAt_sin (ω * t)).comp t hmul).const_mul r
      have hring : r * (Real.cos (ω * t) * ω) = r * ω * Real.cos (ω * t) := by ring
      rw [hring] at hrs
      exact hrs
    have hpair := h1.prodMk h2
    have hvf : G.vectorField μ (orbit t) =
        (-r * ω * Real.sin (ω * t), r * ω * Real.cos (ω * t)) := by
      dsimp [vectorField, orbit]
      have hs : (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2 = r ^ 2 := hradius t
      rw [hs, hrad0]
      ext <;> dsimp [ω] <;> ring
    rwa [hvf]
  have hper : Function.Periodic orbit T := by
    intro t
    have hωT : ω * T = 2 * Real.pi ∨ ω * T = -(2 * Real.pi) := by
      dsimp [T]
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · right; rw [abs_of_neg hneg]; field_simp
      · left; rw [abs_of_pos hpos]; field_simp
    dsimp [orbit]
    rcases hωT with hpos | hneg
    · have harg : ω * (t + T) = ω * t + 2 * Real.pi := by linarith
      rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · have harg : ω * (t + T) = ω * t - 2 * Real.pi := by linarith
      rw [harg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hnonconst : ∃ t : ℝ, orbit t ≠ orbit 0 := by
    refine ⟨Real.pi / ω, ?_⟩
    intro heq
    have h1 : (orbit (Real.pi / ω)).1 = (orbit 0).1 := congrArg Prod.fst heq
    dsimp [orbit] at h1
    rw [mul_div_cancel₀ _ hω, mul_zero, Real.cos_pi, Real.cos_zero] at h1
    linarith [hr.1]
  refine ⟨r, {
    orbit := orbit
    period := T
    period_pos := hT_pos
    solution := hsol
    periodic := hper
    nonconstant := hnonconst
  }, hr, hlo, hhi, hradius⟩

end FullNonlinearHopfODE

/-! ## Part 4: Concrete non-vacuous quintic-tail nonlinear planar Hopf example -/

namespace QuinticHopfExample

/-- Concrete supercritical Hopf system with quintic radial tail `+ (x² + y²)²` and nonlinear
frequency `Ω = 1 + x² + y²`:
`x' = (μ - (x² + y²) + (x² + y²)²) x - (1 + x² + y²) y`,
`y' = (1 + x² + y²) x + (μ - (x² + y²) + (x² + y²)²) y`. -/
noncomputable def system : FullNonlinearHopfODE where
  μ₀ := 0
  r_max := 1 / 2
  r_max_pos := by norm_num
  α := id
  α_zero := rfl
  α_continuousAt := continuousAt_id
  ℓ₁ := -1
  ℓ₁_ne_zero := by norm_num
  h := fun _ s => s ^ 2
  h_continuousOn := fun _ => ((continuous_pow 2).comp (continuous_pow 2)).continuousOn
  δ_rem := 1
  δ_rem_pos := by norm_num
  C_rem := 1
  C_rem_nonneg := by norm_num
  h_bound := fun _ _ r hr => by
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
    have hpow : (r ^ 2) ^ 2 = r ^ 4 := by ring
    rw [hpow, abs_of_nonneg (pow_nonneg hr0 4), one_mul]
    have h4 : r ^ 4 = r ^ 3 * r := by ring
    rw [h4]
    exact mul_le_of_le_one_right (pow_nonneg hr0 3) hr1
  Ω := fun _ s => 1 + s
  Ω_ne_zero := fun _ r _ => by
    have hsq : 0 ≤ r ^ 2 := sq_nonneg r
    linarith

/-- **Non-vacuity**: for all sufficiently small `μ > 0`, the concrete quintic-tail planar Hopf
system admits a genuine nonconstant `PeriodicTrajectory` with radius in `((1/2)√μ, (3/2)√μ)`. -/
theorem exists_periodicTrajectory_branch :
    ∃ δ > 0, ∀ μ : ℝ, 0 < μ → μ < δ →
      ∃ (r : ℝ) (P : PeriodicTrajectory (system.vectorField μ)),
        (1 / 2) * Real.sqrt μ < r ∧ r < (3 / 2) * Real.sqrt μ ∧
        (∀ t : ℝ, (P.orbit t).1 ^ 2 + (P.orbit t).2 ^ 2 = r ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := system.exists_periodicTrajectory_branch (ε := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨δ, hδ, fun μ hμ0 hμδ => ?_⟩
  have hdist : |μ - system.μ₀| < δ := by
    simpa [system, abs_of_pos hμ0] using hμδ
  have hsign : system.α μ * system.ℓ₁ < 0 := by
    dsimp [system]; linarith
  obtain ⟨r, P, _, hlo, hhi, hrad⟩ := h μ hdist hsign
  have hsqrt : Real.sqrt (-(system.α μ / system.ℓ₁)) = Real.sqrt μ := by
    dsimp [system]; ring_nf
  rw [hsqrt] at hlo hhi
  exact ⟨r, P, by linarith, by linarith, hrad⟩

end QuinticHopfExample

end CRNT.Hopf
