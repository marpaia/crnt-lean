import CRNT.Oscillation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Nonlinear Hopf bifurcation: Poincaré return-map fixed points and full-nonlinear ODE cycles

This module advances leaf **D16** (Hopf bifurcation) beyond the cubic truncated normal form in
three directions:

1. **Unconditional nonlinear Poincaré return-map Hopf bifurcation**
   (`HopfReturnMapData.exists_fixedPoint_branch`, `HopfReturnMapData.exists_fixedPoint_near_sqrt`,
   `HopfReturnMapData.exists_fixedPoint_of_hasDerivAt`):
   for any parameter-dependent continuous return map `P μ r = r + r * (a μ + b μ * r^2 + E μ r)`
   on `[0, r_max]` with `a μ₀ = 0`, continuous `a, b` at `μ₀`, nonzero first Lyapunov coefficient
   (`b μ₀ ≠ 0`, handling both supercritical `b μ₀ < 0` and subcritical `b μ₀ > 0` uniformly), and a
   uniform quartic remainder bound `|E μ r| ≤ C * r^3` (`O(r^4)` tail in `P μ r`), the intermediate
   value theorem produces a genuine strictly positive fixed point `r*(μ) ∈ (0, r_max)` of the
   **full nonlinear return map** `P μ (r*(μ)) = r*(μ)` for every parameter `μ` sufficiently close to
   `μ₀` on the bifurcating side (`a μ * b μ₀ < 0`), satisfying the exact square-root Hopf scaling
   `(1 - ε) √(-a μ / b μ₀) < r*(μ) < (1 + ε) √(-a μ / b μ₀)`. When `a` has a nonzero derivative
   `a'(μ₀) ≠ 0` (transversal crossing), `exists_fixedPoint_of_hasDerivAt` automatically supplies
   the bifurcating one-sided interval.
2. **Forward-semiflow-to-`PeriodicTrajectory` bridge**
   (`HopfReturnMapFlow.exists_periodicTrajectory_branch`) + **concrete non-vacuous Stuart–Landau
   instantiation** (`StuartLandauHopfFlow.exists_periodicTrajectory_branch`):
   combining the nonlinear return-map fixed point with a forward-time flow semiflow `Φ μ` (`t ≥ 0`)
   whose first-return map on a section `s ↦ sectionPt μ s` is `P μ` produces a genuine nonconstant
   `CRNT.PeriodicTrajectory` of the full nonlinear ODE for every parameter near `μ₀` on the
   bifurcating side, instantiated on the supercritical Stuart–Landau ODE with its exact
   transcendental Poincaré return map `r ↦ r e^{2πμ} / √(1 + r² ϕ(μ, 2π))`.
3. **Full nonlinear (non-truncated) planar Hopf ODE periodic-orbit branch**
   (`FullNonlinearHopfODE.exists_periodicTrajectory_branch`) and a **concrete quintic-tail
   instantiation** (`QuinticHopfExample.exists_periodicTrajectory_branch`): exact nonconstant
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

/-- **Transversal Hopf crossing corollary.**
When `a` is differentiable at `μ₀` with nonzero derivative `a' ≠ 0`, the bifurcating sign
condition `a μ * b μ₀ < 0` holds automatically on the one-sided interval `(μ - μ₀) * a' * b μ₀ < 0`
sufficiently close to `μ₀`, yielding a strictly positive fixed point of `H.returnMap μ`. -/
theorem exists_fixedPoint_of_hasDerivAt (H : HopfReturnMapData) {a' : ℝ}
    (ha' : HasDerivAt H.a a' H.μ₀) (ha'_ne : a' ≠ 0) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - H.μ₀| < δ → (μ - H.μ₀) * a' * H.b H.μ₀ < 0 →
      ∃ r ∈ Set.Ioo (0 : ℝ) H.r_max, H.returnMap μ r = r := by
  obtain ⟨δ₁, hδ₁, hbranch⟩ := H.exists_fixedPoint_branch
  have hslope' : Tendsto (fun μ => H.a μ / (μ - H.μ₀)) (𝓝[≠] H.μ₀) (𝓝 a') := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp ha'
    have hfun : slope H.a H.μ₀ = fun μ => H.a μ / (μ - H.μ₀) := by
      ext μ
      simp [slope_def_field, H.a_zero]
    rwa [hfun] at h1
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope' (|a'| / 2) (half_pos (abs_pos.mpr ha'_ne))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hside => ?_⟩
  have hμ_ne : μ ≠ H.μ₀ := by
    intro heq
    rw [heq, sub_self, zero_mul, zero_mul] at hside
    exact lt_irrefl 0 hside
  have hdist1 : |μ - H.μ₀| < δ₁ := lt_of_lt_of_le hμ (min_le_left _ _)
  have hdist2 : dist μ H.μ₀ < δ₂ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hμ (min_le_right _ _)
  have hclose : |H.a μ / (μ - H.μ₀) - a'| < |a'| / 2 := by
    simpa [Real.dist_eq] using hδ₂_prop hμ_ne hdist2
  have hsame_sign : 0 < (H.a μ / (μ - H.μ₀)) * a' := by
    rcases lt_or_gt_of_ne ha'_ne with haneg | hapos
    · have habs : |a'| = -a' := abs_of_neg haneg
      have hhi := (abs_lt.mp hclose).2
      rw [habs] at hhi
      have hq_neg : H.a μ / (μ - H.μ₀) < 0 := by linarith
      exact mul_pos_of_neg_of_neg hq_neg haneg
    · have habs : |a'| = a' := abs_of_pos hapos
      have hlo := (abs_lt.mp hclose).1
      rw [habs] at hlo
      have hq_pos : 0 < H.a μ / (μ - H.μ₀) := by linarith
      exact mul_pos hq_pos hapos
  have hmul : H.a μ * H.b H.μ₀ < 0 := by
    have hsub_ne : μ - H.μ₀ ≠ 0 := sub_ne_zero.mpr hμ_ne
    have hprod_eq : (H.a μ * H.b H.μ₀) * (a' ^ 2) =
        ((H.a μ / (μ - H.μ₀)) * a') * ((μ - H.μ₀) * a' * H.b H.μ₀) := by
      field_simp [hsub_ne]
    have hprod_neg : (H.a μ * H.b H.μ₀) * (a' ^ 2) < 0 := by
      rw [hprod_eq]
      exact mul_neg_of_pos_of_neg hsame_sign hside
    have ha2 : 0 < a' ^ 2 := sq_pos_of_ne_zero ha'_ne
    nlinarith
  exact hbranch μ hdist1 hmul

end HopfReturnMapData

/-! ## Part 2: Forward-semiflow-to-`PeriodicTrajectory` bridge for nonlinear Hopf return maps -/

/-- Shift lemma for derivatives of `E`-valued curves. -/
private theorem hasDerivAt_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (hf : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun s => f (s - c)) f' t := by
  have hd := hf.scomp t ((hasDerivAt_id t).sub_const c)
  simpa only [Function.comp_def, id_eq, one_smul] using hd

/-- Extend a forward-time closed orbit (`flow x₀ 0 = x₀`, `flow x₀ T = x₀`, `T > 0`, solving the
autonomous ODE on `[0, ∞)`) to a global-in-`ℝ` smooth `PeriodicTrajectory`. -/
private noncomputable def periodicTrajectoryOfClosedForwardOrbit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {field : E → E} {flow : E → ℝ → E} {x₀ : E} {T : ℝ}
    (hT : 0 < T) (h0 : flow x₀ 0 = x₀) (hclose : flow x₀ T = x₀)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt (flow x₀) (field (flow x₀ t)) t)
    (hne : field x₀ ≠ 0) : PeriodicTrajectory field := by
  let γ : ℝ → E := fun t => flow x₀ (t - (⌊t / T⌋ : ℝ) * T)
  have hγ_per : Function.Periodic γ T := by
    intro t
    dsimp [γ]
    have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring_nf
  have hγ_zero : γ 0 = x₀ := by
    dsimp [γ]
    simp [h0]
  have hγ_sol : ∀ t : ℝ, HasDerivAt γ (field (γ t)) t := by
    intro t
    set k : ℤ := ⌊t / T⌋
    have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    rcases eq_or_lt_of_le hk_le with hkt | hkt
    · have hγt : γ t = x₀ := by
        dsimp [γ]
        have hsub : t - (k : ℝ) * T = 0 := by linarith
        rw [hsub, h0]
      have hright : HasDerivWithinAt γ (field x₀) (Set.Ici t) t := by
        have hbase : HasDerivAt (fun s => flow x₀ (s - (k : ℝ) * T)) (field x₀) t := by
          have hsub : t - (k : ℝ) * T = 0 := by linarith
          have hf : HasDerivAt (flow x₀) (field x₀) (t - (k : ℝ) * T) := by
            rw [hsub]; simpa [h0] using hsol 0 le_rfl
          exact hasDerivAt_shift hf
        have hev : γ =ᶠ[𝓝[Set.Ici t] t] fun s => flow x₀ (s - (k : ℝ) * T) := by
          have hmem : Set.Ico t (t + T) ∈ 𝓝[Set.Ici t] t := Ico_mem_nhdsGE (by linarith)
          filter_upwards [hmem] with s hs
          dsimp [γ]
          have hfl : ⌊s / T⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]),
              (div_lt_iff₀ hT).mpr (by linarith [hs.2])⟩
          rw [hfl]
        exact hbase.hasDerivWithinAt.congr_of_eventuallyEq hev (by
          have hsub : t - (k : ℝ) * T = 0 := by linarith
          rw [hγt, hsub, h0])
      have hleft : HasDerivWithinAt γ (field x₀) (Set.Iic t) t := by
        have hbase : HasDerivAt (fun s => flow x₀ (s - ((k : ℝ) - 1) * T)) (field x₀) t := by
          have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
          have hf : HasDerivAt (flow x₀) (field x₀) (t - ((k : ℝ) - 1) * T) := by
            rw [hsub]; simpa [hclose] using hsol T hT.le
          exact hasDerivAt_shift hf
        have hev : γ =ᶠ[𝓝[Set.Iic t] t] fun s => flow x₀ (s - ((k : ℝ) - 1) * T) := by
          have hmem : Set.Ioc (t - T) t ∈ 𝓝[Set.Iic t] t := Ioc_mem_nhdsLE (by linarith)
          filter_upwards [hmem] with s hs
          rcases eq_or_lt_of_le hs.2 with heq | hslt
          · rw [heq]
            have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
            rw [hγt, hsub, hclose]
          · dsimp [γ]
            have hfl : ⌊s / T⌋ = k - 1 := by
              rw [Int.floor_eq_iff]
              exact ⟨(le_div_iff₀ hT).mpr (by push_cast; linarith [hs.1]),
                (div_lt_iff₀ hT).mpr (by push_cast; linarith)⟩
            rw [hfl]
            push_cast
            rfl
        exact hbase.hasDerivWithinAt.congr_of_eventuallyEq hev (by
          have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
          rw [hγt, hsub, hclose])
      rw [hγt]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have hbase : HasDerivAt (fun s => flow x₀ (s - (k : ℝ) * T))
          (field (flow x₀ (t - (k : ℝ) * T))) t :=
        hasDerivAt_shift (hsol (t - (k : ℝ) * T) (by linarith))
      have hev : γ =ᶠ[𝓝 t] fun s => flow x₀ (s - (k : ℝ) * T) := by
        have hmem : Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ 𝓝 t := Ioo_mem_nhds hkt hk_lt
        filter_upwards [hmem] with s hs
        dsimp [γ]
        have hfl : ⌊s / T⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]),
            (div_lt_iff₀ hT).mpr (by linarith [hs.2])⟩
        rw [hfl]
      exact hbase.congr_of_eventuallyEq hev
  have hγ_nonconst : ∃ t : ℝ, γ t ≠ γ 0 := by
    by_contra hcon
    push Not at hcon
    have hconst : γ = fun _ => γ 0 := funext hcon
    have hd1 := hγ_sol 0
    have hd0 : HasDerivAt γ 0 0 := by rw [hconst]; exact hasDerivAt_const 0 _
    have h0' : field (γ 0) = 0 := hd1.unique hd0
    rw [hγ_zero] at h0'
    exact hne h0'
  exact {
    orbit := γ
    period := T
    period_pos := hT
    solution := hγ_sol
    periodic := hγ_per
    nonconstant := hγ_nonconst
  }

/-- A parameter-dependent forward-time flow semiflow (`t ≥ 0`) on a Banach space `E` realizing a
nonlinear Hopf Poincaré return map `H` on a transversal curve `r ↦ sectionPt μ r`. Only
forward-time existence is required, so nonlinear polynomial Hopf ODEs (which may blow up in finite
backward time) instantiate this structure directly. -/
structure HopfReturnMapFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying nonlinear Hopf return-map expansion. -/
  data : HopfReturnMapData
  /-- Parameter-dependent autonomous vector field. -/
  field : ℝ → E → E
  /-- Parameter-dependent forward flow `Φ μ x t`. -/
  flow : ℝ → E → ℝ → E
  /-- Section coordinate curve `r ↦ sectionPt μ r` on `(0, r_max)`. -/
  sectionPt : ℝ → ℝ → E
  /-- Positive first-return time `τ μ r > 0`. -/
  returnTime : ℝ → ℝ → ℝ
  returnTime_pos : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max, 0 < returnTime μ r
  /-- Flow initial condition `Φ μ x 0 = x`. -/
  flow_zero : ∀ μ : ℝ, ∀ x : E, flow μ x 0 = x
  /-- Forward-time flow ODE solution property (`0 ≤ t`). -/
  flow_solution : ∀ μ : ℝ, ∀ x : E, ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (flow μ x) (field μ (flow μ x t)) t
  /-- Forward-time flow semigroup law (`0 ≤ s`, `0 ≤ t`). -/
  flow_semigroup : ∀ μ : ℝ, ∀ x : E, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    flow μ x (s + t) = flow μ (flow μ x s) t
  /-- Return-map realization: flowing `sectionPt μ r` for `returnTime μ r` lands at
  `sectionPt μ (data.returnMap μ r)`. -/
  realizes : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max,
    flow μ (sectionPt μ r) (returnTime μ r) = sectionPt μ (data.returnMap μ r)
  /-- Transversality / non-equilibrium on the open section `(0, r_max)`. -/
  field_ne_zero : ∀ μ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) data.r_max, field μ (sectionPt μ r) ≠ 0

/-- **Nonlinear Hopf periodic-orbit branch from a forward semiflow realizing a Poincaré return map.**
For every parameter `μ` sufficiently close to `μ₀` on the bifurcating side, the full nonlinear
vector field `F.field μ` admits a genuine nonconstant `PeriodicTrajectory`. -/
theorem HopfReturnMapFlow.exists_periodicTrajectory_branch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : HopfReturnMapFlow E) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - F.data.μ₀| < δ → F.data.a μ * F.data.b F.data.μ₀ < 0 →
      Nonempty (PeriodicTrajectory (F.field μ)) := by
  obtain ⟨δ, hδ, hfix⟩ := F.data.exists_fixedPoint_branch
  refine ⟨δ, hδ, fun μ hμ hsign => ?_⟩
  obtain ⟨r, hr, hPr⟩ := hfix μ hμ hsign
  exact ⟨periodicTrajectoryOfClosedForwardOrbit
    (F.returnTime_pos μ r hr)
    (F.flow_zero μ (F.sectionPt μ r))
    (by rw [F.realizes μ r hr, hPr])
    (F.flow_solution μ (F.sectionPt μ r))
    (F.field_ne_zero μ r hr)⟩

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

/-! ## Part 5: Concrete non-vacuous `HopfReturnMapFlow` instantiation (Stuart–Landau) -/

namespace StuartLandauHopfFlow

/-- Singularity-free integral `ϕ(μ, t) = ∫₀ᵗ 2 e^{2 μ s} ds = (e^{2μt} - 1) / μ` (and `2t` at
`μ = 0`). -/
noncomputable def phi (μ t : ℝ) : ℝ :=
  if μ = 0 then 2 * t else (Real.exp (2 * μ * t) - 1) / μ

theorem phi_zero (μ : ℝ) : phi μ 0 = 0 := by
  by_cases hμ : μ = 0 <;> simp [phi, hμ]

theorem phi_nonneg (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi μ t := by
  by_cases hμ : μ = 0
  · simp only [phi, hμ, ↓reduceIte]; linarith
  · simp only [phi, hμ, ↓reduceIte]
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · have hexp : Real.exp (2 * μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact div_nonneg_of_nonpos (by linarith) hneg.le
    · have hexp : 1 ≤ Real.exp (2 * μ * t) := Real.one_le_exp (by nlinarith)
      exact div_nonneg (by linarith) hpos.le

theorem phi_hasDerivAt (μ t : ℝ) : HasDerivAt (phi μ) (2 * Real.exp (2 * μ * t)) t := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfun : phi 0 = fun τ => 2 * τ := by ext τ; simp [phi]
    rw [hfun]
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  · have hfun : phi μ = fun τ => (Real.exp (2 * μ * τ) - 1) / μ := by
      ext τ; simp [phi, hμ]
    rw [hfun]
    have h1 : HasDerivAt (fun τ => 2 * μ * τ) (2 * μ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * μ)
    have h2 : HasDerivAt (fun τ => Real.exp (2 * μ * τ) - 1) (Real.exp (2 * μ * t) * (2 * μ)) t :=
      ((Real.hasDerivAt_exp (2 * μ * t)).comp t h1).sub_const 1
    have h3 := h2.div_const μ
    convert h3 using 1
    field_simp [hμ]

theorem phi_add (μ t₁ t₂ : ℝ) :
    phi μ (t₁ + t₂) = phi μ t₁ + Real.exp (2 * μ * t₁) * phi μ t₂ := by
  by_cases hμ : μ = 0
  · subst hμ; simp [phi]; ring
  · simp only [phi, hμ, ↓reduceIte]
    have hexp : Real.exp (2 * μ * (t₁ + t₂)) =
        Real.exp (2 * μ * t₁) * Real.exp (2 * μ * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    field_simp [hμ]
    ring

theorem phi_continuousAt_zero (t : ℝ) : ContinuousAt (fun μ => phi μ t) 0 := by
  have hderiv : HasDerivAt (fun μ => Real.exp (2 * μ * t)) (2 * t) 0 := by
    have h1 : HasDerivAt (fun μ => 2 * μ * t) (2 * t) 0 := by
      have hmul : (fun μ : ℝ => 2 * μ * t) = fun μ => (2 * t) * μ := by ext μ; ring
      rw [hmul]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * t)
    simpa using h1.exp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hlim : Tendsto (fun μ => phi μ t) (𝓝[≠] 0) (𝓝 (phi 0 t)) := by
    have hphi0 : phi 0 t = 2 * t := by simp [phi]
    rw [hphi0]
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hμ
    simp [slope_def_field, phi, hμ]
  exact continuousAt_iff_punctured_nhds.mpr hlim

/-- Exact algebraic bound on the transcendental remainder `1 / √(1 + u) - 1 + u / 2` for `u ≥ 0`:
`0 ≤ 1 / √(1 + u) - 1 + u / 2 ≤ (3 / 8) * u ^ 2`. -/
private theorem inv_sqrt_one_add_tail_bound {u : ℝ} (hu : 0 ≤ u) :
    |1 / Real.sqrt (1 + u) - 1 + u / 2| ≤ (3 / 8 : ℝ) * u ^ 2 := by
  set v : ℝ := Real.sqrt (1 + u)
  have hv_ge : 1 ≤ v := by
    have : (1 : ℝ) ≤ 1 + u := by linarith
    simpa [v] using Real.sqrt_le_sqrt this
  have hv_pos : 0 < v := by linarith
  have hv_sq : v ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hu_eq : u = v ^ 2 - 1 := by linarith
  have hid : 1 / v - 1 + u / 2 = (v - 1) ^ 2 * (v + 2) / (2 * v) := by
    rw [hu_eq]
    field_simp [hv_pos.ne']
    ring
  have hnonneg : 0 ≤ 1 / v - 1 + u / 2 := by
    rw [hid]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  rw [abs_of_nonneg hnonneg, hid]
  have hv_sub : v - 1 ≤ u / 2 := by
    have h1 : (v - 1) * (v + 1) = u := by nlinarith [hu_eq]
    have h2 : 2 ≤ v + 1 := by linarith
    nlinarith
  have hv_sub_sq : (v - 1) ^ 2 ≤ (u / 2) ^ 2 := by
    have : 0 ≤ v - 1 := by linarith
    nlinarith
  have hfrac : (v + 2) / (2 * v) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  calc (v - 1) ^ 2 * (v + 2) / (2 * v)
      = (v - 1) ^ 2 * ((v + 2) / (2 * v)) := by ring
    _ ≤ (u / 2) ^ 2 * (3 / 2) :=
        mul_le_mul hv_sub_sq hfrac (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    _ = (3 / 8 : ℝ) * u ^ 2 := by ring

/-- Supercritical Stuart–Landau Hopf vector field `x' = (μ - r²) x - y, y' = x + (μ - r²) y`. -/
def field (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let s := p.1 ^ 2 + p.2 ^ 2
  ((μ - s) * p.1 - p.2, p.1 + (μ - s) * p.2)

/-- Exact global forward-time semiflow (`t ≥ 0`) of `field μ` for every `μ ∈ ℝ` and `p ∈ ℝ × ℝ`. -/
noncomputable def flow (μ : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  let s := p.1 ^ 2 + p.2 ^ 2
  let q := Real.sqrt (1 + s * phi μ t)
  ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / q,
   (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / q)

theorem flow_zero (μ : ℝ) (p : ℝ × ℝ) : flow μ p 0 = p := by
  simp [flow, phi_zero]

theorem flow_solution (μ : ℝ) (p : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (flow μ p) (field μ (flow μ p t)) t := by
  set s : ℝ := p.1 ^ 2 + p.2 ^ 2
  have hs : 0 ≤ s := by positivity
  set D : ℝ → ℝ := fun τ => 1 + s * phi μ τ
  have hD_pos : 0 < D t := by
    have hphi := phi_nonneg μ ht
    have : 0 ≤ s * phi μ t := mul_nonneg hs hphi
    dsimp [D]; linarith
  have hq_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hD_pos
  have hq_ne : Real.sqrt (D t) ≠ 0 := hq_pos.ne'
  have hD_sq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hD_pos.le
  have hD_deriv : HasDerivAt D (2 * s * Real.exp (2 * μ * t)) t := by
    have h1 := ((phi_hasDerivAt μ t).const_mul s).const_add 1
    convert h1 using 1
    ring
  have hq_deriv : HasDerivAt (fun τ => Real.sqrt (D τ))
      (s * Real.exp (2 * μ * t) / Real.sqrt (D t)) t := by
    have hsq := hD_deriv.sqrt hD_pos.ne'
    convert hsq using 1
    field_simp [hq_ne]
  have hexp_deriv : HasDerivAt (fun τ => Real.exp (μ * τ)) (μ * Real.exp (μ * t)) t := by
    have h1 : HasDerivAt (fun τ => μ * τ) μ t := by simpa using (hasDerivAt_id t).const_mul μ
    have h2 := (Real.hasDerivAt_exp (μ * t)).comp t h1
    simpa [Function.comp_def, mul_comm] using h2
  have hu_deriv : HasDerivAt (fun τ => (p.1 * Real.cos τ - p.2 * Real.sin τ) * Real.exp (μ * τ))
      ((-(p.1 * Real.sin t + p.2 * Real.cos t) +
          μ * (p.1 * Real.cos t - p.2 * Real.sin t)) * Real.exp (μ * t)) t := by
    have hrot : HasDerivAt (fun τ => p.1 * Real.cos τ - p.2 * Real.sin τ)
        (-(p.1 * Real.sin t + p.2 * Real.cos t)) t := by
      convert ((Real.hasDerivAt_cos t).const_mul p.1).sub
        ((Real.hasDerivAt_sin t).const_mul p.2) using 1
      ring
    convert hrot.mul hexp_deriv using 1
    ring
  have hv_deriv : HasDerivAt (fun τ => (p.1 * Real.sin τ + p.2 * Real.cos τ) * Real.exp (μ * τ))
      (((p.1 * Real.cos t - p.2 * Real.sin t) +
          μ * (p.1 * Real.sin t + p.2 * Real.cos t)) * Real.exp (μ * t)) t := by
    have hrot : HasDerivAt (fun τ => p.1 * Real.sin τ + p.2 * Real.cos τ)
        (p.1 * Real.cos t - p.2 * Real.sin t) t := by
      convert ((Real.hasDerivAt_sin t).const_mul p.1).add
        ((Real.hasDerivAt_cos t).const_mul p.2) using 1
      ring
    convert hrot.mul hexp_deriv using 1
    ring
  have hpair := (hu_deriv.div hq_deriv hq_ne).prodMk (hv_deriv.div hq_deriv hq_ne)
  have hnorm_sq :
      ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2 +
      ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2 =
      s * Real.exp (2 * μ * t) / D t := by
    rw [div_pow, div_pow, ← add_div, hD_sq]
    congr 1
    have hsc := Real.cos_sq_add_sin_sq t
    have hexp2 : Real.exp (μ * t) ^ 2 = Real.exp (2 * μ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrot : (p.1 * Real.cos t - p.2 * Real.sin t) ^ 2 +
        (p.1 * Real.sin t + p.2 * Real.cos t) ^ 2 = s := by
      dsimp [s]; nlinarith
    calc ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t)) ^ 2 +
          ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t)) ^ 2
        = ((p.1 * Real.cos t - p.2 * Real.sin t) ^ 2 +
            (p.1 * Real.sin t + p.2 * Real.cos t) ^ 2) * Real.exp (μ * t) ^ 2 := by ring
      _ = s * Real.exp (2 * μ * t) := by rw [hrot, hexp2]
  have hvf_eq : field μ (flow μ p t) =
      (((-(p.1 * Real.sin t + p.2 * Real.cos t) +
            μ * (p.1 * Real.cos t - p.2 * Real.sin t)) * Real.exp (μ * t) * Real.sqrt (D t) -
          (p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) *
            (s * Real.exp (2 * μ * t) / Real.sqrt (D t))) / Real.sqrt (D t) ^ 2,
       (((p.1 * Real.cos t - p.2 * Real.sin t) +
            μ * (p.1 * Real.sin t + p.2 * Real.cos t)) * Real.exp (μ * t) * Real.sqrt (D t) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) *
            (s * Real.exp (2 * μ * t) / Real.sqrt (D t))) / Real.sqrt (D t) ^ 2) := by
    have hD_ne : D t ≠ 0 := hD_pos.ne'
    ext
    · dsimp [field, flow]
      change (μ - (((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2 +
          ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2)) *
          ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t)) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t) = _
      rw [hnorm_sq, hD_sq, eq_div_iff hD_ne]
      have h1 : ((μ - s * Real.exp (2 * μ * t) / D t) *
          ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t)) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t)) * D t =
          ((μ * D t - s * Real.exp (2 * μ * t)) *
            (p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) -
            (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) * D t) / Real.sqrt (D t) := by
        field_simp [hq_ne, hD_ne]
      rw [h1, div_eq_iff hq_ne]
      have h2 : (((-(p.1 * Real.sin t + p.2 * Real.cos t) +
            μ * (p.1 * Real.cos t - p.2 * Real.sin t)) * Real.exp (μ * t) * Real.sqrt (D t) -
          (p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) *
            (s * Real.exp (2 * μ * t) / Real.sqrt (D t))) * Real.sqrt (D t)) =
          (-(p.1 * Real.sin t + p.2 * Real.cos t) +
            μ * (p.1 * Real.cos t - p.2 * Real.sin t)) * Real.exp (μ * t) * Real.sqrt (D t) ^ 2 -
          (p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) * (s * Real.exp (2 * μ * t)) := by
        field_simp [hq_ne]
      rw [h2, hD_sq]; ring
    · dsimp [field, flow]
      change (p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t) +
          (μ - (((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2 +
          ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t)) ^ 2)) *
          ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t)) = _
      rw [hnorm_sq, hD_sq, eq_div_iff hD_ne]
      have h1 : ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) / Real.sqrt (D t) +
          (μ - s * Real.exp (2 * μ * t) / D t) *
          ((p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) / Real.sqrt (D t))) * D t =
          ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.exp (μ * t) * D t +
            (μ * D t - s * Real.exp (2 * μ * t)) *
            (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t)) / Real.sqrt (D t) := by
        field_simp [hq_ne, hD_ne]
      rw [h1, div_eq_iff hq_ne]
      have h2 : ((((p.1 * Real.cos t - p.2 * Real.sin t) +
            μ * (p.1 * Real.sin t + p.2 * Real.cos t)) * Real.exp (μ * t) * Real.sqrt (D t) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) *
            (s * Real.exp (2 * μ * t) / Real.sqrt (D t))) * Real.sqrt (D t)) =
          ((p.1 * Real.cos t - p.2 * Real.sin t) +
            μ * (p.1 * Real.sin t + p.2 * Real.cos t)) * Real.exp (μ * t) * Real.sqrt (D t) ^ 2 -
          (p.1 * Real.sin t + p.2 * Real.cos t) * Real.exp (μ * t) * (s * Real.exp (2 * μ * t)) := by
        field_simp [hq_ne]
      rw [h2, hD_sq]; ring
  rw [hvf_eq]
  exact hpair

theorem flow_semigroup (μ : ℝ) (p : ℝ × ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    flow μ p (t₁ + t₂) = flow μ (flow μ p t₁) t₂ := by
  set s : ℝ := p.1 ^ 2 + p.2 ^ 2
  have hs : 0 ≤ s := by positivity
  set d1 : ℝ := 1 + s * phi μ t₁
  set d12 : ℝ := 1 + s * phi μ (t₁ + t₂)
  have hd1_pos : 0 < d1 := by
    have : 0 ≤ s * phi μ t₁ := mul_nonneg hs (phi_nonneg μ ht₁)
    dsimp [d1]; linarith
  have hd12_pos : 0 < d12 := by
    have : 0 ≤ s * phi μ (t₁ + t₂) := mul_nonneg hs (phi_nonneg μ (add_nonneg ht₁ ht₂))
    dsimp [d12]; linarith
  set p₁ : ℝ × ℝ := flow μ p t₁
  have hs1 : p₁.1 ^ 2 + p₁.2 ^ 2 = s * Real.exp (2 * μ * t₁) / d1 := by
    dsimp [p₁, flow]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hd1_pos.le]
    congr 1
    have hsc := Real.cos_sq_add_sin_sq t₁
    have hexp2 : Real.exp (μ * t₁) ^ 2 = Real.exp (2 * μ * t₁) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrot : (p.1 * Real.cos t₁ - p.2 * Real.sin t₁) ^ 2 +
        (p.1 * Real.sin t₁ + p.2 * Real.cos t₁) ^ 2 = s := by
      dsimp [s]; nlinarith
    calc ((p.1 * Real.cos t₁ - p.2 * Real.sin t₁) * Real.exp (μ * t₁)) ^ 2 +
          ((p.1 * Real.sin t₁ + p.2 * Real.cos t₁) * Real.exp (μ * t₁)) ^ 2
        = ((p.1 * Real.cos t₁ - p.2 * Real.sin t₁) ^ 2 +
            (p.1 * Real.sin t₁ + p.2 * Real.cos t₁) ^ 2) * Real.exp (μ * t₁) ^ 2 := by ring
      _ = s * Real.exp (2 * μ * t₁) := by rw [hrot, hexp2]
  have hd2_eq : 1 + (p₁.1 ^ 2 + p₁.2 ^ 2) * phi μ t₂ = d12 / d1 := by
    rw [hs1, eq_div_iff hd1_pos.ne', add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hd1_pos.ne']
    dsimp [d1, d12]
    rw [phi_add μ t₁ t₂]
    ring
  set q1 : ℝ := Real.sqrt d1
  set q2 : ℝ := Real.sqrt (1 + (p₁.1 ^ 2 + p₁.2 ^ 2) * phi μ t₂)
  set q12 : ℝ := Real.sqrt d12
  have hq1_pos : 0 < q1 := Real.sqrt_pos.mpr hd1_pos
  have hq2_pos : 0 < q2 := by
    dsimp [q2]; rw [hd2_eq]; exact Real.sqrt_pos.mpr (div_pos hd12_pos hd1_pos)
  have hprod : q1 * q2 = q12 := by
    dsimp [q1, q2, q12]
    rw [hd2_eq, Real.sqrt_div hd12_pos.le, mul_div_cancel₀ _ hq1_pos.ne']
  have hexp_add : Real.exp (μ * (t₁ + t₂)) = Real.exp (μ * t₁) * Real.exp (μ * t₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp1_1 : p₁.1 = (p.1 * Real.cos t₁ - p.2 * Real.sin t₁) * Real.exp (μ * t₁) / q1 := rfl
  have hp1_2 : p₁.2 = (p.1 * Real.sin t₁ + p.2 * Real.cos t₁) * Real.exp (μ * t₁) / q1 := rfl
  ext
  · change (p.1 * Real.cos (t₁ + t₂) - p.2 * Real.sin (t₁ + t₂)) * Real.exp (μ * (t₁ + t₂)) / q12 =
        (p₁.1 * Real.cos t₂ - p₁.2 * Real.sin t₂) * Real.exp (μ * t₂) / q2
    rw [hp1_1, hp1_2, Real.cos_add, Real.sin_add, hexp_add, ← hprod]
    field_simp [hq1_pos.ne', hq2_pos.ne']
    ring
  · change (p.1 * Real.sin (t₁ + t₂) + p.2 * Real.cos (t₁ + t₂)) * Real.exp (μ * (t₁ + t₂)) / q12 =
        (p₁.1 * Real.sin t₂ + p₁.2 * Real.cos t₂) * Real.exp (μ * t₂) / q2
    rw [hp1_1, hp1_2, Real.sin_add, Real.cos_add, hexp_add, ← hprod]
    field_simp [hq1_pos.ne', hq2_pos.ne']
    ring

/-- The exact transcendental Poincaré return-map data of the supercritical Stuart–Landau ODE at
`T = 2π`: `P μ r = r * e^{2π μ} / √(1 + r² * ϕ(μ, 2π))`. -/
noncomputable def returnMapData : HopfReturnMapData where
  μ₀ := 0
  r_max := 1
  r_max_pos := by norm_num
  a := fun μ => Real.exp (2 * Real.pi * μ) - 1
  b := fun μ => -(1 / 2 : ℝ) * Real.exp (2 * Real.pi * μ) * phi μ (2 * Real.pi)
  E := fun μ r => Real.exp (2 * Real.pi * μ) *
    (1 / Real.sqrt (1 + r ^ 2 * phi μ (2 * Real.pi)) - 1 +
      (1 / 2 : ℝ) * r ^ 2 * phi μ (2 * Real.pi))
  a_zero := by simp
  a_continuousAt :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousAt
  b_continuousAt := by
    have h1 : ContinuousAt (fun μ => -(1 / 2 : ℝ) * Real.exp (2 * Real.pi * μ)) 0 :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
    exact h1.mul (phi_continuousAt_zero (2 * Real.pi))
  b_ne_zero := by
    simp only [mul_zero, Real.exp_zero, mul_one, phi, ↓reduceIte]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  E_continuousOn := fun μ => by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_const)
      ((continuousOn_const.mul (continuousOn_pow 2)).mul continuousOn_const)
    refine continuousOn_const.div ?_ (fun r _ => ?_)
    · exact ContinuousOn.sqrt (continuousOn_const.add ((continuousOn_pow 2).mul continuousOn_const))
    · have hphi : 0 ≤ phi μ (2 * Real.pi) := phi_nonneg μ (by positivity)
      have hpos : 0 < 1 + r ^ 2 * phi μ (2 * Real.pi) := by nlinarith [sq_nonneg r]
      exact (Real.sqrt_pos.mpr hpos).ne'
  δ_rem := 1
  δ_rem_pos := by norm_num
  C_rem := (3 / 8 : ℝ) * Real.exp (2 * Real.pi) * (Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2
  C_rem_nonneg := by positivity
  E_bound := fun μ hμ r hr => by
    have hμ_le : μ ≤ 1 := by
      have := (abs_lt.mp (by simpa using hμ)).2
      linarith
    have hphi_nonneg : 0 ≤ phi μ (2 * Real.pi) := phi_nonneg μ (by positivity)
    have hphi_le : phi μ (2 * Real.pi) ≤ Real.exp (4 * Real.pi) * (4 * Real.pi) := by
      have hexp_ge1 : 1 ≤ Real.exp (4 * Real.pi) := Real.one_le_exp (by positivity)
      by_cases hμ0 : μ = 0
      · simp only [phi, hμ0, ↓reduceIte]
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      · simp only [phi, hμ0, ↓reduceIte]
        -- By MVT on `τ ↦ exp (2 * μ * τ)` over `[0, 2π]`, `|phi μ (2π)| ≤ 2 * exp(4π) * 2π`
        have hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun s => Real.exp (2 * μ * s)) (2 * μ * Real.exp (2 * μ * τ)) τ := by
          intro τ _
          have h1 : HasDerivAt (fun s => 2 * μ * s) (2 * μ) τ := by
            simpa using (hasDerivAt_id τ).const_mul (2 * μ)
          have h2 := (Real.hasDerivAt_exp (2 * μ * τ)).comp τ h1
          simpa [Function.comp_def, mul_comm] using h2
        have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
            2 * μ * Real.exp (2 * μ * c) =
              (Real.exp (2 * μ * (2 * Real.pi)) - Real.exp (2 * μ * 0)) / (2 * Real.pi - 0) :=
          exists_hasDerivAt_eq_slope (fun s => Real.exp (2 * μ * s))
            (fun τ => 2 * μ * Real.exp (2 * μ * τ)) (by positivity)
            (fun τ hτ => (hdiff τ hτ).continuousAt.continuousWithinAt)
            (fun τ hτ => hdiff τ (Set.Ioo_subset_Icc_self hτ))
        obtain ⟨c, hc, hslope⟩ := hmvt
        have hphi_eq : (Real.exp (2 * μ * (2 * Real.pi)) - 1) / μ =
            4 * Real.pi * Real.exp (2 * μ * c) := by
          simp only [mul_zero, Real.exp_zero, sub_zero] at hslope
          have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have h1 : Real.exp (2 * μ * (2 * Real.pi)) - 1 =
              2 * μ * Real.exp (2 * μ * c) * (2 * Real.pi) :=
            (div_eq_iff hpi_ne).mp hslope.symm
          rw [h1, div_eq_iff hμ0]
          ring
        rw [hphi_eq]
        have hc_bound : 2 * μ * c ≤ 4 * Real.pi := by nlinarith [hc.1, hc.2]
        have hexp_le : Real.exp (2 * μ * c) ≤ Real.exp (4 * Real.pi) :=
          Real.exp_le_exp.mpr hc_bound
        nlinarith [Real.pi_pos]
    have hu_nonneg : 0 ≤ r ^ 2 * phi μ (2 * Real.pi) := mul_nonneg (sq_nonneg r) hphi_nonneg
    have htail := inv_sqrt_one_add_tail_bound hu_nonneg
    have hexp_le : Real.exp (2 * Real.pi * μ) ≤ Real.exp (2 * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul_tail : Real.exp (2 * Real.pi * μ) *
        |1 / Real.sqrt (1 + r ^ 2 * phi μ (2 * Real.pi)) - 1 +
          (1 / 2 : ℝ) * r ^ 2 * phi μ (2 * Real.pi)| ≤
        Real.exp (2 * Real.pi) * ((3 / 8 : ℝ) * (r ^ 2 * phi μ (2 * Real.pi)) ^ 2) := by
      have hrew : (1 / 2 : ℝ) * r ^ 2 * phi μ (2 * Real.pi) =
          r ^ 2 * phi μ (2 * Real.pi) / 2 := by ring
      rw [hrew]
      exact mul_le_mul hexp_le htail (abs_nonneg _) (Real.exp_pos _).le
    have hpow_le : (r ^ 2 * phi μ (2 * Real.pi)) ^ 2 ≤
        (Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2 * r ^ 3 := by
      have hphi_sq : phi μ (2 * Real.pi) ^ 2 ≤ (Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2 :=
        pow_le_pow_left₀ hphi_nonneg hphi_le 2
      have hr4_le : r ^ 4 ≤ r ^ 3 := by
        have h4 : r ^ 4 = r ^ 3 * r := by ring
        rw [h4]
        exact mul_le_of_le_one_right (pow_nonneg hr.1 3) hr.2
      calc (r ^ 2 * phi μ (2 * Real.pi)) ^ 2
          = phi μ (2 * Real.pi) ^ 2 * r ^ 4 := by ring
        _ ≤ (Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2 * r ^ 3 :=
            mul_le_mul hphi_sq hr4_le (pow_nonneg hr.1 4) (by positivity)
    calc Real.exp (2 * Real.pi * μ) *
          |1 / Real.sqrt (1 + r ^ 2 * phi μ (2 * Real.pi)) - 1 +
            (1 / 2 : ℝ) * r ^ 2 * phi μ (2 * Real.pi)|
        ≤ Real.exp (2 * Real.pi) * ((3 / 8 : ℝ) * (r ^ 2 * phi μ (2 * Real.pi)) ^ 2) := hmul_tail
      _ ≤ Real.exp (2 * Real.pi) *
          ((3 / 8 : ℝ) * ((Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2 * r ^ 3)) := by
          gcongr
      _ = (3 / 8 : ℝ) * Real.exp (2 * Real.pi) *
          (Real.exp (4 * Real.pi) * (4 * Real.pi)) ^ 2 * r ^ 3 := by ring

/-- **Concrete verified `HopfReturnMapFlow (ℝ × ℝ)` instantiation** for the supercritical
Stuart–Landau ODE with its exact transcendental Poincaré return map at `T = 2π`. -/
noncomputable def hopfFlow : HopfReturnMapFlow (ℝ × ℝ) where
  data := returnMapData
  field := field
  flow := flow
  sectionPt := fun _ r => (r, 0)
  returnTime := fun _ _ => 2 * Real.pi
  returnTime_pos := fun _ _ _ => by positivity
  flow_zero := flow_zero
  flow_solution := flow_solution
  flow_semigroup := fun μ p _ _ ht₁ ht₂ => flow_semigroup μ p ht₁ ht₂
  realizes := fun μ r _ => by
    ext
    · dsimp [flow, HopfReturnMapData.returnMap, returnMapData]
      rw [Real.cos_two_pi, Real.sin_two_pi]
      have harg : μ * (2 * Real.pi) = 2 * Real.pi * μ := by ring
      have hsq0 : r ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 := by ring
      rw [harg, hsq0]
      ring
    · dsimp [flow]
      simp [Real.sin_two_pi, Real.cos_two_pi]
  field_ne_zero := fun μ r hr h0 => by
    have h2 : (field μ (r, 0)).2 = 0 := congrArg Prod.snd h0
    dsimp [field] at h2
    linarith [hr.1]

/-- **Non-vacuity**: `hopfFlow.exists_periodicTrajectory_branch` produces a genuine nonconstant
`PeriodicTrajectory` branch of the supercritical Stuart–Landau ODE for all sufficiently small
`μ > 0`, directly via its transcendental Poincaré return map. -/
theorem exists_periodicTrajectory_branch :
    ∃ δ > 0, ∀ μ : ℝ, 0 < μ → μ < δ → Nonempty (PeriodicTrajectory (field μ)) := by
  obtain ⟨δ, hδ, h⟩ := hopfFlow.exists_periodicTrajectory_branch
  refine ⟨δ, hδ, fun μ hμ0 hμδ => ?_⟩
  have hdist : |μ - hopfFlow.data.μ₀| < δ := by
    simpa [hopfFlow, returnMapData, abs_of_pos hμ0] using hμδ
  have hsign : hopfFlow.data.a μ * hopfFlow.data.b hopfFlow.data.μ₀ < 0 := by
    dsimp [hopfFlow, returnMapData]
    simp only [mul_zero, Real.exp_zero, mul_one, phi, ↓reduceIte]
    have hexp : 1 < Real.exp (2 * Real.pi * μ) := Real.one_lt_exp_iff.mpr (by positivity)
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  exact h μ hdist hsign

end StuartLandauHopfFlow

end CRNT.Hopf
