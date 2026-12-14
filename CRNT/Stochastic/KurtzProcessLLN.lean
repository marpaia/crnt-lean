import CRNT.Stochastic.PoissonClockFamily
import CRNT.Dynamics.MassActionField
import CRNT.Theorems.DeficiencyZero.Confinement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Process-level Kurtz Law of Large Numbers via the Random Time-Change Representation

This module proves the path-space (uniform-on-`[0, T]`) Law of Large Numbers for density-dependent
chemical reaction networks (Kurtz 1972; Ethier–Kurtz 1986, Ch. 11, Theorem 2.1) using the
random time-change representation:

$$X_V(\omega, t) = X_V(\omega, 0) + \sum_{r \in R} \frac{1}{V} Y_r\!\left(\omega, V \int_0^t \lambda_r(X_V(\omega, u))\,du\right) \nu_r.$$

Main results:

* `CRNT.Stochastic.integral_gronwall_bounded`: Integral Grönwall inequality for arbitrary bounded
  integrable (in particular càdlàg / piecewise-constant jump) functions `e : ℝ → ℝ` on `[0, T]`:
  `e t ≤ Γ + K ∫₀ᵗ e u du` implies `e t ≤ Γ · exp (K t)`.
* `CRNT.Stochastic.monotone_clock_uniform_grid_bound`: Deterministic grid-reduction lemma for
  monotone counting processes on `[0, U]`, reducing `sup_{u ∈ [0, U]} |Y(Vu)/V - u|` to a finite
  grid of mesh `≤ η/2`.
* `CRNT.Stochastic.UnitRateClock.uniform_lln_bound` & `UnitRateClock.uniform_lln_tendsto`:
  Uniform-in-time LLN on `[0, U]` for any unit-rate counting process with `E[(Y(u) - u)²] ≤ u`,
  with an explicit `O(1/V)` probability tail bound.
* `CRNT.Stochastic.poissonMeasure_secondMoment_centered`: Verification that the genuine Mathlib
  `poissonMeasure u` satisfies `∫ ((n : ℝ) - u)² = u`, confirming non-vacuity of the unit-rate
  clock hypothesis.
* `CRNT.Network.kurtz_timeChange_pathwise_bound`: Deterministic pathwise Grönwall error bound
  relating `sup_{t ∈ [0, T]} ∑_s |X_V(t)_s - x(t)_s|` to the initial error plus the finite sum of
  uniform clock deviations `sup_{u ∈ [0, M T]} |Y_r(Vu)/V - u|`.
* `CRNT.Network.kurtz_process_lln_bound` & `CRNT.Network.kurtz_process_lln_tendsto`:
  Process-level uniform-on-`[0, T]` Law of Large Numbers for any chemical reaction network
  satisfying the Kurtz random time-change representation, with an explicit `O(1/V)` convergence
  rate for `P(∃ t ∈ [0, T], ε < ∑_s |X_V(t)_s - x(t)_s|) → 0`.

Nothing here is an axiom or a `sorry`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Stochastic

/-! ### 1. Integral Grönwall inequality for bounded integrable (càdlàg) paths -/

/-- **Integral Grönwall inequality for bounded integrable paths.**
If `e : ℝ → ℝ` is bounded by `E` and interval-integrable on `[0, T]` and satisfies
`e t ≤ Γ + K * ∫ u in 0..t, e u` for all `t ∈ [0, T]` with `0 ≤ Γ`, `0 ≤ K`, `0 ≤ E`, then
`e t ≤ Γ * Real.exp (K * t)` for all `t ∈ [0, T]`.
Works for discontinuous / càdlàg jump paths with no continuity assumption on `e`. -/
theorem integral_gronwall_bounded {e : ℝ → ℝ} {T Γ K E : ℝ}
    (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) (hK : 0 ≤ K) (_hE : 0 ≤ E)
    (hint : IntervalIntegrable e volume 0 T)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) T, e t ≤ E)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, e t ≤ Γ + K * ∫ u in (0 : ℝ)..t, e u) :
    ∀ t ∈ Icc (0 : ℝ) T, e t ≤ Γ * Real.exp (K * t) := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      e t ≤ Γ * (∑ j ∈ Finset.range n, (K * t) ^ j / (j.factorial : ℝ)) +
        E * ((K * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hbdd t ht
    | succ n ih =>
      intro t ht
      have hint_t : IntervalIntegrable e volume 0 t :=
        hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
      let g : ℝ → ℝ := fun u =>
        Γ * (∑ j ∈ Finset.range n, (K * u) ^ j / (j.factorial : ℝ)) +
          E * ((K * u) ^ n / (n.factorial : ℝ))
      have hg_cont : Continuous g := by
        unfold g
        fun_prop
      have hg_int : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
      have hmono : ∫ u in (0 : ℝ)..t, e u ≤ ∫ u in (0 : ℝ)..t, g u :=
        intervalIntegral.integral_mono_on ht.1 hint_t hg_int
          (fun u hu => ih u ⟨hu.1, hu.2.trans ht.2⟩)
      have hpow_int : ∀ m : ℕ,
          K * ∫ u in (0 : ℝ)..t, (K * u) ^ m / (m.factorial : ℝ) =
            (K * t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        intro m
        have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun x => (K * x) ^ (m + 1) / ((m + 1).factorial : ℝ))
              (K * ((K * u) ^ m / (m.factorial : ℝ))) u := by
          intro u _
          have h1 : HasDerivAt (fun x => K * x) K u := by
            simpa using (hasDerivAt_id u).const_mul K
          have h2 : HasDerivAt (fun x => (K * x) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (K * u) ^ m * K) u := by
            simpa [Function.comp_def] using (hasDerivAt_pow (m + 1) (K * u)).comp u h1
          have h3 := h2.div_const ((m + 1).factorial : ℝ)
          have hval : (((m + 1 : ℕ) : ℝ) * (K * u) ^ m * K) / ((m + 1).factorial : ℝ) =
              K * ((K * u) ^ m / (m.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hpos_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hpos_fac : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
          rwa [hval] at h3
        have hcont_m : Continuous (fun u : ℝ => K * ((K * u) ^ m / (m.factorial : ℝ))) := by
          fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont_m.intervalIntegrable 0 t)
        rw [← intervalIntegral.integral_const_mul, hftc]
        simp [zero_pow (Nat.succ_ne_zero m)]
      have hg_eval : K * ∫ u in (0 : ℝ)..t, g u =
          Γ * (∑ j ∈ Finset.range n, (K * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
            E * ((K * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have hfinset_sum : ∀ s : Finset ℕ,
            ∫ u in (0 : ℝ)..t, ∑ j ∈ s, (K * u) ^ j / (j.factorial : ℝ) =
              ∑ j ∈ s, ∫ u in (0 : ℝ)..t, (K * u) ^ j / (j.factorial : ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have ha_int : IntervalIntegrable (fun u => (K * u) ^ a / (a.factorial : ℝ)) volume 0 t :=
              ((by fun_prop : Continuous fun u : ℝ =>
                (K * u) ^ a / (a.factorial : ℝ)).intervalIntegrable 0 t)
            have hs_int : IntervalIntegrable
                (fun u => ∑ j ∈ s, (K * u) ^ j / (j.factorial : ℝ)) volume 0 t :=
              ((by fun_prop : Continuous fun u : ℝ =>
                ∑ j ∈ s, (K * u) ^ j / (j.factorial : ℝ)).intervalIntegrable 0 t)
            simp_rw [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add ha_int hs_int, ih]
        have h1 : IntervalIntegrable
            (fun u => Γ * ∑ j ∈ Finset.range n, (K * u) ^ j / (j.factorial : ℝ)) volume 0 t :=
          ((by fun_prop : Continuous fun u : ℝ =>
            Γ * ∑ j ∈ Finset.range n, (K * u) ^ j / (j.factorial : ℝ)).intervalIntegrable 0 t)
        have h2 : IntervalIntegrable
            (fun u => E * ((K * u) ^ n / (n.factorial : ℝ))) volume 0 t :=
          ((by fun_prop : Continuous fun u : ℝ =>
            E * ((K * u) ^ n / (n.factorial : ℝ))).intervalIntegrable 0 t)
        dsimp only [g]
        rw [intervalIntegral.integral_add h1 h2, mul_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hfinset_sum]
        rw [show K * (Γ * ∑ j ∈ Finset.range n, ∫ u in (0 : ℝ)..t, (K * u) ^ j / (j.factorial : ℝ)) =
            Γ * ∑ j ∈ Finset.range n, (K * ∫ u in (0 : ℝ)..t, (K * u) ^ j / (j.factorial : ℝ)) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring]
        rw [show K * (E * ∫ u in (0 : ℝ)..t, (K * u) ^ n / (n.factorial : ℝ)) =
            E * (K * ∫ u in (0 : ℝ)..t, (K * u) ^ n / (n.factorial : ℝ)) by ring]
        simp_rw [hpow_int]
      have hstep : e t ≤ Γ + K * ∫ u in (0 : ℝ)..t, g u :=
        (hineq t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hmono hK) Γ)
      rw [hg_eval] at hstep
      have hshift : Γ + Γ * (∑ j ∈ Finset.range n, (K * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) =
          Γ * (∑ j ∈ Finset.range (n + 1), (K * t) ^ j / (j.factorial : ℝ)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        ring
      linarith
  intro t ht
  have hbound_n : ∀ n : ℕ,
      e t ≤ Γ * Real.exp (K * t) + E * ((K * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hsum_le : ∑ j ∈ Finset.range n, (K * t) ^ j / (j.factorial : ℝ) ≤ Real.exp (K * t) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hK ht.1) n
    have h1 := hiter n t ht
    have h2 : Γ * (∑ j ∈ Finset.range n, (K * t) ^ j / (j.factorial : ℝ)) ≤ Γ * Real.exp (K * t) :=
      mul_le_mul_of_nonneg_left hsum_le hΓ
    linarith
  have hlim : Tendsto (fun n : ℕ => Γ * Real.exp (K * t) + E * ((K * t) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (Γ * Real.exp (K * t))) := by
    have hsum_exp : HasSum (fun n : ℕ => (K * t) ^ n / (n.factorial : ℝ)) (Real.exp (K * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (K * t)
    have hzero : Tendsto (fun n : ℕ => (K * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      hsum_exp.summable.tendsto_atTop_zero
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hzero)
  exact ge_of_tendsto' hlim hbound_n

/-! ### 2. Uniform LLN for monotone unit-rate counting processes -/

/-- **Deterministic grid-reduction lemma for monotone counting processes.**
If `y : ℝ → ℝ` is monotone nondecreasing on `[0, ∞)` and `0 < V`, `0 ≤ U`, `0 < η`, then choosing
`m` uniform grid points `u_k = k * U / m` (`0 ≤ k ≤ m`) with mesh `U / m ≤ η / 2` ensures that
whenever `|y (V * u_k) / V - u_k| ≤ η / 2` for all `k ≤ m`, we have `|y (V * u) / V - u| ≤ η` for
every `u ∈ [0, U]`. -/
theorem monotone_clock_uniform_grid_bound {y : ℝ → ℝ} (hmono : Monotone y)
    {V U η : ℝ} (hV : 0 < V) (hU : 0 ≤ U) (hη : 0 < η)
    {m : ℕ} (hm : 0 < m) (hmesh : U / (m : ℝ) ≤ η / 2)
    (hgrid : ∀ k : Fin (m + 1), |y (V * ((k : ℝ) * U / (m : ℝ))) / V - (k : ℝ) * U / (m : ℝ)| ≤ η / 2) :
    ∀ u ∈ Icc (0 : ℝ) U, |y (V * u) / V - u| ≤ η := by
  intro u hu
  rcases hU.eq_or_lt with hU0 | hUpos
  · have hu0 : u = 0 := le_antisymm (hu.2.trans_eq hU0.symm) hu.1
    subst hu0
    have h0 := hgrid ⟨0, Nat.zero_lt_succ m⟩
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, sub_zero] at h0 ⊢
    linarith
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    set k : ℕ := min (⌊u * (m : ℝ) / U⌋₊) (m - 1) with hkdef
    have hk_lt : k < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
    have hlo : (k : ℝ) * U / (m : ℝ) ≤ u := by
      have hk1 : (k : ℝ) ≤ u * (m : ℝ) / U := by
        have hle : k ≤ ⌊u * (m : ℝ) / U⌋₊ := Nat.min_le_left _ _
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (mul_nonneg hu.1 hmR.le) hUpos.le))
      rw [div_le_iff₀ hmR]
      have := (le_div_iff₀ hUpos).mp hk1
      linarith
    have hhi : u ≤ ((k + 1 : ℕ) : ℝ) * U / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      by_cases hcase : ⌊u * (m : ℝ) / U⌋₊ ≤ m - 1
      · have hkeq : k = ⌊u * (m : ℝ) / U⌋₊ := min_eq_left hcase
        have hlt : u * (m : ℝ) / U < (k : ℝ) + 1 := by
          rw [hkeq]; exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hUpos).mp hlt
        push_cast
        linarith
      · have hkeq : k = m - 1 := min_eq_right (by omega)
        have hk1 : k + 1 = m := by omega
        rw [hk1]
        have := mul_le_mul_of_nonneg_right hu.2 hmR.le
        linarith
    have hmono_lo : y (V * ((k : ℝ) * U / (m : ℝ))) / V ≤ y (V * u) / V :=
      div_le_div_of_nonneg_right (hmono (mul_le_mul_of_nonneg_left hlo hV.le)) hV.le
    have hmono_hi : y (V * u) / V ≤ y (V * (((k + 1 : ℕ) : ℝ) * U / (m : ℝ))) / V :=
      div_le_div_of_nonneg_right (hmono (mul_le_mul_of_nonneg_left hhi hV.le)) hV.le
    have hgk := abs_le.mp (hgrid ⟨k, Nat.lt_succ_of_lt hk_lt⟩)
    have hgk1 := abs_le.mp (hgrid ⟨k + 1, Nat.succ_lt_succ hk_lt⟩)
    have hstep : ((k + 1 : ℕ) : ℝ) * U / (m : ℝ) - (k : ℝ) * U / (m : ℝ) = U / (m : ℝ) := by
      push_cast; ring
    rw [abs_le]
    constructor <;> linarith

/-- **Unit-rate counting process**: a monotone nondecreasing real-valued process `Y ω u` whose
centered second moment at every `u ≥ 0` satisfies `E[(Y(u) - u)²] ≤ u`.
In particular, any unit-rate Poisson process satisfies this with equality. -/
structure UnitRateClock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  count : Ω → ℝ → ℝ
  mono : ∀ ω, Monotone (count ω)
  measurable : ∀ u : ℝ, Measurable (fun ω => count ω u)
  secondMoment_le : ∀ u : ℝ, 0 ≤ u →
    ∫⁻ ω, ENNReal.ofReal ((count ω u - u) ^ 2) ∂μ ≤ ENNReal.ofReal u

/-- **Chebyshev tail bound at a single time for a `UnitRateClock`.** -/
theorem UnitRateClock.single_time_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : UnitRateClock μ) {V u δ : ℝ} (hV : 0 < V) (hu : 0 ≤ u) (hδ : 0 < δ) :
    μ {ω | δ < |Y.count ω (V * u) / V - u|} ≤ ENNReal.ofReal (u / (V * δ ^ 2)) := by
  have hsub : {ω | δ < |Y.count ω (V * u) / V - u|} ⊆
      {ω | ENNReal.ofReal ((V * δ) ^ 2) ≤ ENNReal.ofReal ((Y.count ω (V * u) - V * u) ^ 2)} := by
    intro ω hω
    change ENNReal.ofReal ((V * δ) ^ 2) ≤ ENNReal.ofReal ((Y.count ω (V * u) - V * u) ^ 2)
    have hω' : δ < |Y.count ω (V * u) / V - u| := hω
    apply ENNReal.ofReal_le_ofReal
    have h1 : V * δ < |Y.count ω (V * u) - V * u| := by
      have hrew : |Y.count ω (V * u) / V - u| = |Y.count ω (V * u) - V * u| / V := by
        rw [show Y.count ω (V * u) / V - u = (Y.count ω (V * u) - V * u) / V by field_simp,
          abs_div, abs_of_pos hV]
      rw [hrew, lt_div_iff₀ hV] at hω'
      linarith
    have h2 : (V * δ) ^ 2 ≤ |Y.count ω (V * u) - V * u| ^ 2 :=
      pow_le_pow_left₀ (mul_pos hV hδ).le h1.le 2
    simpa [sq_abs] using h2
  have hpos : ENNReal.ofReal ((V * δ) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hV hδ))).ne'
  have hne_top : ENNReal.ofReal ((V * δ) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun ω => ENNReal.ofReal ((Y.count ω (V * u) - V * u) ^ 2)) :=
    ((Y.measurable (V * u)).sub measurable_const).pow_const 2 |>.ennreal_ofReal
  calc μ {ω | δ < |Y.count ω (V * u) / V - u|}
      ≤ μ {ω | ENNReal.ofReal ((V * δ) ^ 2) ≤ ENNReal.ofReal ((Y.count ω (V * u) - V * u) ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((Y.count ω (V * u) - V * u) ^ 2) ∂μ) /
          ENNReal.ofReal ((V * δ) ^ 2) :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hpos hne_top
    _ ≤ ENNReal.ofReal (V * u) / ENNReal.ofReal ((V * δ) ^ 2) :=
        ENNReal.div_le_div_right (Y.secondMoment_le (V * u) (mul_nonneg hV.le hu)) _
    _ = ENNReal.ofReal (u / (V * δ ^ 2)) := by
        rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (mul_pos hV hδ))]
        congr 1
        field_simp

/-- **Uniform-on-`[0, U]` Law of Large Numbers (quantitative `O(1/V)` bound) for a `UnitRateClock`.** -/
theorem UnitRateClock.uniform_lln_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : UnitRateClock μ) {V U η : ℝ} (hV : 0 < V) (hU : 0 ≤ U) (hη : 0 < η) :
    μ {ω | ∃ u ∈ Icc (0 : ℝ) U, η < |Y.count ω (V * u) / V - u|} ≤
      ENNReal.ofReal (4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / (V * η ^ 2)) := by
  set m : ℕ := ⌈2 * U / η⌉₊ + 1 with hmdef
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : 2 * U / η ≤ (m : ℝ) := by
    have := Nat.le_ceil (2 * U / η)
    push_cast [hmdef]
    linarith
  have hmesh : U / (m : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have h1 := (div_le_iff₀ hη).mp hm_ge
    linarith
  have hsub : {ω | ∃ u ∈ Icc (0 : ℝ) U, η < |Y.count ω (V * u) / V - u|} ⊆
      ⋃ k : Fin (m + 1), {ω | η / 2 < |Y.count ω (V * ((k : ℝ) * U / (m : ℝ))) / V -
        (k : ℝ) * U / (m : ℝ)|} := by
    intro ω hω
    by_contra hall
    simp only [Set.mem_iUnion, not_exists] at hall
    have hall' : ∀ k : Fin (m + 1),
        |Y.count ω (V * ((k : ℝ) * U / (m : ℝ))) / V - (k : ℝ) * U / (m : ℝ)| ≤ η / 2 :=
      fun k => not_lt.mp (hall k)
    obtain ⟨u, hu, hgt⟩ := hω
    have hle := monotone_clock_uniform_grid_bound (Y.mono ω) hV hU hη hm_pos hmesh hall' u hu
    linarith
  calc μ {ω | ∃ u ∈ Icc (0 : ℝ) U, η < |Y.count ω (V * u) / V - u|}
      ≤ μ (⋃ k : Fin (m + 1), {ω | η / 2 < |Y.count ω (V * ((k : ℝ) * U / (m : ℝ))) / V -
          (k : ℝ) * U / (m : ℝ)|}) := measure_mono hsub
    _ ≤ ∑ k : Fin (m + 1), μ {ω | η / 2 < |Y.count ω (V * ((k : ℝ) * U / (m : ℝ))) / V -
          (k : ℝ) * U / (m : ℝ)|} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ k : Fin (m + 1),
          ENNReal.ofReal (((k : ℝ) * U / (m : ℝ)) / (V * (η / 2) ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have huk : 0 ≤ (k : ℝ) * U / (m : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hU) (Nat.cast_nonneg _)
        exact Y.single_time_tail_le hV huk (half_pos hη)
    _ ≤ ∑ _k : Fin (m + 1), ENNReal.ofReal (4 * U / (V * η ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal ?_
        have hkle : (k : ℝ) * U / (m : ℝ) ≤ U := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
          have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
          nlinarith
        have hden : 0 < V * (η / 2) ^ 2 := mul_pos hV (sq_pos_of_pos (half_pos hη))
        calc ((k : ℝ) * U / (m : ℝ)) / (V * (η / 2) ^ 2)
            ≤ U / (V * (η / 2) ^ 2) := div_le_div_of_nonneg_right hkle hden.le
          _ = 4 * U / (V * η ^ 2) := by field_simp; ring
    _ = ENNReal.ofReal (4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / (V * η ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        simp only [hmdef]
        push_cast
        ring

/-- **Uniform-on-`[0, U]` Law of Large Numbers (asymptotic form) for a `UnitRateClock`.** -/
theorem UnitRateClock.uniform_lln_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : UnitRateClock μ) {U η : ℝ} (hU : 0 ≤ U) (hη : 0 < η) :
    Tendsto (fun V : ℝ => μ {ω | ∃ u ∈ Icc (0 : ℝ) U, η < |Y.count ω (V * u) / V - u|})
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun V : ℝ => 4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / (V * η ^ 2))
      atTop (𝓝 0) := by
    have hrew : (fun V : ℝ => 4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / (V * η ^ 2)) =
        fun V : ℝ => (4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / η ^ 2) * V⁻¹ := by
      funext V; field_simp
    rw [hrew]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hrhs : Tendsto (fun V : ℝ =>
      ENNReal.ofReal (4 * ((⌈2 * U / η⌉₊ + 2 : ℕ) : ℝ) * U / (V * η ^ 2)))
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hzero
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact Y.uniform_lln_bound hV hU hη

/-- **Non-vacuity verification**: the genuine Mathlib `poissonMeasure u` has centered second
moment equal to `u`, matching the `UnitRateClock` variance condition. -/
theorem poissonMeasure_secondMoment_centered (u : ℝ≥0) :
    ∫⁻ n : ℕ, ENNReal.ofReal (((n : ℝ) - (u : ℝ)) ^ 2) ∂(poissonMeasure u) =
      ENNReal.ofReal (u : ℝ) := by
  have hvar : variance (fun n : ℕ => (n : ℝ)) (poissonMeasure u) = (u : ℝ) :=
    variance_id_poissonMeasure u
  have hmean : ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure u) = (u : ℝ) :=
    integral_id_poissonMeasure u
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure u) :=
    memLp_two_id_poissonMeasure u
  have hvar_eq : variance (fun n : ℕ => (n : ℝ)) (poissonMeasure u) =
      ∫ n : ℕ, ((n : ℝ) - (u : ℝ)) ^ 2 ∂(poissonMeasure u) := by
    rw [variance_eq_integral hmem.aemeasurable, hmean]
  have hint : Integrable (fun n : ℕ => ((n : ℝ) - (u : ℝ)) ^ 2) (poissonMeasure u) := by
    have hsub : MemLp (fun n : ℕ => (n : ℝ) - (u : ℝ)) 2 (poissonMeasure u) :=
      hmem.sub (memLp_const _)
    simpa [Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
  have hnn : 0 ≤ᵐ[poissonMeasure u] fun n : ℕ => ((n : ℝ) - (u : ℝ)) ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← hvar_eq, hvar]

end Stochastic

/-! ### 3. Process-level Kurtz Law of Large Numbers for Chemical Reaction Networks -/

namespace Network

open CRNT.Stochastic

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Pathwise Kurtz–Grönwall bound for the random time-change representation.**
Suppose `x` solves the integral equation `x(t) = x(0) + ∫₀ᵗ ∑_r λ_r(x(u)) ν_r du` on `[0, T]`
and `X` solves the scaled time-change equation
`X(t) = X(0) + ∑_r (Y_r(V ∫₀ᵗ λ_r(X(u)) du) / V) ν_r` on `[0, T]`, where the rates `λ_r` are
nonnegative, bounded by `M`, and `L`-Lipschitz with respect to the `L¹` norm. Then for every
`t ∈ [0, T]`,
`∑_s |X t s - x t s| ≤ (|S| * e₀ + ∑_r C_r * δ_r) * exp (L * (∑_r C_r) * t)`. -/
theorem kurtz_timeChange_pathwise_bound (N : Network S)
    (lam : N.R → Concentration S → ℝ)
    {M L T V : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T) (_hV : 0 < V)
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hlam_lip : ∀ r z₁ z₂, |lam r z₁ - lam r z₂| ≤ L * (∑ s, |z₁ s - z₂ s|))
    {x X : ℝ → Concentration S}
    {Y : N.R → ℝ → ℝ}
    {e₀ E : ℝ} (he₀ : 0 ≤ e₀) (hE : 0 ≤ E)
    (hinit : ∀ s, |X 0 s - x 0 s| ≤ e₀)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |X t s - x t s| ≤ E)
    (hX_int : ∀ r, IntervalIntegrable (fun u => lam r (X u)) volume 0 T)
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (he_int : IntervalIntegrable (fun u => ∑ s, |X u s - x u s|) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hX_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X t s = X 0 s +
        ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s)
    {δ : N.R → ℝ} (hδ_nn : ∀ r, 0 ≤ δ r)
    (hclock : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T), |Y r (V * u) / V - u| ≤ δ r) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ∑ s, |X t s - x t s| ≤
        ((Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * δ r) *
          Real.exp (L * (∑ r : N.R, ∑ s, |N.reactionVector r s|) * t) := by
  let e : ℝ → ℝ := fun t => ∑ s, |X t s - x t s|
  let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  let Γ : ℝ := (Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * δ r
  have hΓ_nn : 0 ≤ Γ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) he₀)
    (Finset.sum_nonneg fun r _ => mul_nonneg (Finset.sum_nonneg fun s _ => abs_nonneg _) (hδ_nn r))
  refine integral_gronwall_bounded hT hΓ_nn (mul_nonneg hL hC_nn)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hE) he_int ?_ ?_
  · intro t ht
    calc ∑ s, |X t s - x t s|
        ≤ ∑ _s : S, E := Finset.sum_le_sum fun s _ => hbdd t ht s
      _ = (Fintype.card S : ℝ) * E := by simp
  · intro t ht
    have hcoord : ∀ s, |X t s - x t s| ≤ e₀ +
        ∑ r : N.R, |N.reactionVector r s| * δ r +
        ∑ r : N.R, |N.reactionVector r s| * (L * ∫ u in (0 : ℝ)..t, e u) := by
      intro s
      rw [hX_eq t ht s, hx_eq t ht s]
      have hdiff :
          X 0 s + ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s -
          (x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s) =
          (X 0 s - x 0 s) +
            ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
              ∫ u in (0 : ℝ)..t, lam r (X u)) * N.reactionVector r s) +
            ∑ r : N.R, ((∫ u in (0 : ℝ)..t, lam r (X u)) -
              (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s := by
        have hsub_sum :
            ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s -
              ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s =
            ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
              ∫ u in (0 : ℝ)..t, lam r (X u)) * N.reactionVector r s) +
            ∑ r : N.R, ((∫ u in (0 : ℝ)..t, lam r (X u)) -
              (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
        linarith
      rw [hdiff]
      have htri1 := abs_add_le
        ((X 0 s - x 0 s) + ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
          ∫ u in (0 : ℝ)..t, lam r (X u)) * N.reactionVector r s))
        (∑ r : N.R, ((∫ u in (0 : ℝ)..t, lam r (X u)) -
          (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s)
      have htri2 := abs_add_le (X 0 s - x 0 s)
        (∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
          ∫ u in (0 : ℝ)..t, lam r (X u)) * N.reactionVector r s))
      have hterm1 : |∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
          ∫ u in (0 : ℝ)..t, lam r (X u)) * N.reactionVector r s)| ≤
          ∑ r : N.R, |N.reactionVector r s| * δ r := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm]
        have hΛ_nn : 0 ≤ ∫ u in (0 : ℝ)..t, lam r (X u) :=
          intervalIntegral.integral_nonneg ht.1 fun u _ => hlam_nn r (X u)
        have hΛ_le : ∫ u in (0 : ℝ)..t, lam r (X u) ≤ M * T := by
          have hint_r : IntervalIntegrable (fun u => lam r (X u)) volume 0 t :=
            (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
          have h1 : ∫ u in (0 : ℝ)..t, lam r (X u) ≤ ∫ _u in (0 : ℝ)..t, M :=
            intervalIntegral.integral_mono_on ht.1 hint_r intervalIntegrable_const
              (fun u _ => hlam_bdd r (X u))
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
          exact h1.trans (by nlinarith [ht.2])
        exact mul_le_mul_of_nonneg_left (hclock r _ ⟨hΛ_nn, hΛ_le⟩) (abs_nonneg _)
      have hterm2 : |∑ r : N.R, ((∫ u in (0 : ℝ)..t, lam r (X u)) -
          (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s| ≤
          ∑ r : N.R, |N.reactionVector r s| * (L * ∫ u in (0 : ℝ)..t, e u) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hXr : IntervalIntegrable (fun u => lam r (X u)) volume 0 t :=
          (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        have hxr : IntervalIntegrable (fun u => lam r (x u)) volume 0 t :=
          (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        have het : IntervalIntegrable e volume 0 t :=
          he_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        rw [← intervalIntegral.integral_sub hXr hxr]
        calc |∫ u in (0 : ℝ)..t, (lam r (X u) - lam r (x u))|
            ≤ ∫ u in (0 : ℝ)..t, |lam r (X u) - lam r (x u)| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ u in (0 : ℝ)..t, L * e u :=
              intervalIntegral.integral_mono_on ht.1 (hXr.sub hxr).abs (het.const_mul L)
                (fun u _ => hlam_lip r (X u) (x u))
          _ = L * ∫ u in (0 : ℝ)..t, e u := intervalIntegral.integral_const_mul L _
      linarith [hinit s]
    calc e t = ∑ s, |X t s - x t s| := rfl
      _ ≤ ∑ s, (e₀ + ∑ r : N.R, |N.reactionVector r s| * δ r +
            ∑ r : N.R, |N.reactionVector r s| * (L * ∫ u in (0 : ℝ)..t, e u)) :=
          Finset.sum_le_sum fun s _ => hcoord s
      _ = Γ + L * C * ∫ u in (0 : ℝ)..t, e u := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Γ, C]
          have h1 : ∑ s : S, ∑ r : N.R, |N.reactionVector r s| * δ r =
              ∑ r : N.R, (∑ s : S, |N.reactionVector r s|) * δ r := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
          have h2 : ∑ s : S, ∑ r : N.R, |N.reactionVector r s| * (L * ∫ u in (0 : ℝ)..t, e u) =
              L * (∑ r : N.R, ∑ s : S, |N.reactionVector r s|) * ∫ u in (0 : ℝ)..t, e u := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
            ring
          rw [h1, h2]

/-- **Process-level Kurtz Law of Large Numbers (quantitative `O(1/V)` uniform-on-`[0, T]` bound).**
For any chemical reaction network `N`, Lipschitz bounded rates `lam`, deterministic integral
solution `x`, and stochastic process `X` solving the Kurtz random time-change equation driven by
`UnitRateClock`s `Y r` on `(Ω, μ)`, the probability that `sup_{t ∈ [0, T]} ∑_s |X(t)_s - x(t)_s| > ε`
is bounded by the initial-error tail plus an explicit `O(1/V)` sum over reactions. -/
theorem kurtz_process_lln_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : Network S) (lam : N.R → Concentration S → ℝ)
    {M L T V ε : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T) (hV : 0 < V) (hε : 0 < ε)
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hlam_lip : ∀ r z₁ z₂, |lam r z₁ - lam r z₂| ≤ L * (∑ s, |z₁ s - z₂ s|))
    (Y : N.R → UnitRateClock μ)
    {x : ℝ → Concentration S} {X : Ω → ℝ → Concentration S}
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hX_bdd : ∀ ω, ∃ E ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |X ω t s - x t s| ≤ E)
    (hX_int : ∀ ω r, IntervalIntegrable (fun u => lam r (X ω u)) volume 0 T)
    (he_int : ∀ ω, IntervalIntegrable (fun u => ∑ s, |X ω u s - x u s|) volume 0 T)
    (hX_eq : ∀ ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X ω t s = X ω 0 s +
        ∑ r : N.R, ((Y r).count ω (V * ∫ u in (0 : ℝ)..t, lam r (X ω u)) / V) *
          N.reactionVector r s) :
    let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
    let η : ℝ := ε * Real.exp (-(L * C * T)) / (2 * (C + 1))
    let e₀ : ℝ := ε * Real.exp (-(L * C * T)) / (2 * ((Fintype.card S : ℝ) + 1))
    μ {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s, |X ω t s - x t s|} ≤
      μ {ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} +
      ∑ _r : N.R, ENNReal.ofReal (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)) := by
  intro C η e₀
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hη_pos : 0 < η := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  have he₀_pos : 0 < e₀ := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s, |X ω t s - x t s|} ⊆
      {ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} ∪
      ⋃ r : N.R, {ω | ∃ u ∈ Icc (0 : ℝ) (M * T), η < |(Y r).count ω (V * u) / V - u|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hinit_raw, hclocks_raw⟩ := hnot
    have hinit : ∀ s, |X ω 0 s - x 0 s| ≤ e₀ := by
      intro s
      by_contra hlt
      exact hinit_raw ⟨s, not_le.mp hlt⟩
    have hclocks : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T), |(Y r).count ω (V * u) / V - u| ≤ η := by
      intro r u hu
      by_contra hlt
      exact hclocks_raw r ⟨u, hu, not_le.mp hlt⟩
    obtain ⟨E, hE, hbdd⟩ := hX_bdd ω
    obtain ⟨t, ht, hgt⟩ := hω
    have hpath := N.kurtz_timeChange_pathwise_bound lam hM hL hT hV hlam_nn hlam_bdd hlam_lip
      he₀_pos.le hE hinit hbdd (hX_int ω) hx_int (he_int ω) hx_eq (hX_eq ω)
      (fun _ => hη_pos.le) hclocks t ht
    have hexp_le : Real.exp (L * C * t) ≤ Real.exp (L * C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL hC_nn))
    have hcoeff : (Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η ≤
        ε * Real.exp (-(L * C * T)) := by
      rw [← Finset.sum_mul]
      have h1 : (Fintype.card S : ℝ) * e₀ ≤ ε * Real.exp (-(L * C * T)) / 2 := by
        dsimp only [e₀]
        have hpos : (0 : ℝ) < (Fintype.card S : ℝ) + 1 := by positivity
        rw [show (Fintype.card S : ℝ) * (ε * Real.exp (-(L * C * T)) / (2 * ((Fintype.card S : ℝ) + 1))) =
            (ε * Real.exp (-(L * C * T)) / 2) * ((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) + 1)) by
          field_simp]
        have hfrac : (Fintype.card S : ℝ) / ((Fintype.card S : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith
        nlinarith [mul_pos hε (Real.exp_pos (-(L * C * T)))]
      have h2 : C * η ≤ ε * Real.exp (-(L * C * T)) / 2 := by
        dsimp only [η]
        have hpos : (0 : ℝ) < C + 1 := by positivity
        rw [show C * (ε * Real.exp (-(L * C * T)) / (2 * (C + 1))) =
            (ε * Real.exp (-(L * C * T)) / 2) * (C / (C + 1)) by field_simp]
        have hfrac : C / (C + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
        nlinarith [mul_pos hε (Real.exp_pos (-(L * C * T)))]
      linarith
    have hbound : ((Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η) *
        Real.exp (L * C * t) ≤ ε := by
      have hnn : 0 ≤ (Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) he₀_pos.le)
          (Finset.sum_nonneg fun r _ =>
            mul_nonneg (Finset.sum_nonneg fun s _ => abs_nonneg _) hη_pos.le)
      calc ((Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η) *
              Real.exp (L * C * t)
          ≤ ((Fintype.card S : ℝ) * e₀ + ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η) *
              Real.exp (L * C * T) := mul_le_mul_of_nonneg_left hexp_le hnn
        _ ≤ (ε * Real.exp (-(L * C * T))) * Real.exp (L * C * T) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ = ε := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  calc μ {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s, |X ω t s - x t s|}
      ≤ μ ({ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} ∪
          ⋃ r : N.R, {ω | ∃ u ∈ Icc (0 : ℝ) (M * T), η < |(Y r).count ω (V * u) / V - u|}) :=
        measure_mono hsub
    _ ≤ μ {ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} +
          μ (⋃ r : N.R, {ω | ∃ u ∈ Icc (0 : ℝ) (M * T), η < |(Y r).count ω (V * u) / V - u|}) :=
        measure_union_le _ _
    _ ≤ μ {ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} +
          ∑ r : N.R, μ {ω | ∃ u ∈ Icc (0 : ℝ) (M * T), η < |(Y r).count ω (V * u) / V - u|} :=
        add_le_add_right (measure_iUnion_fintype_le μ _) _
    _ ≤ μ {ω | ∃ s, e₀ < |X ω 0 s - x 0 s|} +
          ∑ _r : N.R, ENNReal.ofReal
            (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)) :=
        add_le_add_right (Finset.sum_le_sum fun r _ =>
          (Y r).uniform_lln_bound hV (mul_nonneg hM hT) hη_pos) _

/-- **Process-level Kurtz Law of Large Numbers (asymptotic convergence in probability on `[0, T]`).**
As `V → ∞`, if the initial density `X_V(0)` converges to `x(0)` in probability, then the uniform
path error `sup_{t ∈ [0, T]} ∑_s |X_V(t)_s - x(t)_s|` converges to `0` in probability. -/
theorem kurtz_process_lln_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : Network S) (lam : N.R → Concentration S → ℝ)
    {M L T ε : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T) (hε : 0 < ε)
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hlam_lip : ∀ r z₁ z₂, |lam r z₁ - lam r z₂| ≤ L * (∑ s, |z₁ s - z₂ s|))
    (Y : N.R → UnitRateClock μ)
    {x : ℝ → Concentration S} (X : ℝ → Ω → ℝ → Concentration S)
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hX_bdd : ∀ V > 0, ∀ ω, ∃ E ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |X V ω t s - x t s| ≤ E)
    (hX_int : ∀ V > 0, ∀ ω r, IntervalIntegrable (fun u => lam r (X V ω u)) volume 0 T)
    (he_int : ∀ V > 0, ∀ ω, IntervalIntegrable (fun u => ∑ s, |X V ω u s - x u s|) volume 0 T)
    (hX_eq : ∀ V > 0, ∀ ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X V ω t s = X V ω 0 s +
        ∑ r : N.R, ((Y r).count ω (V * ∫ u in (0 : ℝ)..t, lam r (X V ω u)) / V) *
          N.reactionVector r s)
    (hinit : ∀ δ > 0, Tendsto (fun V : ℝ => μ {ω | ∃ s, δ < |X V ω 0 s - x 0 s|}) atTop (𝓝 0)) :
    Tendsto (fun V : ℝ => μ {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s, |X V ω t s - x t s|})
      atTop (𝓝 0) := by
  let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  let η : ℝ := ε * Real.exp (-(L * C * T)) / (2 * (C + 1))
  let e₀ : ℝ := ε * Real.exp (-(L * C * T)) / (2 * ((Fintype.card S : ℝ) + 1))
  have hη_pos : 0 < η := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  have he₀_pos : 0 < e₀ := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  have hreal : Tendsto (fun V : ℝ =>
      4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2))
      atTop (𝓝 0) := by
    have hrew : (fun V : ℝ =>
        4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)) =
        fun V : ℝ =>
          (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / η ^ 2) * V⁻¹ := by
      funext V; field_simp
    rw [hrew]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hterm : Tendsto (fun V : ℝ => ENNReal.ofReal
      (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)))
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hsum : Tendsto (fun V : ℝ =>
      ∑ _r : N.R, ENNReal.ofReal
        (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)))
      atTop (𝓝 0) := by
    have hconst : (fun V : ℝ =>
        ∑ _r : N.R, ENNReal.ofReal
          (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2))) =
        fun V : ℝ => (Fintype.card N.R : ℝ≥0∞) * ENNReal.ofReal
          (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)) := by
      funext V
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    simpa using ENNReal.Tendsto.const_mul hterm (Or.inr (ENNReal.natCast_ne_top _))
  have hrhs : Tendsto (fun V : ℝ =>
      μ {ω | ∃ s, e₀ < |X V ω 0 s - x 0 s|} +
      ∑ _r : N.R, ENNReal.ofReal
        (4 * ((⌈2 * (M * T) / η⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V * η ^ 2)))
      atTop (𝓝 0) := by
    simpa using (hinit e₀ he₀_pos).add hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact N.kurtz_process_lln_bound lam hM hL hT hV hε hlam_nn hlam_bdd hlam_lip Y hx_int hx_eq
    (hX_bdd V hV) (hX_int V hV) (he_int V hV) (hX_eq V hV)

end Network
end CRNT
