import CRNT.Stochastic.PoissonCLT
import CRNT.Stochastic.KurtzProcessLLN
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.Integration

/-!
# Poisson–Gaussian Quantile `L²` Convergence & Kolmogorov's Maximal Inequality

This module provides the two analytic-probabilistic engines behind the quantile-block
Poisson–Brownian strong coupling (`CRNT.Stochastic.PoissonBrownianCoupling`):

1. **Standard normal CDF & Poisson quantile (`stdNormalCDF`, `poissonQuantile`)**:
   - `stdNormalCDF x = (gaussianReal 0 1 (Iic x)).toReal` is strictly increasing, `1`-Lipschitz
     (hence continuous), maps `ℝ` onto `(0, 1)`, and pushes `gaussianReal 0 1` onto the uniform
     law on `(0, 1)`.
   - `poissonQuantile lam u` is the generalized inverse of `poissonCDF lam n = (poissonMeasure lam (Iic n)).toReal`,
     satisfying `HasLaw (fun ω => poissonQuantile lam (stdNormalCDF (Z ω))) (poissonMeasure lam) P`
     whenever `HasLaw Z (gaussianReal 0 1) P`.
2. **Quantile `L²` convergence (`tendsto_l2_poissonQuantile_gaussian`)**:
   - From `CRNT.tendsto_poissonFluct` and Mathlib's Portmanteau theorem
     (`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`), the standardized Poisson
     CDFs converge pointwise to `stdNormalCDF`.
   - Pointwise CDF convergence + strict monotonicity of `stdNormalCDF` imply pointwise convergence
     of the standardized Poisson quantile `f_λ(x) := (Q_λ(Φ(x)) - λ) / √λ → x` for every `x ∈ ℝ`.
   - Using the parallelogram law `(f_λ + x)² + (f_λ - x)² = 2 f_λ² + 2 x²`, exact unit second
     moments, and Fatou's lemma (`lintegral_liminf_le`), we conclude
     `∫ x, ((Q_λ(Φ(x)) - λ)/√λ - x)² ∂gaussianReal 0 1 → 0` as `λ → ∞`.
3. **Kolmogorov's maximal inequality (`kolmogorov_maximal_inequality`)**:
   - For any finite sequence `ξ : Fin K → Ω → ℝ` of independent mean-zero `L²` random variables
     and any `δ > 0`,
     `P(∃ k : Fin K, δ < |∑_{j ≤ k} ξ_j|) ≤ ENNReal.ofReal ((∑_j E[ξ_j²]) / δ²)`.

Nothing here is an axiom or a `sorry`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Stochastic

/-! ## 1. Standard normal CDF `Φ` -/

/-- The standard normal cumulative distribution function `Φ(x) = N(0,1)((-∞, x])`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1 (Iic x)).toReal

theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  ENNReal.toReal_nonneg

theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := by
  unfold stdNormalCDF
  have h1 : gaussianReal 0 1 (Iic x) ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

theorem gaussianReal_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioc a b) := by
  rw [gaussianReal_apply 0 one_ne_zero (Ioc a b)]
  have hsupp : Function.support (gaussianPDF 0 1) = Set.univ :=
    support_gaussianPDF one_ne_zero
  rw [setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
  rw [hsupp, Set.univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  have hdisj : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun x hx1 hx2 =>
    not_lt_of_ge hx1 hx2.1
  have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab.le
  have hpos : 0 < gaussianReal 0 1 (Ioc a b) := gaussianReal_Ioc_pos hab
  have hadd : gaussianReal 0 1 (Iic b) =
      gaussianReal 0 1 (Iic a) + gaussianReal 0 1 (Ioc a b) := by
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (by
    rw [hadd]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne')

theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  unfold stdNormalCDF
  have hsub : Ioc (x - 1) x ⊆ Iic x := fun _ h => h.2
  have hpos : 0 < gaussianReal 0 1 (Iic x) :=
    lt_of_lt_of_le (gaussianReal_Ioc_pos (by linarith)) (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  unfold stdNormalCDF
  have hsub : Ioc x (x + 1) ⊆ (Iic x)ᶜ := fun y hy => by
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact hy.1
  have hpos : 0 < gaussianReal 0 1 (Iic x)ᶜ :=
    lt_of_lt_of_le (gaussianReal_Ioc_pos (by linarith)) (measure_mono hsub)
  have hcompl : gaussianReal 0 1 (Iic x) + gaussianReal 0 1 (Iic x)ᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hlt : gaussianReal 0 1 (Iic x) < 1 := by
    rw [← hcompl]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt

theorem stdNormalCDF_mem_Ioo (x : ℝ) : stdNormalCDF x ∈ Ioo (0 : ℝ) 1 :=
  ⟨stdNormalCDF_pos x, stdNormalCDF_lt_one x⟩

theorem gaussianPDFReal_std_le_one (t : ℝ) : gaussianPDFReal 0 1 t ≤ 1 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.two_le_pi]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by norm_num))
  have hexp_nn : 0 ≤ Real.exp (-t ^ 2 / 2) := (Real.exp_pos _).le
  have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

theorem stdNormalCDF_lipschitz : LipschitzWith 1 stdNormalCDF := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr (stdNormalCDF_strictMono.monotone hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hmeas_eq : gaussianReal 0 1 (Iic b) =
      gaussianReal 0 1 (Iic a) + gaussianReal 0 1 (Ioc a b) := by
    have hdisj : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun x hx1 hx2 =>
      not_lt_of_ge hx1 hx2.1
    have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  have hsub_eq : stdNormalCDF b - stdNormalCDF a = (gaussianReal 0 1 (Ioc a b)).toReal := by
    unfold stdNormalCDF
    rw [hmeas_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  rw [hsub_eq, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg 0 1 t)]
  have hint1 : IntegrableOn (gaussianPDFReal 0 1) (Ioc a b) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc ∫ t in Ioc a b, gaussianPDFReal 0 1 t
      ≤ ∫ _t in Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t _ => gaussianPDFReal_std_le_one t
    _ = b - a := by simp [hab]

theorem stdNormalCDF_continuous : Continuous stdNormalCDF :=
  stdNormalCDF_lipschitz.continuous

theorem stdNormalCDF_tendsto_zero : Tendsto stdNormalCDF atBot (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => stdNormalCDF (-(n : ℝ))) atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := fun a b hab =>
      Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hab))
    have hinter : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    have hlim := tendsto_measure_iInter_atTop
      (μ := gaussianReal 0 1) (fun n => measurableSet_Iic.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at hlim
    have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa [Function.comp_def, stdNormalCDF] using htoReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnat) ε hε
  rw [Filter.eventually_atBot]
  refine ⟨-(N : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stdNormalCDF_nonneg x)]
  have hle : stdNormalCDF x ≤ stdNormalCDF (-(N : ℝ)) := stdNormalCDF_strictMono.monotone hx
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stdNormalCDF_nonneg _)] at hN'
  exact lt_of_le_of_lt hle hN'

theorem stdNormalCDF_tendsto_one : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => stdNormalCDF (n : ℝ)) atTop (𝓝 1) := by
    have hmono : Monotone (fun n : ℕ => Iic (n : ℝ)) := fun a b hab =>
      Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
    have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hn⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hmono
    rw [hunion, measure_univ] at hlim
    have htoReal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
    simpa [Function.comp_def, stdNormalCDF] using htoReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnat) ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (stdNormalCDF_le_one x))]
  have hge : stdNormalCDF (N : ℝ) ≤ stdNormalCDF x := stdNormalCDF_strictMono.monotone hx
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (stdNormalCDF_le_one _))] at hN'
  linarith

/-- For every `u ∈ (0, 1)`, there exists a unique `x : ℝ` with `stdNormalCDF x = u`. -/
theorem exists_stdNormalCDF_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ x : ℝ, stdNormalCDF x = u := by
  obtain ⟨a, ha⟩ := (stdNormalCDF_tendsto_zero.eventually (gt_mem_nhds hu0)).exists
  obtain ⟨b, hb⟩ := (stdNormalCDF_tendsto_one.eventually (lt_mem_nhds hu1)).exists
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := stdNormalCDF_strictMono hlt
    linarith
  have hmem : u ∈ Icc (stdNormalCDF a) (stdNormalCDF b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab stdNormalCDF_continuous.continuousOn hmem
  exact ⟨x, hx⟩

/-- For any `u ∈ (0, 1)`, the standard Gaussian probability that `Φ(x) ≤ u` is exactly `u`. -/
theorem gaussianReal_stdNormalCDF_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    gaussianReal 0 1 {x : ℝ | stdNormalCDF x ≤ u} = ENNReal.ofReal u := by
  obtain ⟨x₀, hx₀⟩ := exists_stdNormalCDF_eq hu0 hu1
  have hset : {x : ℝ | stdNormalCDF x ≤ u} = Iic x₀ := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_Iic]
    rw [← hx₀]
    exact stdNormalCDF_strictMono.le_iff_le
  rw [hset, ← hx₀, stdNormalCDF, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ## 2. Poisson CDF and generalized inverse (quantile) function -/

/-- The cumulative distribution function of `poissonMeasure lam`. -/
noncomputable def poissonCDF (lam : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure lam (Iic n)).toReal

theorem poissonCDF_monotone (lam : ℝ≥0) : Monotone (poissonCDF lam) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hab))

theorem poissonCDF_nonneg (lam : ℝ≥0) (n : ℕ) : 0 ≤ poissonCDF lam n :=
  ENNReal.toReal_nonneg

theorem poissonCDF_le_one (lam : ℝ≥0) (n : ℕ) : poissonCDF lam n ≤ 1 := by
  unfold poissonCDF
  have h1 : poissonMeasure lam (Iic n) ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

theorem poissonCDF_tendsto_one (lam : ℝ≥0) : Tendsto (poissonCDF lam) atTop (𝓝 1) := by
  have hmono : Monotone (fun n : ℕ => Iic n) := fun a b hab => Iic_subset_Iic.mpr hab
  have hunion : (⋃ n : ℕ, Iic n) = Set.univ := by
    ext k; exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ⟨k, Set.mem_Iic.mpr le_rfl⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := poissonMeasure lam) hmono
  rw [hunion, measure_univ] at hlim
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
  exact htoReal

theorem poissonCDF_pos {lam : ℝ≥0} (n : ℕ) : 0 < poissonCDF lam n := by
  unfold poissonCDF
  have h0 : (0 : ℕ) ∈ Iic n := Nat.zero_le n
  have hpos : 0 < poissonMeasure lam {0} := by
    rw [poissonMeasure_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hle : poissonMeasure lam {0} ≤ poissonMeasure lam (Iic n) :=
    measure_mono (Set.singleton_subset_iff.mpr h0)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' (measure_ne_top _ _)

theorem poissonCDF_lt_one_of_pos {lam : ℝ≥0} (hlam : 0 < lam) (n : ℕ) :
    poissonCDF lam n < 1 := by
  unfold poissonCDF
  have hsub : ({n + 1} : Set ℕ) ⊆ (Iic n)ᶜ := by
    intro k hk
    simp only [Set.mem_singleton_iff] at hk
    simp [hk]
  have hpos : 0 < poissonMeasure lam {n + 1} := by
    rw [poissonMeasure_singleton]
    have hlamR : (0 : ℝ) < (lam : ℝ) := hlam
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hcompl_pos : 0 < poissonMeasure lam (Iic n)ᶜ :=
    lt_of_lt_of_le hpos (measure_mono hsub)
  have hcompl : poissonMeasure lam (Iic n) + poissonMeasure lam (Iic n)ᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hlt : poissonMeasure lam (Iic n) < 1 := by
    rw [← hcompl]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hcompl_pos.ne'
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt

theorem exists_poissonCDF_ge (lam : ℝ≥0) {u : ℝ} (hu : u < 1) :
    ∃ n : ℕ, u ≤ poissonCDF lam n := by
  obtain ⟨n, hn⟩ := ((poissonCDF_tendsto_one lam).eventually (lt_mem_nhds hu)).exists
  exact ⟨n, hn.le⟩

/-- Generalized inverse (quantile function) of `poissonMeasure lam`. -/
noncomputable def poissonQuantile (lam : ℝ≥0) (u : ℝ) : ℕ :=
  open Classical in
  if h : u < 1 then Nat.find (exists_poissonCDF_ge lam h) else 0

theorem poissonQuantile_le_iff {lam : ℝ≥0} {u : ℝ} (hu : u < 1) (n : ℕ) :
    poissonQuantile lam u ≤ n ↔ u ≤ poissonCDF lam n := by
  classical
  simp only [poissonQuantile, dite_eq_left hu, Nat.find_le_iff]
  constructor
  · rintro ⟨m, hmn, hm⟩
    exact hm.trans (poissonCDF_monotone lam hmn)
  · intro h
    exact ⟨n, le_rfl, h⟩

theorem measurable_poissonQuantile (lam : ℝ≥0) : Measurable (poissonQuantile lam) := by
  refine measurable_to_countable' fun n : ℕ => ?_
  have hset : poissonQuantile lam ⁻¹' {n} =
      if n = 0 then
        {u : ℝ | u < 1 ∧ u ≤ poissonCDF lam 0} ∪ {u : ℝ | ¬ (u < 1)}
      else
        {u : ℝ | u < 1 ∧ poissonCDF lam (n - 1) < u ∧ u ≤ poissonCDF lam n} := by
    ext u
    split_ifs with hn0
    · subst hn0
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred]
      by_cases hu : u < 1
      · simp only [hu, true_and, not_true_eq_false, or_false]
        rw [← Nat.le_zero, poissonQuantile_le_iff hu 0]
      · classical
        simp [poissonQuantile, hu]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred]
      by_cases hu : u < 1
      · simp only [hu, true_and]
        have h1 : poissonQuantile lam u = n ↔ poissonQuantile lam u ≤ n ∧ ¬ poissonQuantile lam u ≤ n - 1 := by
          omega
        rw [h1, poissonQuantile_le_iff hu n, poissonQuantile_le_iff hu (n - 1), not_le, and_comm]
      · classical
        simp [poissonQuantile, hu, Ne.symm hn0]
  rw [hset]
  split_ifs
  · exact ((measurableSet_Iio).inter measurableSet_Iic).union measurableSet_Iio.compl
  · exact (measurableSet_Iio).inter ((measurableSet_Ioi).inter measurableSet_Iic)

/-- **Exact quantile coupling law**: pushing `gaussianReal 0 1` through `poissonQuantile lam ∘ stdNormalCDF`
produces `poissonMeasure lam` identically. -/
theorem hasLaw_poissonQuantile_stdNormalCDF_id (lam : ℝ≥0) :
    HasLaw (fun x : ℝ => poissonQuantile lam (stdNormalCDF x))
      (poissonMeasure lam) (gaussianReal 0 1) := by
  have hmeas : Measurable (fun x : ℝ => poissonQuantile lam (stdNormalCDF x)) :=
    (measurable_poissonQuantile lam).comp stdNormalCDF_continuous.measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun n => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton n)]
  by_cases hlam : lam = 0
  · subst hlam
    have hcdf0 : poissonCDF 0 0 = 1 := by
      unfold poissonCDF
      have h1 : (Iic (0 : ℕ) : Set ℕ) = {0} := by ext k; simp
      rw [h1, poissonMeasure_singleton]
      simp
    have hq0 : ∀ x : ℝ, poissonQuantile 0 (stdNormalCDF x) = 0 := by
      intro x
      rw [← Nat.le_zero, poissonQuantile_le_iff (stdNormalCDF_lt_one x) 0, hcdf0]
      exact stdNormalCDF_le_one x
    by_cases hn : n = 0
    · subst hn
      have hpre : (fun x : ℝ => poissonQuantile 0 (stdNormalCDF x)) ⁻¹' {0} = Set.univ := by
        ext x; simp [hq0 x]
      rw [hpre, measure_univ, poissonMeasure_singleton]
      simp
    · have hpre : (fun x : ℝ => poissonQuantile 0 (stdNormalCDF x)) ⁻¹' {n} = ∅ := by
        ext x; simp [hq0 x, Ne.symm hn]
      rw [hpre, measure_empty, poissonMeasure_singleton]
      simp [zero_pow hn]
  · have hlam_pos : 0 < lam := pos_iff_ne_zero.mpr hlam
    by_cases hn : n = 0
    · subst hn
      have hpre : (fun x : ℝ => poissonQuantile lam (stdNormalCDF x)) ⁻¹' {0} =
          {x : ℝ | stdNormalCDF x ≤ poissonCDF lam 0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred]
        rw [← Nat.le_zero, poissonQuantile_le_iff (stdNormalCDF_lt_one x) 0]
      rw [hpre, gaussianReal_stdNormalCDF_le (poissonCDF_pos 0) (poissonCDF_lt_one_of_pos hlam_pos 0)]
      unfold poissonCDF
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      congr 1; ext k; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hpre : (fun x : ℝ => poissonQuantile lam (stdNormalCDF x)) ⁻¹' {m + 1} =
          {x : ℝ | stdNormalCDF x ≤ poissonCDF lam (m + 1)} \
            {x : ℝ | stdNormalCDF x ≤ poissonCDF lam m} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred]
        have h1 : poissonQuantile lam (stdNormalCDF x) = m + 1 ↔
            poissonQuantile lam (stdNormalCDF x) ≤ m + 1 ∧ ¬ poissonQuantile lam (stdNormalCDF x) ≤ m := by
          omega
        rw [h1, poissonQuantile_le_iff (stdNormalCDF_lt_one x) (m + 1),
          poissonQuantile_le_iff (stdNormalCDF_lt_one x) m]
      have hsub : {x : ℝ | stdNormalCDF x ≤ poissonCDF lam m} ⊆
          {x : ℝ | stdNormalCDF x ≤ poissonCDF lam (m + 1)} := fun x hx =>
        hx.trans (poissonCDF_monotone lam (Nat.le_succ m))
      have hm_meas : MeasurableSet {x : ℝ | stdNormalCDF x ≤ poissonCDF lam m} :=
        measurableSet_le stdNormalCDF_continuous.measurable measurable_const
      rw [hpre, measure_sdiff hsub hm_meas.nullMeasurableSet (measure_ne_top _ _),
        gaussianReal_stdNormalCDF_le (poissonCDF_pos (m + 1)) (poissonCDF_lt_one_of_pos hlam_pos (m + 1)),
        gaussianReal_stdNormalCDF_le (poissonCDF_pos m) (poissonCDF_lt_one_of_pos hlam_pos m)]
      unfold poissonCDF
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hsubN : (Iic m : Set ℕ) ⊆ Iic (m + 1) := Iic_subset_Iic.mpr (Nat.le_succ m)
      have hdiffN : (Iic (m + 1) : Set ℕ) \ Iic m = {m + 1} := by
        ext k
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff]
        omega
      rw [← measure_sdiff hsubN measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), hdiffN]

/-- General `HasLaw` pushforward version of `hasLaw_poissonQuantile_stdNormalCDF_id`. -/
theorem hasLaw_poissonQuantile_stdNormalCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (lam : ℝ≥0) :
    HasLaw (fun ω => poissonQuantile lam (stdNormalCDF (Z ω))) (poissonMeasure lam) P :=
  (hasLaw_poissonQuantile_stdNormalCDF_id lam).comp hZ

/-! ## 3. Quantile `L²` convergence `E[((Q_λ(Φ(Z)) - λ)/√λ - Z)²] → 0` -/

/-- Standardized Poisson quantile evaluated at `Φ(x)`. -/
noncomputable def poissonStdQuantile (lam : ℝ≥0) (x : ℝ) : ℝ :=
  ((poissonQuantile lam (stdNormalCDF x) : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)

theorem measurable_poissonStdQuantile (lam : ℝ≥0) : Measurable (poissonStdQuantile lam) := by
  unfold poissonStdQuantile
  have h1 : Measurable (fun x : ℝ => (poissonQuantile lam (stdNormalCDF x) : ℝ)) :=
    measurable_from_top.comp ((measurable_poissonQuantile lam).comp stdNormalCDF_continuous.measurable)
  exact (h1.sub measurable_const).div_const _

/-- Exact unit second moment of `poissonStdQuantile lam` under `gaussianReal 0 1` for `lam > 0`. -/
theorem lintegral_sq_poissonStdQuantile {lam : ℝ≥0} (hlam : 0 < lam) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x) ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hlaw := hasLaw_poissonQuantile_stdNormalCDF_id lam
  have hlamR : (0 : ℝ) < (lam : ℝ) := hlam
  have hmap : ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x) ^ 2) ∂(gaussianReal 0 1) =
      ∫⁻ n : ℕ, ENNReal.ofReal ((((n : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)) ^ 2)
        ∂(poissonMeasure lam) := by
    change ∫⁻ x : ℝ,
        (fun n : ℕ => ENNReal.ofReal ((((n : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)) ^ 2))
          ((fun x => poissonQuantile lam (stdNormalCDF x)) x) ∂(gaussianReal 0 1) = _
    rw [← lintegral_map' (f := fun n : ℕ => ENNReal.ofReal ((((n : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)) ^ 2))
      measurable_from_top.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  rw [hmap]
  have hdiv : ∀ n : ℕ,
      ENNReal.ofReal ((((n : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)) ^ 2) =
        ENNReal.ofReal (((n : ℝ) - (lam : ℝ)) ^ 2) / ENNReal.ofReal (lam : ℝ) := by
    intro n
    rw [div_pow, Real.sq_sqrt hlamR.le, ENNReal.ofReal_div_of_pos hlamR]
  simp_rw [hdiv, div_eq_mul_inv]
  rw [lintegral_mul_const _ measurable_from_top, poissonMeasure_secondMoment_centered lam]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hlamR).ne' ENNReal.ofReal_ne_top

/-- Exact unit second moment of the identity under `gaussianReal 0 1`. -/
theorem lintegral_sq_id_stdGaussian :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x)]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at hv
  have hint_eq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa [integral_id_gaussianReal] using hv
  rw [hint_eq, ENNReal.ofReal_one]

/-- Pointwise CDF convergence of `poissonFluct (r k)` to `stdNormalCDF` via Portmanteau. -/
theorem tendsto_poissonFluct_Iic {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) (y : ℝ) :
    Tendsto (fun k => (poissonFluct (r k) (Iic y)).toReal) atTop (𝓝 (stdNormalCDF y)) := by
  have hweak := tendsto_poissonFluct hr
  have hnull : stdGaussianPM (frontier (Iic y)) = 0 := by
    have hfr : frontier (Iic y) = {y} := frontier_Iic
    rw [hfr]
    change (gaussianReal 0 1 {y}).toNNReal = 0
    have h0 : gaussianReal 0 1 {y} = 0 :=
      @measure_singleton _ _ (gaussianReal 0 1) (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero) y
    rw [h0]; rfl
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hnull
  have hcoe : Tendsto (fun k => ((poissonFluctPM (r k) (Iic y) : ℝ≥0) : ℝ)) atTop
      (𝓝 ((stdGaussianPM (Iic y) : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hlim
  have heq : (fun k => ((poissonFluctPM (r k) (Iic y) : ℝ≥0) : ℝ)) =
      fun k => (poissonFluct (r k) (Iic y)).toReal := by
    ext k; rfl
  have heq2 : ((stdGaussianPM (Iic y) : ℝ≥0) : ℝ) = stdNormalCDF y := rfl
  rwa [heq, heq2] at hcoe

/-- Pointwise convergence of the standardized Poisson quantile: for every `x : ℝ`,
`poissonStdQuantile (r k) x → x` as `r k → ∞`. -/
theorem tendsto_poissonStdQuantile_pointwise {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun k => poissonStdQuantile (r k) x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhi_lt : stdNormalCDF x < stdNormalCDF (x + ε / 2) :=
    stdNormalCDF_strictMono (by linarith)
  have hlo_lt : stdNormalCDF (x - ε / 2) < stdNormalCDF x :=
    stdNormalCDF_strictMono (by linarith)
  have hev_hi : ∀ᶠ k in atTop, stdNormalCDF x < (poissonFluct (r k) (Iic (x + ε / 2))).toReal :=
    (tendsto_poissonFluct_Iic hr (x + ε / 2)).eventually (lt_mem_nhds hhi_lt)
  have hev_lo : ∀ᶠ k in atTop, (poissonFluct (r k) (Iic (x - ε / 2))).toReal < stdNormalCDF x :=
    (tendsto_poissonFluct_Iic hr (x - ε / 2)).eventually (gt_mem_nhds hlo_lt)
  have hev_pos : ∀ᶠ k in atTop, (0 : ℝ) < (r k : ℝ) :=
    hr.eventually (eventually_gt_atTop 0)
  have hev_big : ∀ᶠ k in atTop, 2 / ε < Real.sqrt (r k : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp hr).eventually (eventually_gt_atTop (2 / ε))
  have hev_nonneg : ∀ᶠ k in atTop, 0 ≤ (r k : ℝ) + (x + ε / 2) * Real.sqrt (r k : ℝ) := by
    have hdiv : Tendsto (fun k => Real.sqrt (r k : ℝ) + (x + ε / 2)) atTop atTop :=
      Filter.Tendsto.atTop_add (Real.tendsto_sqrt_atTop.comp hr) tendsto_const_nhds
    filter_upwards [hev_pos, hdiv.eventually (eventually_ge_atTop 0)] with k hk_pos hk_sum
    have hsq : (r k : ℝ) = Real.sqrt (r k : ℝ) * Real.sqrt (r k : ℝ) :=
      (Real.mul_self_sqrt hk_pos.le).symm
    have hsqrt_nn : 0 ≤ Real.sqrt (r k : ℝ) := Real.sqrt_nonneg _
    nlinarith
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hev_hi.and (hev_lo.and (hev_pos.and (hev_big.and hev_nonneg))))
  refine ⟨K, fun k hk => ?_⟩
  rcases hK k hk with ⟨hhi, hlo, hrpos, hbig, hnn⟩
  have hsq_pos : 0 < Real.sqrt (r k : ℝ) := Real.sqrt_pos.mpr hrpos
  -- Relate `poissonFluct (r k) (Iic y)` to `poissonCDF (r k) ⌊r k + y * √(r k)⌋₊`.
  have hfluct_eq : ∀ y : ℝ,
      poissonFluct (r k) (Iic y) =
        poissonMeasure (r k) {n : ℕ | ((n : ℝ) - (r k : ℝ)) / Real.sqrt (r k : ℝ) ≤ y} := by
    intro y
    unfold poissonFluct
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.map_apply (by fun_prop) (measurableSet_Iic.preimage (by fun_prop)),
      Measure.map_apply measurable_from_top
        ((measurableSet_Iic.preimage (by fun_prop)).preimage (by fun_prop))]
    congr 1
    ext n
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred]
    rw [div_eq_inv_mul, sub_eq_add_neg]
  -- Upper bound: `poissonStdQuantile (r k) x ≤ x + ε / 2`.
  have hupper : poissonStdQuantile (r k) x ≤ x + ε / 2 := by
    set m : ℕ := ⌊(r k : ℝ) + (x + ε / 2) * Real.sqrt (r k : ℝ)⌋₊
    have hset_hi : {n : ℕ | ((n : ℝ) - (r k : ℝ)) / Real.sqrt (r k : ℝ) ≤ x + ε / 2} = Iic m := by
      ext n
      simp only [Set.mem_ofPred, Set.mem_Iic, m]
      rw [Nat.le_floor_iff hnn, div_le_iff₀ hsq_pos]
      constructor <;> intro h <;> linarith
    have hcdf_gt : stdNormalCDF x < poissonCDF (r k) m := by
      unfold poissonCDF
      rwa [hfluct_eq (x + ε / 2), hset_hi] at hhi
    have hq_le : poissonQuantile (r k) (stdNormalCDF x) ≤ m :=
      (poissonQuantile_le_iff (stdNormalCDF_lt_one x) m).mpr hcdf_gt.le
    have hcast : (poissonQuantile (r k) (stdNormalCDF x) : ℝ) ≤
        (r k : ℝ) + (x + ε / 2) * Real.sqrt (r k : ℝ) :=
      (Nat.cast_le.mpr hq_le).trans (Nat.floor_le hnn)
    unfold poissonStdQuantile
    rw [div_le_iff₀ hsq_pos]
    linarith
  -- Lower bound: `x - ε < poissonStdQuantile (r k) x`.
  have hlower : x - ε < poissonStdQuantile (r k) x := by
    by_cases hneg : (r k : ℝ) + (x - ε / 2) * Real.sqrt (r k : ℝ) < 0
    · -- Even `0` gives `(0 - r k) / √(r k) > x - ε / 2 > x - ε`!
      unfold poissonStdQuantile
      have h0 : 0 ≤ (poissonQuantile (r k) (stdNormalCDF x) : ℝ) := Nat.cast_nonneg _
      have h1 : x - ε / 2 < (0 - (r k : ℝ)) / Real.sqrt (r k : ℝ) := by
        rw [lt_div_iff₀ hsq_pos]; linarith
      have h2 : (0 - (r k : ℝ)) / Real.sqrt (r k : ℝ) ≤
          ((poissonQuantile (r k) (stdNormalCDF x) : ℝ) - (r k : ℝ)) / Real.sqrt (r k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hsq_pos.le
      linarith
    · push Not at hneg
      set m : ℕ := ⌊(r k : ℝ) + (x - ε / 2) * Real.sqrt (r k : ℝ)⌋₊
      have hset_lo : {n : ℕ | ((n : ℝ) - (r k : ℝ)) / Real.sqrt (r k : ℝ) ≤ x - ε / 2} = Iic m := by
        ext n
        simp only [Set.mem_ofPred, Set.mem_Iic, m]
        rw [Nat.le_floor_iff hneg, div_le_iff₀ hsq_pos]
        constructor <;> intro h <;> linarith
      have hcdf_lt : poissonCDF (r k) m < stdNormalCDF x := by
        unfold poissonCDF
        rwa [hfluct_eq (x - ε / 2), hset_lo] at hlo
      have hq_gt : m < poissonQuantile (r k) (stdNormalCDF x) := by
        by_contra hle
        push Not at hle
        have := (poissonQuantile_le_iff (stdNormalCDF_lt_one x) m).mp hle
        linarith
      have hm_gt : (r k : ℝ) + (x - ε / 2) * Real.sqrt (r k : ℝ) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((r k : ℝ) + (x - ε / 2) * Real.sqrt (r k : ℝ))
        linarith
      have hq_ge : (m : ℝ) + 1 ≤ (poissonQuantile (r k) (stdNormalCDF x) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hq_gt)
      have hinv : 1 / Real.sqrt (r k : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hsq_pos]
        have := (div_lt_iff₀ hε).mp hbig
        linarith
      unfold poissonStdQuantile
      rw [lt_div_iff₀ hsq_pos]
      have : (x - ε) * Real.sqrt (r k : ℝ) < (x - ε / 2) * Real.sqrt (r k : ℝ) := by nlinarith
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Sequential `L²` convergence of the Poisson–Gaussian quantile coupling**:
for every `r : ℕ → ℝ≥0` with `r k → ∞`,
`∫⁻ x, ENNReal.ofReal ((poissonStdQuantile (r k) x - x)²) ∂N(0,1) → 0`. -/
theorem tendsto_lintegral_sq_poissonStdQuantile_sub {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) :
    Tendsto (fun k => ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile (r k) x - x) ^ 2)
      ∂(gaussianReal 0 1)) atTop (𝓝 0) := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun k x => ENNReal.ofReal ((poissonStdQuantile (r k) x + x) ^ 2)
  let d : ℕ → ℝ → ℝ≥0∞ := fun k x => ENNReal.ofReal ((poissonStdQuantile (r k) x - x) ^ 2)
  -- Parallelogram identity: `∫⁻ g k + ∫⁻ d k = 4` eventually (whenever `r k > 0`).
  have hsum_eq : ∀ᶠ k in atTop,
      (∫⁻ x, g k x ∂(gaussianReal 0 1)) + (∫⁻ x, d k x ∂(gaussianReal 0 1)) = 4 := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with k hk_pos
    have hlam_pos : 0 < r k := by exact_mod_cast hk_pos
    have hadd : ∀ x : ℝ, g k x + d k x =
        2 * ENNReal.ofReal ((poissonStdQuantile (r k) x) ^ 2) + 2 * ENNReal.ofReal (x ^ 2) := by
      intro x
      dsimp only [g, d]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hg_meas : Measurable (g k) :=
      (((measurable_poissonStdQuantile (r k)).add measurable_id).pow_const 2).ennreal_ofReal
    have hd_meas : Measurable (d k) :=
      (((measurable_poissonStdQuantile (r k)).sub measurable_id).pow_const 2).ennreal_ofReal
    have hq_meas : Measurable (fun x : ℝ => ENNReal.ofReal ((poissonStdQuantile (r k) x) ^ 2)) :=
      ((measurable_poissonStdQuantile (r k)).pow_const 2).ennreal_ofReal
    have hx_meas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) :=
      (measurable_id.pow_const 2).ennreal_ofReal
    rw [← lintegral_add_left hg_meas]
    simp_rw [hadd]
    rw [lintegral_add_left (hq_meas.const_mul 2), lintegral_const_mul _ hq_meas,
      lintegral_const_mul _ hx_meas, lintegral_sq_poissonStdQuantile hlam_pos,
      lintegral_sq_id_stdGaussian]
    norm_num
  -- By Fatou's lemma, `4 ≤ liminf (∫⁻ g k)`.
  have hfatou : (4 : ℝ≥0∞) ≤ liminf (fun k => ∫⁻ x, g k x ∂(gaussianReal 0 1)) atTop := by
    have hlim_pt : ∀ x : ℝ, liminf (fun k => g k x) atTop = 4 * ENNReal.ofReal (x ^ 2) := by
      intro x
      have ht : Tendsto (fun k => g k x) atTop (𝓝 (ENNReal.ofReal ((2 * x) ^ 2))) := by
        have h1 : Tendsto (fun k => (poissonStdQuantile (r k) x + x) ^ 2) atTop (𝓝 ((x + x) ^ 2)) :=
          ((tendsto_poissonStdQuantile_pointwise hr x).add tendsto_const_nhds).pow 2
        have h2 : (x + x) ^ 2 = (2 * x) ^ 2 := by ring
        rw [h2] at h1
        exact ENNReal.continuous_ofReal.tendsto _ |>.comp h1
      rw [ht.liminf_eq]
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hlhs : (4 : ℝ≥0∞) = ∫⁻ x : ℝ, liminf (fun k => g k x) atTop ∂(gaussianReal 0 1) := by
      simp_rw [hlim_pt]
      have hx2 : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) :=
        (measurable_id.pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul 4 hx2, lintegral_sq_id_stdGaussian, mul_one]
    rw [hlhs]
    refine lintegral_liminf_le fun k => ?_
    exact (((measurable_poissonStdQuantile (r k)).add measurable_id).pow_const 2).ennreal_ofReal
  -- Conclude `∫⁻ d k → 0` using `ENNReal.tendsto_atTop_zero`.
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε4 : 4 ≤ ε
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hsum_eq
    refine ⟨K, fun k hk => ?_⟩
    have hle : ∫⁻ x, d k x ∂(gaussianReal 0 1) ≤ 4 := le_trans le_add_self (hK k hk).le
    exact hle.trans hε4
  · push Not at hε4
    have hlt4 : 4 - ε < 4 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hε.ne'
    have hlt_liminf : 4 - ε < liminf (fun k => ∫⁻ x, g k x ∂(gaussianReal 0 1)) atTop :=
      lt_of_lt_of_le hlt4 hfatou
    have hev_g : ∀ᶠ k in atTop, 4 - ε < ∫⁻ x, g k x ∂(gaussianReal 0 1) :=
      eventually_lt_of_lt_liminf hlt_liminf
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hsum_eq.and hev_g)
    refine ⟨K, fun k hk => ?_⟩
    rcases hK k hk with ⟨hadd, hgt⟩
    by_contra hnot
    push Not at hnot
    have hsum_gt : 4 < (∫⁻ x, g k x ∂(gaussianReal 0 1)) + (∫⁻ x, d k x ∂(gaussianReal 0 1)) := by
      have h1 : 4 - ε + ε = 4 := tsub_add_cancel_of_le hε4.le
      rw [← h1]
      exact ENNReal.add_lt_add hgt hnot
    exact lt_irrefl 4 (hadd ▸ hsum_gt)

/-- **Continuous-parameter `L²` convergence of the Poisson–Gaussian quantile coupling**:
for every `ε > 0`, there exists `Λ₀ > 0` such that for every `lam : ℝ≥0` with `Λ₀ ≤ lam`,
`∫⁻ x, ENNReal.ofReal ((poissonStdQuantile lam x - x)²) ∂N(0,1) ≤ ENNReal.ofReal ε`. -/
theorem eventually_lintegral_sq_poissonStdQuantile_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ lam : ℝ≥0, Λ₀ ≤ (lam : ℝ) →
      ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2) ∂(gaussianReal 0 1) ≤
        ENNReal.ofReal ε := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ lam : ℝ≥0, ((k + 1 : ℕ) : ℝ) ≤ (lam : ℝ) ∧
      ENNReal.ofReal ε < ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2)
        ∂(gaussianReal 0 1) := fun k => hno ((k + 1 : ℕ) : ℝ) (by positivity)
  choose r hr_ge hr_gt using hex
  have hr_top : Tendsto (fun k => (r k : ℝ)) atTop atTop :=
    tendsto_atTop_mono hr_ge (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim := tendsto_lintegral_sq_poissonStdQuantile_sub hr_top
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε)
  exact not_lt_of_ge (hK K le_rfl) (hr_gt K)

/-! ## 4. Kolmogorov's maximal inequality for finite independent mean-zero `L²` sums -/

private theorem integrable_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      integrable_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Partial sum `∑_{j ≤ k} ξ j ω` on `Fin K`. -/
def finPartialSum {K : ℕ} {Ω : Type*} (ξ : Fin K → Ω → ℝ) (k : Fin K) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), ξ j ω

/-- **Kolmogorov's maximal inequality**:
if `ξ : Fin K → Ω → ℝ` are independent measurable mean-zero `L²` random variables under a
probability measure `P`, then for every `δ > 0`,
`P(∃ k : Fin K, δ < |∑_{j ≤ k} ξ j|) ≤ ENNReal.ofReal ((∑ j, ∫ (ξ j)²) / δ²)`. -/
theorem kolmogorov_maximal_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {ξ : Fin K → Ω → ℝ}
    (hind : iIndepFun ξ P)
    (hmeas : ∀ j : Fin K, Measurable (ξ j))
    (hmem2 : ∀ j : Fin K, MemLp (ξ j) 2 P)
    (hmean : ∀ j : Fin K, ∫ ω, ξ j ω ∂P = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    P {ω : Ω | ∃ k : Fin K, δ < |finPartialSum ξ k ω|} ≤
      ENNReal.ofReal ((∑ j : Fin K, ∫ ω, (ξ j ω) ^ 2 ∂P) / δ ^ 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have hempty : {ω : Ω | ∃ k : Fin 0, δ < |finPartialSum ξ k ω|} = ∅ := by
      ext ω; simp
    rw [hempty, measure_empty]
    exact bot_le
  · let S : Fin K → Ω → ℝ := finPartialSum ξ
    let S_all : Ω → ℝ := fun ω => ∑ j : Fin K, ξ j ω
    have hS_meas : ∀ k : Fin K, Measurable (S k) := fun k =>
      Finset.measurable_sum _ fun j _ => hmeas j
    have hS_all_meas : Measurable S_all := Finset.measurable_sum _ fun j _ => hmeas j
    have hmem2_sum : ∀ s : Finset (Fin K), MemLp (fun ω => ∑ j ∈ s, ξ j ω) 2 P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have : (fun ω => ∑ j ∈ insert a s, ξ j ω) = fun ω => ξ a ω + ∑ j ∈ s, ξ j ω := by
          ext ω; exact Finset.sum_insert ha
        rw [this]
        exact (hmem2 a).add ih
    have hS_mem2 : ∀ k : Fin K, MemLp (S k) 2 P := fun k => hmem2_sum _
    have hS_all_mem2 : MemLp S_all 2 P := hmem2_sum _
    have hS_all_sq_int : Integrable (fun ω => (S_all ω) ^ 2) P := hS_all_mem2.integrable_sq
    -- Disjoint first-exceedance events `A k`.
    let A : Fin K → Set Ω := fun k =>
      {ω : Ω | δ < |S k ω| ∧ ∀ j : Fin K, j < k → |S j ω| ≤ δ}
    have hA_meas : ∀ k : Fin K, MeasurableSet (A k) := fun k => by
      have heq : A k = {ω : Ω | δ < |S k ω|} ∩ ⋂ j : Fin K, ⋂ (_ : j < k), {ω : Ω | |S j ω| ≤ δ} := by
        ext ω; simp [A]
      rw [heq]
      exact (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas k))).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const)
    have hA_disj : Pairwise (Function.onFun Disjoint A) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (h2.2 k₁ hlt) h1.1
      · exact not_lt_of_ge (h1.2 k₂ hgt) h2.1
    have hA_union : (⋃ k : Fin K, A k) = {ω : Ω | ∃ k : Fin K, δ < |S k ω|} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred, A]
      constructor
      · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        classical
        let bad := Finset.univ.filter fun j : Fin K => δ < |S j ω|
        have hbad_ne : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        let k0 := bad.min' hbad_ne
        have hk0_mem : k0 ∈ bad := Finset.min'_mem bad hbad_ne
        refine ⟨k0, (Finset.mem_filter.mp hk0_mem).2, fun j hj => ?_⟩
        by_contra hgt
        push Not at hgt
        have hj_mem : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        exact not_le_of_gt hj (Finset.min'_le bad j hj_mem)
    -- On each `A k`, `δ² * P(A k) ≤ ∫_{A k} S_all²` via independence of `S k * 1_{A k}` and `S_all - S k`.
    have hAk_bound : ∀ k : Fin K,
        δ ^ 2 * (P (A k)).toReal ≤ ∫ ω in A k, (S_all ω) ^ 2 ∂P := by
      intro k
      let T_le : Finset (Fin K) := Finset.univ.filter (· ≤ k)
      let T_gt : Finset (Fin K) := Finset.univ.filter (fun j => k < j)
      have hdisj_T : Disjoint T_le T_gt := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact not_lt_of_ge h1 h2
      have hsplit : ∀ ω, S_all ω = S k ω + ∑ j ∈ T_gt, ξ j ω := by
        intro ω
        dsimp only [S_all, S, finPartialSum]
        have hunion : T_le ∪ T_gt = Finset.univ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            T_le, T_gt]
          exact le_or_gt j k
        rw [← Finset.sum_union hdisj_T, hunion]
      let R_k : Ω → ℝ := fun ω => ∑ j ∈ T_gt, ξ j ω
      have hRk_mem2 : MemLp R_k 2 P := hmem2_sum T_gt
      have hRk_int : Integrable R_k P := hRk_mem2.integrable one_le_two
      have hRk_mean : ∫ ω, R_k ω ∂P = 0 := by
        dsimp only [R_k]
        rw [integral_sum_real _ fun j _ => (hmem2 j).integrable one_le_two]
        simp [hmean]
      -- Show `IndepFun (Set.indicator (A k) (S k)) R_k P`.
      have hind_T := hind.indepFun_finset T_le T_gt hdisj_T hmeas
      let f_le : (T_le → ℝ) → ℝ := fun v =>
        if δ < |∑ j : T_le, v j| ∧
            ∀ j : Fin K, ∀ hj : j < k,
              |∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), v i| ≤ δ
        then ∑ j : T_le, v j else 0
      let f_gt : (T_gt → ℝ) → ℝ := fun v => ∑ j : T_gt, v j
      have hf_le_meas : Measurable f_le := by
        have hsum_all : Measurable (fun v : T_le → ℝ => ∑ j : T_le, v j) :=
          Finset.measurable_sum _ fun j _ => measurable_pi_apply j
        have hcond : MeasurableSet {v : T_le → ℝ |
            δ < |∑ j : T_le, v j| ∧
            ∀ j : Fin K, ∀ hj : j < k,
              |∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), v i| ≤ δ} := by
          have heq : {v : T_le → ℝ |
              δ < |∑ j : T_le, v j| ∧
              ∀ j : Fin K, ∀ hj : j < k,
                |∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), v i| ≤ δ} =
              {v : T_le → ℝ | δ < |∑ j : T_le, v j|} ∩
                ⋂ j : Fin K, ⋂ (_ : j < k),
                  {v : T_le → ℝ | |∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), v i| ≤ δ} := by
            ext v; simp
          rw [heq]
          exact (measurableSet_lt measurable_const (continuous_abs.measurable.comp hsum_all)).inter
            (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              measurableSet_le (continuous_abs.measurable.comp
                (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)) measurable_const)
        exact hsum_all.ite hcond measurable_const
      have hf_gt_meas : Measurable f_gt :=
        Finset.measurable_sum _ fun j _ => measurable_pi_apply j
      have hcomp_le : (fun ω => f_le (fun j : T_le => ξ j.1 ω)) = Set.indicator (A k) (S k) := by
        ext ω
        dsimp only [f_le, Set.indicator, A, S, finPartialSum]
        have hsum1 : (∑ j : T_le, ξ j.1 ω) = ∑ j ∈ T_le, ξ j ω :=
          Finset.sum_attach T_le (fun j => ξ j ω)
        have hsum2 : ∀ j : Fin K, j < k →
            (∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), ξ i.1 ω) =
              ∑ i ∈ Finset.univ.filter (· ≤ j), ξ i ω := by
          intro j hj
          refine Finset.sum_bij (fun i _ => i.1)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans hj.le⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
            (fun _ _ => rfl)
        have hiff : (δ < |∑ j : T_le, ξ j.1 ω| ∧
            ∀ j : Fin K, ∀ hj : j < k,
              |∑ i ∈ T_le.attach.filter (fun i => i.1 ≤ j), ξ i.1 ω| ≤ δ) ↔
            (δ < |∑ j ∈ T_le, ξ j ω| ∧ ∀ j : Fin K, j < k →
              |∑ i ∈ Finset.univ.filter (· ≤ j), ξ i ω| ≤ δ) := by
          rw [hsum1]
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun j hj => ?_⟩
          · rw [← hsum2 j hj]; exact h2 j hj
          · rw [hsum2 j hj]; exact h2 j hj
        simp only [Set.mem_ofPred]
        change (if _ then _ else _) = if (δ < |∑ j ∈ T_le, ξ j ω| ∧
            ∀ j : Fin K, j < k → |∑ i ∈ Finset.univ.filter (· ≤ j), ξ i ω| ≤ δ)
            then ∑ j ∈ T_le, ξ j ω else 0
        by_cases hcond : δ < |∑ j ∈ T_le, ξ j ω| ∧ ∀ j : Fin K, j < k →
            |∑ i ∈ Finset.univ.filter (· ≤ j), ξ i ω| ≤ δ
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, hsum1]
        · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]
      have hcomp_gt : (fun ω => f_gt (fun j : T_gt => ξ j.1 ω)) = R_k := by
        ext ω
        exact Finset.sum_attach T_gt (fun j => ξ j ω)
      have hind_ind : IndepFun (Set.indicator (A k) (S k)) R_k P := by
        rw [← hcomp_le, ← hcomp_gt]
        exact hind_T.comp hf_le_meas hf_gt_meas
      have hcross_zero : ∫ ω in A k, S k ω * R_k ω ∂P = 0 := by
        have hrew : ∫ ω in A k, S k ω * R_k ω ∂P =
            ∫ ω, (Set.indicator (A k) (S k) ω) * R_k ω ∂P := by
          rw [← integral_indicator (hA_meas k)]
          congr 1; ext ω
          by_cases h : ω ∈ A k <;> simp [h]
        rw [hrew, hind_ind.integral_fun_mul_eq_mul_integral
          ((hS_meas k).indicator (hA_meas k)).aestronglyMeasurable
          (Finset.measurable_sum _ fun j _ => hmeas j).aestronglyMeasurable,
          hRk_mean, mul_zero]
      have hSk_sq_int : IntegrableOn (fun ω => (S k ω) ^ 2) (A k) P :=
        (hS_mem2 k).integrable_sq.integrableOn
      have hRk_sq_int : IntegrableOn (fun ω => (R_k ω) ^ 2) (A k) P :=
        hRk_mem2.integrable_sq.integrableOn
      have hprod_int : IntegrableOn (fun ω => 2 * (S k ω * R_k ω)) (A k) P :=
        (((hS_mem2 k).integrable_mul hRk_mem2).const_mul 2).integrableOn
      have hexpand : ∫ ω in A k, (S_all ω) ^ 2 ∂P =
          (∫ ω in A k, (S k ω) ^ 2 ∂P) + (∫ ω in A k, (R_k ω) ^ 2 ∂P) := by
        have hpt : ∀ ω, (S_all ω) ^ 2 = (S k ω) ^ 2 + 2 * (S k ω * R_k ω) + (R_k ω) ^ 2 := by
          intro ω; rw [hsplit ω]; ring
        simp_rw [hpt]
        have hadd1 : ∫ ω in A k, ((S k ω) ^ 2 + 2 * (S k ω * R_k ω) + (R_k ω) ^ 2) ∂P =
            (∫ ω in A k, ((S k ω) ^ 2 + 2 * (S k ω * R_k ω)) ∂P) + ∫ ω in A k, (R_k ω) ^ 2 ∂P :=
          integral_add (hSk_sq_int.add hprod_int) hRk_sq_int
        have hadd2 : ∫ ω in A k, ((S k ω) ^ 2 + 2 * (S k ω * R_k ω)) ∂P =
            (∫ ω in A k, (S k ω) ^ 2 ∂P) + ∫ ω in A k, 2 * (S k ω * R_k ω) ∂P :=
          integral_add hSk_sq_int hprod_int
        rw [hadd1, hadd2, integral_const_mul, hcross_zero, mul_zero, add_zero]
      have hge1 : δ ^ 2 * (P (A k)).toReal ≤ ∫ ω in A k, (S k ω) ^ 2 ∂P := by
        calc δ ^ 2 * (P (A k)).toReal
            = ∫ _ω in A k, δ ^ 2 ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ ω in A k, (S k ω) ^ 2 ∂P :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hSk_sq_int (hA_meas k)
                fun ω hω => by
                  have h1 : δ ≤ |S k ω| := le_of_lt hω.1
                  simpa [sq_abs] using pow_le_pow_left₀ hδ.le h1 2
      have hRk_nn : 0 ≤ ∫ ω in A k, (R_k ω) ^ 2 ∂P :=
        integral_nonneg fun ω => sq_nonneg _
      linarith
    -- Sum `hAk_bound` over `k : Fin K`.
    have hsum_meas : (P (⋃ k : Fin K, A k)).toReal = ∑ k : Fin K, (P (A k)).toReal := by
      rw [measure_iUnion hA_disj hA_meas, tsum_fintype, ENNReal.toReal_sum fun k _ => measure_ne_top _ _]
    have hsum_int : ∑ k : Fin K, ∫ ω in A k, (S_all ω) ^ 2 ∂P =
        ∫ ω in ⋃ k : Fin K, A k, (S_all ω) ^ 2 ∂P := by
      rw [← integral_biUnion_finset Finset.univ (fun k _ => hA_meas k)
        (fun k₁ _ k₂ _ hne => hA_disj hne) (fun k _ => hS_all_sq_int.integrableOn)]
      congr 1; ext ω; simp
    have hle_total : ∫ ω in ⋃ k : Fin K, A k, (S_all ω) ^ 2 ∂P ≤ ∫ ω, (S_all ω) ^ 2 ∂P :=
      setIntegral_le_integral hS_all_sq_int (ae_of_all _ fun ω => sq_nonneg _)
    -- Compute `∫ S_all² = ∑ j, ∫ (ξ j)²` by pairwise independence & mean zero.
    have hvar_sum : ∫ ω, (S_all ω) ^ 2 ∂P = ∑ j : Fin K, ∫ ω, (ξ j ω) ^ 2 ∂P := by
      have hexp : ∀ ω, (S_all ω) ^ 2 = ∑ i : Fin K, ∑ j : Fin K, ξ i ω * ξ j ω := by
        intro ω
        dsimp only [S_all]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      have hint_ij : ∀ i j : Fin K, Integrable (fun ω => ξ i ω * ξ j ω) P := fun i j =>
        (hmem2 i).integrable_mul (hmem2 j)
      rw [integral_sum_real Finset.univ (f := fun i ω => ∑ j : Fin K, ξ i ω * ξ j ω)
        fun i _ => integrable_sum_real Finset.univ fun j _ => hint_ij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum_real Finset.univ (f := fun j ω => ξ i ω * ξ j ω)
        fun j _ => hint_ij i j]
      rw [Finset.sum_eq_single i]
      · simp_rw [sq]
      · intro j _ hji
        rw [(hind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
          (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable, hmean i, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hreal_bound : (P {ω : Ω | ∃ k : Fin K, δ < |S k ω|}).toReal ≤
        (∑ j : Fin K, ∫ ω, (ξ j ω) ^ 2 ∂P) / δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm, ← hA_union, hsum_meas, Finset.mul_sum]
      calc ∑ k : Fin K, δ ^ 2 * (P (A k)).toReal
          ≤ ∑ k : Fin K, ∫ ω in A k, (S_all ω) ^ 2 ∂P :=
            Finset.sum_le_sum fun k _ => hAk_bound k
        _ = ∫ ω in ⋃ k : Fin K, A k, (S_all ω) ^ 2 ∂P := hsum_int
        _ ≤ ∫ ω, (S_all ω) ^ 2 ∂P := hle_total
        _ = ∑ j : Fin K, ∫ ω, (ξ j ω) ^ 2 ∂P := hvar_sum
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω : Ω | ∃ k : Fin K, δ < |S k ω|})]
    exact ENNReal.ofReal_le_ofReal hreal_bound

end Stochastic
end CRNT
