import CRNT.Stochastic.CanonicalBrownianMotion
import CRNT.Stochastic.PoissonQuantileCLT
import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Poisson–Brownian Strong Coupling via Quantile-Block Approximation

This module constructs a canonical probability space carrying a genuine continuous standard
Brownian motion `W` (`IsBrownianReal`) coupled with genuine continuous-time unit-rate Poisson
clocks `Y_V` (`UnitRateClock`, with exact `Poisson(s)` marginals for every `s ≥ 0`) such that for
every horizon `M > 0` and every `η > 0`,

$$\lim_{V \to \infty} \mathbb{P}\!\left(\sup_{u \in [0, M]}
  \left|\frac{Y_V(Vu) - Vu}{\sqrt{V}} - W(u)\right| > \eta\right) = 0.$$

Main results (zero axioms, zero `sorry`):
* `coupledSingleMeasure`, `coupledBM`, `isBrownianReal_coupledBM`: canonical single-reaction
  coupled probability space carrying a continuous standard Brownian motion.
* `coupledPoissonNat`, `coupledPoisson`, `coupledPoisson_mono`, `coupledPoissonNat_hasLaw`,
  `coupledUnitRateClock`: genuine monotone counting process with exact `poissonMeasure s.toNNReal`
  marginals at every `s ≥ 0` (proved via Poisson–Binomial thinning) and `UnitRateClock` structure.
* `coupledPoisson_strong_approx_tendsto_zero`: uniform-on-`[0, M]` strong approximation in
  probability with block width `h(V) = M / (⌈V^{3/4}⌉ + 1)`.
* `coupledMultiMeasure`, `coupledMultiBM`, `coupledMultiPoisson`, `isBrownianReal_coupledMultiBM`,
  `iIndepFun_coupledMultiBM`, `coupledMultiUnitRateClock`,
  `coupledMultiPoisson_strong_approx_tendsto_zero`: `|R|`-dimensional independent product family.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Stochastic

/-! ## 1. Canonical single-reaction coupled probability space -/

/-- The uniform probability measure on `(0, 1)`. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  constructor
  simp [uniformUnitMeasure, Real.volume_Ioo]

/-- Infinite product of i.i.d. `Uniform(0, 1)` random variables indexed by `ℕ × ℕ`. -/
noncomputable def uniformInfMeasure : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × ℕ => uniformUnitMeasure)

instance isProbabilityMeasure_uniformInfMeasure : IsProbabilityMeasure uniformInfMeasure := by
  unfold uniformInfMeasure
  infer_instance

/-- Canonical single-reaction coupled sample space: a Brownian path and an infinite array of
independent `Uniform(0, 1)` within-block arrival times. -/
abbrev CoupledSingleΩ : Type := (ℝ≥0 → ℝ) × (ℕ × ℕ → ℝ)

/-- Canonical probability measure on `CoupledSingleΩ`. -/
noncomputable def coupledSingleMeasure : Measure CoupledSingleΩ :=
  wienerPreMeasure.prod uniformInfMeasure

instance isProbabilityMeasure_coupledSingleMeasure : IsProbabilityMeasure coupledSingleMeasure := by
  unfold coupledSingleMeasure
  infer_instance

/-- The continuous standard Brownian motion on `CoupledSingleΩ`. -/
noncomputable def coupledBM (t : ℝ≥0) (ω : CoupledSingleΩ) : ℝ :=
  canonicalBM t ω.1

theorem coupledBM_continuous (ω : CoupledSingleΩ) : Continuous (fun t : ℝ≥0 => coupledBM t ω) :=
  canonicalBM_continuous ω.1

theorem coupledBM_zero (ω : CoupledSingleΩ) : coupledBM 0 ω = 0 :=
  canonicalBM_zero ω.1

theorem measurable_coupledBM (t : ℝ≥0) : Measurable (coupledBM t) :=
  (measurable_canonicalBM t).comp measurable_fst

theorem measurePreserving_coupledFst :
    MeasurePreserving (Prod.fst : CoupledSingleΩ → (ℝ≥0 → ℝ))
      coupledSingleMeasure wienerPreMeasure where
  measurable := measurable_fst
  map_eq := by
    unfold coupledSingleMeasure
    rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- `coupledBM` is a genuine continuous standard Brownian motion under `coupledSingleMeasure`. -/
theorem isBrownianReal_coupledBM : IsBrownianReal coupledBM coupledSingleMeasure := by
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ coupledBM_continuous⟩
  have h1 := isBrownianReal_canonicalBM.hasLaw I
  exact h1.comp measurePreserving_coupledFst.hasLaw

/-! ## 2. Quantile-block coupled Poisson process and exact Poisson marginals -/

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := le_max_left _ _

theorem clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_const.min measurable_id)

/-- Standardized Brownian increment on block `i` of width `h > 0`:
`Z_i(ω) = (B((i+1)h) - B(ih)) / √h`. -/
noncomputable def blockStdNormal (h : ℝ) (i : ℕ) (ω : ℝ≥0 → ℝ) : ℝ :=
  (canonicalBM (((i + 1 : ℕ) : ℝ) * h).toNNReal ω -
    canonicalBM ((i : ℝ) * h).toNNReal ω) / Real.sqrt h

theorem measurable_blockStdNormal (h : ℝ) (i : ℕ) : Measurable (blockStdNormal h i) :=
  ((measurable_canonicalBM _).sub (measurable_canonicalBM _)).div_const _

/-- Each `blockStdNormal h i` has exact law `gaussianReal 0 1` under `wienerPreMeasure` (`h > 0`). -/
theorem hasLaw_blockStdNormal {h : ℝ} (hh : 0 < h) (i : ℕ) :
    HasLaw (blockStdNormal h i) (gaussianReal 0 1) wienerPreMeasure := by
  set t₁ : ℝ≥0 := ((i + 1 : ℕ) : ℝ≥0) * h.toNNReal
  set t₀ : ℝ≥0 := (i : ℝ≥0) * h.toNNReal
  have ht₁ : (((i + 1 : ℕ) : ℝ) * h).toNNReal = t₁ := by
    ext
    simp only [t₁, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh.le,
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le)]
  have ht₀ : ((i : ℝ) * h).toNNReal = t₀ := by
    ext
    simp only [t₀, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh.le,
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le)]
  have hdist : nndist (t₁ : ℝ) (t₀ : ℝ) = h.toNNReal := by
    ext
    rw [coe_nndist, Real.dist_eq]
    have hsub : (t₁ : ℝ) - (t₀ : ℝ) = h := by
      simp only [t₁, t₀, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh.le]
      push_cast; ring
    rw [hsub, abs_of_pos hh, Real.coe_toNNReal h hh.le]
  have hsub_law : HasLaw (fun ω => canonicalBM t₁ ω - canonicalBM t₀ ω)
      (gaussianReal 0 h.toNNReal) wienerPreMeasure := by
    rw [← hdist]
    exact isBrownianReal_canonicalBM.hasLaw_sub t₁ t₀
  have hdiv_law := gaussianReal_div_const hsub_law (Real.sqrt h)
  have hvar : h.toNNReal / NNReal.mk ((Real.sqrt h) ^ 2) (sq_nonneg _) = 1 := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal h hh.le, Real.sq_sqrt hh.le,
      div_self hh.ne', NNReal.coe_one]
  have hzero : (0 : ℝ) / Real.sqrt h = 0 := zero_div _
  have hdiv_law' : HasLaw (fun ω => (canonicalBM t₁ ω - canonicalBM t₀ ω) / Real.sqrt h)
      (gaussianReal 0 1) wienerPreMeasure := by
    convert hdiv_law using 1
    rw [hzero, hvar]
  have hfn : blockStdNormal h i = fun ω => (canonicalBM t₁ ω - canonicalBM t₀ ω) / Real.sqrt h := by
    ext ω; simp only [blockStdNormal, ht₁, ht₀]
  rw [hfn]
  exact hdiv_law'

/-- The block increments `(blockStdNormal h j)_{j : Fin K}` are mutually independent. -/
theorem iIndepFun_blockStdNormal {h : ℝ} (hh : 0 < h) (K : ℕ) :
    iIndepFun (fun j : Fin K => blockStdNormal h j.1) wienerPreMeasure := by
  let t : Fin (K + 1) → ℝ≥0 := fun k => (k.1 : ℝ≥0) * h.toNNReal
  have ht_mono : Monotone t := fun a b hab =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) bot_le
  have hind := isBrownianReal_canonicalBM.hasIndepIncrements K t ht_mono
  have hcomp := hind.comp (fun _ x => x / Real.sqrt h) (fun _ => measurable_id.div_const _)
  have heq : (fun (j : Fin K) => (fun x => x / Real.sqrt h) ∘
      (fun ω : ℝ≥0 → ℝ => canonicalBM (t j.succ) ω - canonicalBM (t j.castSucc) ω)) =
      fun j : Fin K => blockStdNormal h j.1 := by
    ext j ω
    simp only [Function.comp_def, blockStdNormal, t, Fin.val_succ, Fin.val_castSucc]
    congr 2
    · congr 1; ext
      simp only [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh.le,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le)]
    · congr 1; ext
      simp only [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh.le,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le)]
  rwa [heq] at hcomp

/-- The `i`-th block Poisson count `N_i = Q_{Vh}(Φ(Z_i))` as a function of the Brownian path. -/
noncomputable def blockCount (V h : ℝ) (i : ℕ) (ω : ℝ≥0 → ℝ) : ℕ :=
  poissonQuantile (V * h).toNNReal (stdNormalCDF (blockStdNormal h i ω))

theorem measurable_blockCount (V h : ℝ) (i : ℕ) : Measurable (blockCount V h i) :=
  (measurable_poissonQuantile _).comp
    (stdNormalCDF_continuous.measurable.comp (measurable_blockStdNormal h i))

theorem hasLaw_blockCount {V h : ℝ} (hh : 0 < h) (i : ℕ) :
    HasLaw (blockCount V h i) (poissonMeasure (V * h).toNNReal) wienerPreMeasure :=
  hasLaw_poissonQuantile_stdNormalCDF (hasLaw_blockStdNormal hh i) (V * h).toNNReal

theorem iIndepFun_blockCount {V h : ℝ} (hh : 0 < h) (K : ℕ) :
    iIndepFun (fun j : Fin K => blockCount V h j.1) wienerPreMeasure :=
  (iIndepFun_blockStdNormal hh K).comp
    (fun _ x => poissonQuantile (V * h).toNNReal (stdNormalCDF x))
    (fun _ => (measurable_poissonQuantile _).comp stdNormalCDF_continuous.measurable)

/-- Within-block arrival count for `n` i.i.d. `Uniform(0, 1)` marks in block `j` at fraction `p`. -/
noncomputable def binomialCount (j n : ℕ) (p : ℝ) (u : ℕ × ℕ → ℝ) : ℕ :=
  ∑ m ∈ Finset.range n, if clamp01 (u (j, m)) < p then 1 else 0

theorem measurable_binomialCount (j n : ℕ) (p : ℝ) : Measurable (binomialCount j n p) := by
  unfold binomialCount
  refine Finset.measurable_sum _ fun m _ => ?_
  have hcond : MeasurableSet {u : ℕ × ℕ → ℝ | clamp01 (u (j, m)) < p} :=
    measurableSet_lt (measurable_clamp01.comp (measurable_pi_apply (j, m))) measurable_const
  exact measurable_const.ite hcond measurable_const

/-- Exact Binomial(`n, p`) point probability for `binomialCount j n p` under `uniformInfMeasure`. -/
theorem uniformInfMeasure_binomialCount_eq (j n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ, uniformInfMeasure {u : ℕ × ℕ → ℝ | binomialCount j n p u = k} =
      if k ≤ n then ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) else 0 := by
  -- Single indicator probability under `uniformUnitMeasure`: `P(clamp01 x < p) = ENNReal.ofReal p`.
  have hber_one : ∀ m : ℕ,
      uniformInfMeasure {u : ℕ × ℕ → ℝ | clamp01 (u (j, m)) < p} = ENNReal.ofReal p := by
    intro m
    have hmp : MeasurePreserving (fun u : ℕ × ℕ → ℝ => u (j, m))
        uniformInfMeasure uniformUnitMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => uniformUnitMeasure) (j, m)
    have hpre : {u : ℕ × ℕ → ℝ | clamp01 (u (j, m)) < p} =
        (fun u : ℕ × ℕ → ℝ => u (j, m)) ⁻¹' {x : ℝ | clamp01 x < p} := rfl
    have hmeas_set : MeasurableSet {x : ℝ | clamp01 x < p} :=
      measurableSet_lt measurable_clamp01 measurable_const
    rw [hpre, hmp.measure_preimage hmeas_set.nullMeasurableSet, uniformUnitMeasure,
      Measure.restrict_apply hmeas_set]
    have hinter : {x : ℝ | clamp01 x < p} ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) p := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Ioo, clamp01]
      constructor
      · rintro ⟨hlt, hx0, hx1⟩
        have hmin : min 1 x = x := min_eq_right hx1.le
        have hmax : max 0 x = x := max_eq_right hx0.le
        rw [hmin, hmax] at hlt
        exact ⟨hx0, hlt⟩
      · rintro ⟨hx0, hxp⟩
        refine ⟨?_, hx0, lt_of_lt_of_le hxp hp1⟩
        have hmin : min 1 x = x := min_eq_right (lt_of_lt_of_le hxp hp1).le
        have hmax : max 0 x = x := max_eq_right hx0.le
        rw [hmin, hmax]; exact hxp
    rw [hinter, Real.volume_Ioo, sub_zero]
  have hber_zero : ∀ m : ℕ,
      uniformInfMeasure {u : ℕ × ℕ → ℝ | ¬ clamp01 (u (j, m)) < p} = ENNReal.ofReal (1 - p) := by
    intro m
    have hmeas_set : MeasurableSet {u : ℕ × ℕ → ℝ | clamp01 (u (j, m)) < p} :=
      measurableSet_lt (measurable_clamp01.comp (measurable_pi_apply (j, m))) measurable_const
    have hcompl : {u : ℕ × ℕ → ℝ | ¬ clamp01 (u (j, m)) < p} =
        {u : ℕ × ℕ → ℝ | clamp01 (u (j, m)) < p}ᶜ := rfl
    rw [hcompl, measure_compl hmeas_set (measure_ne_top _ _), measure_univ, hber_one m]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0]
  -- Independence of the coordinate marks in block `j`.
  have hind_all : iIndepFun (fun idx : ℕ × ℕ => fun u : ℕ × ℕ → ℝ => u idx) uniformInfMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => uniformUnitMeasure) (X := fun _ x => x)
      (fun _ => measurable_id)
  -- Induction on `n`.
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      have : {u : ℕ × ℕ → ℝ | binomialCount j 0 p u = 0} = Set.univ := by
        ext u; simp [binomialCount]
      simp [this]
    | succ k =>
      have : {u : ℕ × ℕ → ℝ | binomialCount j 0 p u = k + 1} = ∅ := by
        ext u; simp [binomialCount]
      simp [this]
  | succ n ih =>
    intro k
    -- Independence of `binomialCount j n p` (uses `(j, m)` for `m < n`) and `u (j, n)`.
    let S_prev : Finset (ℕ × ℕ) := (Finset.range n).image (fun m => (j, m))
    have hdisj : Disjoint S_prev {(j, n)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨m, hm, heq⟩
      have := Prod.mk.inj heq |>.2
      rw [Finset.mem_range] at hm
      omega
    have hind_step := hind_all.indepFun_finset S_prev {(j, n)} hdisj (fun idx => measurable_pi_apply idx)
    let f_prev : (S_prev → ℝ) → ℕ := fun v =>
      ∑ m ∈ (Finset.range n).attach,
        if clamp01 (v ⟨(j, m.1), Finset.mem_image.mpr ⟨m.1, m.2, rfl⟩⟩) < p then 1 else 0
    let f_cur : (({(j, n)} : Finset (ℕ × ℕ)) → ℝ) → ℕ := fun v =>
      if clamp01 (v ⟨(j, n), Finset.mem_singleton_self _⟩) < p then 1 else 0
    have hf_prev_meas : Measurable f_prev := by
      refine Finset.measurable_sum _ fun m _ => ?_
      have hcond : MeasurableSet {v : S_prev → ℝ |
          clamp01 (v ⟨(j, m.1), Finset.mem_image.mpr ⟨m.1, m.2, rfl⟩⟩) < p} :=
        measurableSet_lt (measurable_clamp01.comp (measurable_pi_apply _)) measurable_const
      exact measurable_const.ite hcond measurable_const
    have hf_cur_meas : Measurable f_cur := by
      have hcond : MeasurableSet {v : ({(j, n)} : Finset (ℕ × ℕ)) → ℝ |
          clamp01 (v ⟨(j, n), Finset.mem_singleton_self _⟩) < p} :=
        measurableSet_lt (measurable_clamp01.comp (measurable_pi_apply _)) measurable_const
      exact measurable_const.ite hcond measurable_const
    have hcomp_prev : (fun u => f_prev (fun idx : S_prev => u idx.1)) = binomialCount j n p := by
      ext u
      dsimp only [f_prev, binomialCount]
      exact Finset.sum_attach (Finset.range n) (fun m => if clamp01 (u (j, m)) < p then 1 else 0)
    have hcomp_cur : (fun u : ℕ × ℕ → ℝ => f_cur (fun idx : ({(j, n)} : Finset (ℕ × ℕ)) => u idx.1)) =
        fun u : ℕ × ℕ → ℝ => if clamp01 (u (j, n)) < p then 1 else 0 := rfl
    have hind_n : IndepFun (binomialCount j n p)
        (fun u => if clamp01 (u (j, n)) < p then 1 else 0) uniformInfMeasure := by
      rw [← hcomp_prev, ← hcomp_cur]
      exact hind_step.comp hf_prev_meas hf_cur_meas
    have hstep_eq : ∀ u, binomialCount j (n + 1) p u =
        binomialCount j n p u + (if clamp01 (u (j, n)) < p then 1 else 0) := fun u =>
      Finset.sum_range_succ _ n
    have hind_meas : ∀ a b : ℕ,
        uniformInfMeasure ({u | binomialCount j n p u = a} ∩
            {u | (if clamp01 (u (j, n)) < p then 1 else 0) = b}) =
          uniformInfMeasure {u | binomialCount j n p u = a} *
            uniformInfMeasure {u | (if clamp01 (u (j, n)) < p then 1 else 0) = b} := fun a b =>
      hind_n.measure_inter_preimage_eq_mul {a} {b} (measurableSet_singleton a) (measurableSet_singleton b)
    have hcur0 : uniformInfMeasure {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 0} =
        ENNReal.ofReal (1 - p) := by
      have : {u : ℕ × ℕ → ℝ | (if clamp01 (u (j, n)) < p then 1 else 0) = 0} =
          {u | ¬ clamp01 (u (j, n)) < p} := by
        ext u; simp only [Set.mem_ofPred]; split_ifs <;> simp_all
      rw [this, hber_zero n]
    have hcur1 : uniformInfMeasure {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 1} =
        ENNReal.ofReal p := by
      have : {u : ℕ × ℕ → ℝ | (if clamp01 (u (j, n)) < p then 1 else 0) = 1} =
          {u | clamp01 (u (j, n)) < p} := by
        ext u; simp only [Set.mem_ofPred]; split_ifs <;> simp_all
      rw [this, hber_one n]
    cases k with
    | zero =>
      have hset : {u | binomialCount j (n + 1) p u = 0} =
          {u | binomialCount j n p u = 0} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 0} := by
        ext u
        simp only [Set.mem_ofPred, Set.mem_inter_iff, hstep_eq, Nat.add_eq_zero_iff]
      rw [hset, hind_meas 0 0, ih 0, hcur0]
      simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        one_mul, Nat.sub_zero, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp1) n),
        pow_succ]
    | succ k =>
      have hset : {u | binomialCount j (n + 1) p u = k + 1} =
          ({u | binomialCount j n p u = k + 1} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 0}) ∪
          ({u | binomialCount j n p u = k} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 1}) := by
        ext u
        simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, hstep_eq]
        by_cases hc : clamp01 (u (j, n)) < p <;> simp [hc]
      have hdisj_u : Disjoint
          ({u | binomialCount j n p u = k + 1} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 0})
          ({u | binomialCount j n p u = k} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 1}) := by
        rw [Set.disjoint_left]
        rintro u ⟨h1, _⟩ ⟨h2, _⟩
        change binomialCount j n p u = k + 1 at h1
        change binomialCount j n p u = k at h2
        omega
      have hm2 : MeasurableSet
          ({u | binomialCount j n p u = k} ∩ {u | (if clamp01 (u (j, n)) < p then 1 else 0) = 1}) := by
        refine (measurable_binomialCount j n p (measurableSet_singleton k)).inter ?_
        have : {u : ℕ × ℕ → ℝ | (if clamp01 (u (j, n)) < p then 1 else 0) = 1} =
            {u | clamp01 (u (j, n)) < p} := by ext u; simp only [Set.mem_ofPred]; split_ifs <;> simp_all
        rw [this]
        exact measurableSet_lt (measurable_clamp01.comp (measurable_pi_apply (j, n))) measurable_const
      rw [hset, measure_union hdisj_u hm2, hind_meas (k + 1) 0, hind_meas k 1,
        ih (k + 1), ih k, hcur0, hcur1]
      by_cases hkn : k + 1 ≤ n + 1
      · rw [ite_eq_left hkn, ite_eq_left (Nat.le_of_succ_le_succ hkn)]
        by_cases hk1n : k + 1 ≤ n
        · rw [ite_eq_left hk1n,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
          have hsub2 : n + 1 - (k + 1) = n - k := by omega
          rw [hsub2, Nat.choose_succ_succ, Nat.cast_add, hsub1, pow_succ, pow_succ]
          ring
        · have hkn_eq : k = n := by omega
          subst hkn_eq
          rw [ite_eq_right hk1n, zero_mul, zero_add, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp [Nat.choose_self, pow_succ]
      · rw [ite_eq_right hkn, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp

private theorem tsum_ennreal_shift_zero (m : ℕ) (f : ℕ → ℝ≥0∞) (hf : ∀ i < m, f i = 0) :
    ∑' n : ℕ, f n = ∑' d : ℕ, f (d + m) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => ?_
    refine le_iSup_of_le N ?_
    by_cases hNm : N ≤ m
    · rw [Finset.sum_eq_zero fun i hi => hf i (lt_of_lt_of_le (Finset.mem_range.mp hi) hNm)]
      exact bot_le
    · rw [← Finset.sum_range_add_sum_Ico f (Nat.le_of_not_ge hNm),
        Finset.sum_eq_zero fun i hi => hf i (Finset.mem_range.mp hi), zero_add]
      have hbij : ∑ i ∈ Finset.Ico m N, f i = ∑ d ∈ Finset.range (N - m), f (d + m) :=
        Finset.sum_bij (fun i _ => i - m)
          (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h => by
            have := Finset.mem_Ico.mp hi₁; have := Finset.mem_Ico.mp hi₂; omega)
          (fun d hd => ⟨d + m, Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by
            have := Finset.mem_range.mp hd; omega⟩, Nat.add_sub_cancel d m⟩)
          (fun i hi => by congr 1; have := Finset.mem_Ico.mp hi; omega)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le N m))
  · refine iSup_le fun N => ?_
    refine le_iSup_of_le (N + m) ?_
    rw [← Finset.sum_range_add_sum_Ico f (Nat.le_add_left m N),
      Finset.sum_eq_zero fun i hi => hf i (Finset.mem_range.mp hi), zero_add]
    have hbij : ∑ d ∈ Finset.range N, f (d + m) = ∑ i ∈ Finset.Ico m (N + m), f i :=
      Finset.sum_bij (fun d _ => d + m)
        (fun d hd => Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, Nat.add_lt_add_right (Finset.mem_range.mp hd) m⟩)
        (fun _ _ _ _ h => Nat.add_right_cancel h)
        (fun i hi => ⟨i - m, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
          Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1⟩)
        (fun _ _ => rfl)
    rw [hbij]

/-- **Poisson–Binomial thinning identity**:
if `N ~ Poisson(a)` and conditionally on `N = n`, `C ~ Binomial(n, p)` (independently of `N`),
then `C ~ Poisson(a * p)`. -/
theorem hasLaw_withinBlock_poisson {V h r : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hr0 : 0 ≤ r) (hr_lt : r ≤ V * h) (j : ℕ) :
    HasLaw (fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) (r / (V * h)) ω.2)
      (poissonMeasure r.toNNReal) coupledSingleMeasure := by
  set a : ℝ := V * h
  have ha_pos : 0 < a := mul_pos hV hh
  set p : ℝ := r / a
  have hp0 : 0 ≤ p := div_nonneg hr0 ha_pos.le
  have hp1 : p ≤ 1 := (div_le_one ha_pos).mpr hr_lt
  have hmeas_fn : Measurable (fun ω : CoupledSingleΩ =>
      binomialCount j (blockCount V h j ω.1) p ω.2) := by
    refine measurable_to_countable' fun k : ℕ => ?_
    have hpre : (fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) p ω.2) ⁻¹' {k} =
        ⋃ n : ℕ, ({w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) := by
      ext ⟨w, u⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
      exact ⟨fun hk => ⟨blockCount V h j w, rfl, hk⟩, fun ⟨n, hn, hk⟩ => hn ▸ hk⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      (measurable_blockCount V h j (measurableSet_singleton n)).prod
        (measurable_binomialCount j n p (measurableSet_singleton k))
  refine ⟨hmeas_fn.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hmeas_fn (measurableSet_singleton k)]
  have hpre : (fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) p ω.2) ⁻¹' {k} =
      ⋃ n : ℕ, ({w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) := by
    ext ⟨w, u⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
    exact ⟨fun hk => ⟨blockCount V h j w, rfl, hk⟩, fun ⟨n, hn, hk⟩ => hn ▸ hk⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ =>
      {w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) := by
    intro n₁ n₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨w, u⟩ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hmeas_n : ∀ n : ℕ, MeasurableSet
      ({w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) := fun n =>
    (measurable_blockCount V h j (measurableSet_singleton n)).prod
      (measurable_binomialCount j n p (measurableSet_singleton k))
  rw [hpre, measure_iUnion hdisj hmeas_n]
  have hterm : ∀ n : ℕ,
      coupledSingleMeasure ({w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ
        {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) =
      if k ≤ n then
        ENNReal.ofReal (Real.exp (-a) * a ^ n / (n.factorial : ℝ) *
          ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)))
      else 0 := by
    intro n
    rw [coupledSingleMeasure, Measure.prod_prod]
    have hlaw_N := hasLaw_blockCount (V := V) hh j
    have hPN : wienerPreMeasure {w | blockCount V h j w = n} = poissonMeasure a.toNNReal {n} := by
      have := Measure.map_apply (μ := wienerPreMeasure) (measurable_blockCount V h j)
        (measurableSet_singleton n)
      rw [hlaw_N.map_eq] at this
      exact this.symm
    rw [hPN, poissonMeasure_singleton, Real.coe_toNNReal a ha_pos.le,
      uniformInfMeasure_binomialCount_eq j n hp0 hp1 k]
    split_ifs with hkn
    · rw [← ENNReal.ofReal_mul (by positivity)]
    · rw [mul_zero]
  simp_rw [hterm]
  -- Shift index `n = k + d` and evaluate the exponential series `∑' d, (a*(1-p))^d / d! = exp(a*(1-p))`.
  have hshift : (∑' n : ℕ, if k ≤ n then
      ENNReal.ofReal (Real.exp (-a) * a ^ n / (n.factorial : ℝ) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) else 0) =
      ∑' d : ℕ, ENNReal.ofReal (Real.exp (-a) * (a * p) ^ k / (k.factorial : ℝ) *
        ((a * (1 - p)) ^ d / (d.factorial : ℝ))) := by
    let g : ℕ → ℝ≥0∞ := fun n => if k ≤ n then
      ENNReal.ofReal (Real.exp (-a) * a ^ n / (n.factorial : ℝ) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) else 0
    have hsplit : ∑' n : ℕ, g n = ∑' d : ℕ, g (d + k) :=
      tsum_ennreal_shift_zero k g fun i hi => ite_eq_right (not_le_of_gt hi)
    change ∑' n : ℕ, g n = _
    rw [hsplit]
    refine tsum_congr fun d => ?_
    dsimp only [g]
    have hle : k ≤ d + k := Nat.le_add_left k d
    rw [ite_eq_left hle, Nat.add_sub_cancel, add_comm d k]
    congr 1
    have hchoose : ((k + d).choose k : ℝ) * (k.factorial : ℝ) * (d.factorial : ℝ) =
        ((k + d).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k d)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
    have hkd_ne : ((k + d).factorial : ℝ) ≠ 0 := by positivity
    have hch_eq : ((k + d).choose k : ℝ) / ((k + d).factorial : ℝ) =
        1 / ((k.factorial : ℝ) * (d.factorial : ℝ)) := by
      rw [div_eq_div_iff hkd_ne (mul_ne_zero hk_ne hd_ne), one_mul]
      linarith
    calc Real.exp (-a) * a ^ (k + d) / ((k + d).factorial : ℝ) *
          (((k + d).choose k : ℝ) * p ^ k * (1 - p) ^ d)
        = Real.exp (-a) * (a ^ k * a ^ d) / ((k + d).factorial : ℝ) *
          (((k + d).choose k : ℝ) * p ^ k * (1 - p) ^ d) := by rw [pow_add]
      _ = Real.exp (-a) * (a ^ k * p ^ k) * (a ^ d * (1 - p) ^ d) *
          (((k + d).choose k : ℝ) / ((k + d).factorial : ℝ)) := by ring
      _ = Real.exp (-a) * (a ^ k * p ^ k) * (a ^ d * (1 - p) ^ d) *
          (1 / ((k.factorial : ℝ) * (d.factorial : ℝ))) := by rw [hch_eq]
      _ = Real.exp (-a) * (a * p) ^ k / (k.factorial : ℝ) *
          ((a * (1 - p)) ^ d / (d.factorial : ℝ)) := by
          rw [mul_pow a p k, mul_pow a (1 - p) d]; ring
  rw [hshift]
  have hfactor : ∀ d : ℕ,
      ENNReal.ofReal (Real.exp (-a) * (a * p) ^ k / (k.factorial : ℝ) *
        ((a * (1 - p)) ^ d / (d.factorial : ℝ))) =
      ENNReal.ofReal (Real.exp (-a) * (a * p) ^ k / (k.factorial : ℝ)) *
        ENNReal.ofReal ((a * (1 - p)) ^ d / (d.factorial : ℝ)) := fun d =>
    ENNReal.ofReal_mul (by positivity)
  simp_rw [hfactor, ENNReal.tsum_mul_left]
  have hexp_sum : HasSum (fun d : ℕ => (a * (1 - p)) ^ d / (d.factorial : ℝ))
      (Real.exp (a * (1 - p))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * (1 - p))
  have hexp_enn : ∑' d : ℕ, ENNReal.ofReal ((a * (1 - p)) ^ d / (d.factorial : ℝ)) =
      ENNReal.ofReal (Real.exp (a * (1 - p))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hexp_sum.summable,
      hexp_sum.tsum_eq]
  rw [hexp_enn, ← ENNReal.ofReal_mul (by positivity), poissonMeasure_singleton,
    Real.coe_toNNReal r hr0]
  congr 1
  have hap : a * p = r := mul_div_cancel₀ r ha_pos.ne'
  have hexp_comb : Real.exp (-a) * Real.exp (a * (1 - p)) = Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    have : a * (1 - p) = a - r := by rw [mul_sub, mul_one, hap]
    linarith
  rw [hap]
  calc Real.exp (-a) * r ^ k / (k.factorial : ℝ) * Real.exp (a * (1 - p))
      = (Real.exp (-a) * Real.exp (a * (1 - p))) * r ^ k / (k.factorial : ℝ) := by ring
    _ = Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by rw [hexp_comb]

/-- The natural-valued quantile-block coupled Poisson process `Y_{V, h}(ω, s)` for `s ≥ 0`. -/
noncomputable def coupledPoissonNat (V h : ℝ) (ω : CoupledSingleΩ) (s : ℝ) : ℕ :=
  let j : ℕ := ⌊s / (V * h)⌋₊
  let r : ℝ := s - (j : ℝ) * (V * h)
  (∑ i ∈ Finset.range j, blockCount V h i ω.1) +
    binomialCount j (blockCount V h j ω.1) (r / (V * h)) ω.2

/-- The real-valued quantile-block coupled Poisson process (extended by `0` on `s < 0`). -/
noncomputable def coupledPoisson (V h : ℝ) (ω : CoupledSingleΩ) (s : ℝ) : ℝ :=
  if 0 ≤ s then (coupledPoissonNat V h ω s : ℝ) else 0

/-- Deterministic exact value at block endpoints `s = k * (V * h)`:
`coupledPoissonNat V h ω (k * (V * h)) = ∑ i ∈ range k, blockCount V h i ω.1`. -/
theorem coupledPoissonNat_grid {V h : ℝ} (hV : 0 < V) (hh : 0 < h)
    (ω : CoupledSingleΩ) (k : ℕ) :
    coupledPoissonNat V h ω ((k : ℝ) * (V * h)) =
      ∑ i ∈ Finset.range k, blockCount V h i ω.1 := by
  have ha : 0 < V * h := mul_pos hV hh
  unfold coupledPoissonNat
  have hdiv : (k : ℝ) * (V * h) / (V * h) = (k : ℝ) := mul_div_cancel_right₀ _ ha.ne'
  have hfl : ⌊(k : ℝ) * (V * h) / (V * h)⌋₊ = k := by rw [hdiv, Nat.floor_natCast]
  simp only [hfl, sub_self, zero_div]
  have hbin0 : binomialCount k (blockCount V h k ω.1) 0 ω.2 = 0 := by
    unfold binomialCount
    refine Finset.sum_eq_zero fun m _ => ?_
    exact ite_eq_right (not_lt_of_ge (clamp01_nonneg _))
  rw [hbin0, add_zero]

/-- **Deterministic monotonicity**: for every `ω`, `s ↦ coupledPoisson V h ω s` is monotone. -/
theorem coupledPoisson_mono {V h : ℝ} (hV : 0 < V) (hh : 0 < h) (ω : CoupledSingleΩ) :
    Monotone (coupledPoisson V h ω) := by
  have ha : 0 < V * h := mul_pos hV hh
  intro s₁ s₂ hs
  unfold coupledPoisson
  by_cases h1 : 0 ≤ s₁
  · have h2 : 0 ≤ s₂ := h1.trans hs
    rw [ite_eq_left h1, ite_eq_left h2]
    exact_mod_cast (by
      unfold coupledPoissonNat
      set j₁ : ℕ := ⌊s₁ / (V * h)⌋₊
      set j₂ : ℕ := ⌊s₂ / (V * h)⌋₊
      have hj : j₁ ≤ j₂ := Nat.floor_mono (div_le_div_of_nonneg_right hs ha.le)
      rcases hj.eq_or_lt with heq | hlt
      · rw [heq]
        refine Nat.add_le_add_left ?_ _
        unfold binomialCount
        refine Finset.sum_le_sum fun m _ => ?_
        have hr : (s₁ - (j₂ : ℝ) * (V * h)) / (V * h) ≤ (s₂ - (j₂ : ℝ) * (V * h)) / (V * h) :=
          div_le_div_of_nonneg_right (by linarith) ha.le
        split_ifs with c1 c2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le c1 hr) c2
        · exact Nat.zero_le 1
        · exact le_rfl
      · have hbin_le : binomialCount j₁ (blockCount V h j₁ ω.1)
            ((s₁ - (j₁ : ℝ) * (V * h)) / (V * h)) ω.2 ≤ blockCount V h j₁ ω.1 := by
          unfold binomialCount
          calc ∑ m ∈ Finset.range (blockCount V h j₁ ω.1),
                (if clamp01 (ω.2 (j₁, m)) < (s₁ - (j₁ : ℝ) * (V * h)) / (V * h) then 1 else 0)
              ≤ ∑ _m ∈ Finset.range (blockCount V h j₁ ω.1), 1 :=
                Finset.sum_le_sum fun m _ => by split_ifs <;> omega
            _ = blockCount V h j₁ ω.1 := by simp
        have hstep : (∑ i ∈ Finset.range j₁, blockCount V h i ω.1) + blockCount V h j₁ ω.1 =
            ∑ i ∈ Finset.range (j₁ + 1), blockCount V h i ω.1 :=
          (Finset.sum_range_succ _ j₁).symm
        have hsub : Finset.range (j₁ + 1) ⊆ Finset.range j₂ := Finset.range_mono (Nat.succ_le_of_lt hlt)
        have hsum_le : ∑ i ∈ Finset.range (j₁ + 1), blockCount V h i ω.1 ≤
            ∑ i ∈ Finset.range j₂, blockCount V h i ω.1 :=
          Finset.sum_le_sum_of_subset hsub
        dsimp only
        omega : coupledPoissonNat V h ω s₁ ≤ coupledPoissonNat V h ω s₂)
  · rw [ite_eq_right h1]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem measurable_coupledPoissonNat (V h s : ℝ) :
    Measurable (fun ω : CoupledSingleΩ => coupledPoissonNat V h ω s) := by
  unfold coupledPoissonNat
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_sum _ fun i _ => (measurable_blockCount V h i).comp measurable_fst
  · set j : ℕ := ⌊s / (V * h)⌋₊
    set p : ℝ := (s - (j : ℝ) * (V * h)) / (V * h)
    refine measurable_to_countable' fun k : ℕ => ?_
    have hpre : (fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) p ω.2) ⁻¹' {k} =
        ⋃ n : ℕ, ({w : ℝ≥0 → ℝ | blockCount V h j w = n} ×ˢ {u : ℕ × ℕ → ℝ | binomialCount j n p u = k}) := by
      ext ⟨w, u⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
      exact ⟨fun hk => ⟨blockCount V h j w, rfl, hk⟩, fun ⟨n, hn, hk⟩ => hn ▸ hk⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      (measurable_blockCount V h j (measurableSet_singleton n)).prod
        (measurable_binomialCount j n p (measurableSet_singleton k))

theorem measurable_coupledPoisson (V h s : ℝ) :
    Measurable (fun ω : CoupledSingleΩ => coupledPoisson V h ω s) := by
  unfold coupledPoisson
  split_ifs
  · exact measurable_from_top.comp (measurable_coupledPoissonNat V h s)
  · exact measurable_const

private theorem indepFun_prevBlocks_blockCount {V h : ℝ} (hh : 0 < h) (m : ℕ) :
    IndepFun (fun w : ℝ≥0 → ℝ => ∑ i ∈ Finset.range m, blockCount V h i w)
      (blockCount V h m) wienerPreMeasure := by
  have hind_m := iIndepFun_blockCount (V := V) hh (m + 1)
  let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => i.1 < m)
  let S₂ : Finset (Fin (m + 1)) := {⟨m, Nat.lt_succ_self m⟩}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  have hind_pair := hind_m.indepFun_finset S₁ S₂ hdisj (fun i => measurable_blockCount V h i.1)
  have hcomp1 : (fun w => ∑ i : S₁, blockCount V h i.1.1 w) =
      fun w => ∑ i ∈ Finset.range m, blockCount V h i w := by
    ext w
    refine Finset.sum_bij (fun i _ => i.1.1)
      (fun i _ => Finset.mem_range.mpr (Finset.mem_filter.mp i.2).2)
      (fun _ _ _ _ h => Subtype.ext (Fin.ext h))
      (fun b hb => ⟨⟨⟨b, Nat.lt_succ_of_lt (Finset.mem_range.mp hb)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hcomp2 : (fun w => (fun v : S₂ → ℕ => v ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_singleton_self _⟩)
        (fun i : S₂ => blockCount V h i.1.1 w)) = blockCount V h m := rfl
  rw [← hcomp1, ← hcomp2]
  exact hind_pair.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (measurable_pi_apply _)

/-- **Exact `Poisson(s)` marginal law for EVERY `s ≥ 0`**:
`HasLaw (coupledPoissonNat V h · s) (poissonMeasure s.toNNReal) coupledSingleMeasure`. -/
theorem coupledPoissonNat_hasLaw {V h s : ℝ} (hV : 0 < V) (hh : 0 < h) (hs : 0 ≤ s) :
    HasLaw (fun ω : CoupledSingleΩ => coupledPoissonNat V h ω s)
      (poissonMeasure s.toNNReal) coupledSingleMeasure := by
  have ha : 0 < V * h := mul_pos hV hh
  set j : ℕ := ⌊s / (V * h)⌋₊
  set r : ℝ := s - (j : ℝ) * (V * h)
  have hr0 : 0 ≤ r := by
    have := Nat.floor_le (div_nonneg hs ha.le)
    have h1 := (le_div_iff₀ ha).mp this
    linarith
  have hr_le : r ≤ V * h := by
    have := Nat.lt_floor_add_one (s / (V * h))
    have h1 := (div_lt_iff₀ ha).mp this
    linarith
  -- Step 1: `∑ i < j, blockCount V h i ω.1` has law `poissonMeasure ((j : ℝ) * (V * h)).toNNReal`.
  have hprev_law : ∀ m : ℕ,
      HasLaw (fun w : ℝ≥0 → ℝ => ∑ i ∈ Finset.range m, blockCount V h i w)
        (poissonMeasure ((m : ℝ) * (V * h)).toNNReal) wienerPreMeasure := by
    intro m
    induction m with
    | zero =>
      have h0 : (fun _ : ℝ≥0 → ℝ => (0 : ℕ)) = fun w => ∑ i ∈ Finset.range 0, blockCount V h i w := by
        ext w; simp
      rw [← h0]
      have hpo0 : poissonMeasure ((0 : ℕ) * (V * h)).toNNReal = Measure.dirac 0 := by
        simp only [Nat.cast_zero, zero_mul, Real.toNNReal_zero]
        refine Measure.ext_of_singleton fun k => ?_
        rw [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton k)]
        cases k <;> simp
      rw [hpo0]
      exact ⟨measurable_const.aemeasurable, by simp⟩
    | succ m ih =>
      have hind_sum_cur := indepFun_prevBlocks_blockCount (V := V) hh m
      have hadd := hind_sum_cur.hasLaw_add_poissonMeasure ih (hasLaw_blockCount hh m)
      have hsum_eq : (fun w => ∑ i ∈ Finset.range (m + 1), blockCount V h i w) =
          (fun w => ∑ i ∈ Finset.range m, blockCount V h i w) + blockCount V h m := by
        ext w; exact Finset.sum_range_succ _ m
      have hparam : ((m : ℝ) * (V * h)).toNNReal + (V * h).toNNReal =
          (((m + 1 : ℕ) : ℝ) * (V * h)).toNNReal := by
        ext
        simp only [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) ha.le),
          Real.coe_toNNReal _ ha.le]
        push_cast; ring
      rw [hsum_eq, ← hparam]
      exact hadd
  -- Step 2: `B_prev` (on `ω.1` via blocks `< j`) is independent of `withinCount` (uses block `j` and `ω.2`).
  have hind_prev_within :
      IndepFun (fun ω : CoupledSingleΩ => ∑ i ∈ Finset.range j, blockCount V h i ω.1)
        (fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) (r / (V * h)) ω.2)
        coupledSingleMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hind_W := indepFun_prevBlocks_blockCount (V := V) hh j
    -- Decompose both preimages by the value `n = blockCount V h j ω.1`.
    let E_A : Set (ℝ≥0 → ℝ) := (fun w => ∑ i ∈ Finset.range j, blockCount V h i w) ⁻¹' A
    have hEA_meas : MeasurableSet E_A :=
      (Finset.measurable_sum _ fun i _ => measurable_blockCount V h i) hA
    have hlhs_decomp :
        ((fun ω : CoupledSingleΩ => ∑ i ∈ Finset.range j, blockCount V h i ω.1) ⁻¹' A) ∩
        ((fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) (r / (V * h)) ω.2) ⁻¹' B) =
        ⋃ n : ℕ, ((E_A ∩ {w | blockCount V h j w = n}) ×ˢ
          {u | binomialCount j n (r / (V * h)) u ∈ B}) := by
      ext ⟨w, u⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred, E_A]
      exact ⟨fun ⟨h1, h2⟩ => ⟨blockCount V h j w, ⟨h1, rfl⟩, h2⟩,
        fun ⟨n, ⟨h1, hn⟩, h2⟩ => ⟨h1, hn ▸ h2⟩⟩
    have hrhs_decomp :
        ((fun ω : CoupledSingleΩ => binomialCount j (blockCount V h j ω.1) (r / (V * h)) ω.2) ⁻¹' B) =
        ⋃ n : ℕ, ({w | blockCount V h j w = n} ×ˢ
          {u | binomialCount j n (r / (V * h)) u ∈ B}) := by
      ext ⟨w, u⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
      exact ⟨fun hb => ⟨blockCount V h j w, rfl, hb⟩, fun ⟨n, hn, hb⟩ => by rw [hn]; exact hb⟩
    have hdisj1 : Pairwise (Function.onFun Disjoint fun n : ℕ =>
        (E_A ∩ {w | blockCount V h j w = n}) ×ˢ {u | binomialCount j n (r / (V * h)) u ∈ B}) := by
      intro n₁ n₂ hne; rw [Function.onFun, Set.disjoint_left]
      rintro ⟨w, u⟩ ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩; exact hne (h1.symm.trans h2)
    have hdisj2 : Pairwise (Function.onFun Disjoint fun n : ℕ =>
        {w | blockCount V h j w = n} ×ˢ {u | binomialCount j n (r / (V * h)) u ∈ B}) := by
      intro n₁ n₂ hne; rw [Function.onFun, Set.disjoint_left]
      rintro ⟨w, u⟩ ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
    have hm1 : ∀ n : ℕ, MeasurableSet
        ((E_A ∩ {w | blockCount V h j w = n}) ×ˢ {u | binomialCount j n (r / (V * h)) u ∈ B}) := fun n =>
      (hEA_meas.inter (measurable_blockCount V h j (measurableSet_singleton n))).prod
        (measurable_binomialCount j n _ hB)
    have hm2 : ∀ n : ℕ, MeasurableSet
        ({w | blockCount V h j w = n} ×ˢ {u | binomialCount j n (r / (V * h)) u ∈ B}) := fun n =>
      (measurable_blockCount V h j (measurableSet_singleton n)).prod
        (measurable_binomialCount j n _ hB)
    rw [hlhs_decomp, hrhs_decomp, measure_iUnion hdisj1 hm1, measure_iUnion hdisj2 hm2]
    have hfst : coupledSingleMeasure ((fun ω : CoupledSingleΩ =>
        ∑ i ∈ Finset.range j, blockCount V h i ω.1) ⁻¹' A) = wienerPreMeasure E_A := by
      have : (fun ω : CoupledSingleΩ => ∑ i ∈ Finset.range j, blockCount V h i ω.1) ⁻¹' A =
          E_A ×ˢ Set.univ := by ext ⟨w, u⟩; simp [E_A]
      rw [this, coupledSingleMeasure, Measure.prod_prod, measure_univ, mul_one]
    rw [hfst, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [coupledSingleMeasure, Measure.prod_prod, Measure.prod_prod]
    have hind_n : wienerPreMeasure (E_A ∩ {w | blockCount V h j w = n}) =
        wienerPreMeasure E_A * wienerPreMeasure {w | blockCount V h j w = n} :=
      hind_W.measure_inter_preimage_eq_mul A {n} hA (measurableSet_singleton n)
    rw [hind_n, mul_assoc]
  -- Step 3: combine `hprev_law` and `hasLaw_withinBlock_poisson`.
  have hprev_coupled : HasLaw (fun ω : CoupledSingleΩ => ∑ i ∈ Finset.range j, blockCount V h i ω.1)
      (poissonMeasure ((j : ℝ) * (V * h)).toNNReal) coupledSingleMeasure :=
    (hprev_law j).comp measurePreserving_coupledFst.hasLaw
  have hwithin_coupled := hasLaw_withinBlock_poisson hV hh hr0 hr_le j
  have hsum_law := hind_prev_within.hasLaw_add_poissonMeasure hprev_coupled hwithin_coupled
  have hparam : ((j : ℝ) * (V * h)).toNNReal + r.toNNReal = s.toNNReal := by
    ext
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) ha.le),
      Real.coe_toNNReal r hr0, Real.coe_toNNReal s hs, r]
    ring
  rw [← hparam]
  exact hsum_law

/-- The quantile-block coupled Poisson process is a genuine `UnitRateClock`. -/
noncomputable def coupledUnitRateClock {V h : ℝ} (hV : 0 < V) (hh : 0 < h) :
    UnitRateClock coupledSingleMeasure where
  count := coupledPoisson V h
  mono := coupledPoisson_mono hV hh
  measurable := measurable_coupledPoisson V h
  secondMoment_le s hs := by
    have hlaw := coupledPoissonNat_hasLaw hV hh hs
    have hfn : ∀ ω : CoupledSingleΩ,
        ENNReal.ofReal ((coupledPoisson V h ω s - s) ^ 2) =
          (fun n : ℕ => ENNReal.ofReal (((n : ℝ) - (s.toNNReal : ℝ)) ^ 2))
            (coupledPoissonNat V h ω s) := by
      intro ω
      simp [coupledPoisson, hs, Real.coe_toNNReal s hs]
    simp_rw [hfn]
    rw [← lintegral_map' (f := fun n : ℕ => ENNReal.ofReal (((n : ℝ) - (s.toNNReal : ℝ)) ^ 2))
      measurable_from_top.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
      poissonMeasure_secondMoment_centered s.toNNReal, Real.coe_toNNReal s hs]

/-! ## 3. Strong approximation on `[0, M]` -/

/-- Block width `h(V) = M / (⌈V^{3/4}⌉ + 1)`, so `λ = V h ≍ V^{1/4} → ∞` and `√V h ≍ V^{-1/4} → 0`. -/
noncomputable def blockCountK (V : ℝ) : ℕ :=
  ⌈Real.sqrt V * Real.sqrt (Real.sqrt V)⌉₊ + 1

noncomputable def blockWidth (V M : ℝ) : ℝ :=
  M / (blockCountK V : ℝ)

theorem blockCountK_pos (V : ℝ) : 0 < blockCountK V := Nat.succ_pos _

theorem blockWidth_pos {M : ℝ} (hM : 0 < M) (V : ℝ) : 0 < blockWidth V M :=
  div_pos hM (Nat.cast_pos.mpr (blockCountK_pos V))

theorem tendsto_mul_blockWidth_atTop {M : ℝ} (hM : 0 < M) {V : ℕ → ℝ}
    (hV : Tendsto V atTop atTop) :
    Tendsto (fun n => V n * blockWidth (V n) M) atTop atTop := by
  have h14 : Tendsto (fun n => (M / 3) * Real.sqrt (Real.sqrt (V n))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hV))
  refine tendsto_atTop_mono' atTop ?_ h14
  filter_upwards [hV.eventually (eventually_ge_atTop 1)] with n hn
  have hsq1 : 1 ≤ Real.sqrt (V n) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  have hsq2 : 1 ≤ Real.sqrt (Real.sqrt (V n)) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  have hprod_ge : 1 ≤ Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)) := by nlinarith
  have hK_le : (blockCountK (V n) : ℝ) ≤ 3 * (Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n))) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)) by positivity)
    unfold blockCountK
    push_cast
    linarith
  have hV_eq : V n = Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)) * Real.sqrt (Real.sqrt (V n)) := by
    have h1 : Real.sqrt (Real.sqrt (V n)) * Real.sqrt (Real.sqrt (V n)) = Real.sqrt (V n) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (V n) * Real.sqrt (V n) = V n := Real.mul_self_sqrt (by linarith)
    nlinarith
  unfold blockWidth
  rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr (blockCountK_pos (V n)))]
  calc (M / 3) * Real.sqrt (Real.sqrt (V n)) * (blockCountK (V n) : ℝ)
      ≤ (M / 3) * Real.sqrt (Real.sqrt (V n)) * (3 * (Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)))) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
    _ = M * (Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)) * Real.sqrt (Real.sqrt (V n))) := by ring
    _ = V n * M := by rw [← hV_eq, mul_comm]

theorem tendsto_sqrt_mul_blockWidth_zero {M : ℝ} (hM : 0 < M) {V : ℕ → ℝ}
    (hV : Tendsto V atTop atTop) :
    Tendsto (fun n => Real.sqrt (V n) * blockWidth (V n) M) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => M / Real.sqrt (Real.sqrt (V n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hV))
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _) (blockWidth_pos hM _).le) ?_ hlim
  filter_upwards [hV.eventually (eventually_gt_atTop 0)] with n hn
  have hsq1 : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr hn
  have hsq2 : 0 < Real.sqrt (Real.sqrt (V n)) := Real.sqrt_pos.mpr hsq1
  have hK_ge : Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)) ≤ (blockCountK (V n) : ℝ) := by
    have := Nat.le_ceil (Real.sqrt (V n) * Real.sqrt (Real.sqrt (V n)))
    unfold blockCountK
    push_cast; linarith
  unfold blockWidth
  rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr (blockCountK_pos (V n))) hsq2]
  nlinarith

/-- **Deterministic monotonicity sandwich**: on `[0, M]` with `K` blocks of width `h = M / K`,
the uniform coupled error is bounded by the maximum error on the `K` grid points plus the Brownian
modulus of continuity at scale `h` plus `√V * h`. -/
theorem deterministic_block_sandwich {y w : ℝ → ℝ} (hy_mono : Monotone y)
    {V M : ℝ} (hV : 0 < V) (hM : 0 < M) {K : ℕ} (hK : 0 < K)
    {η : ℝ} (hmesh : Real.sqrt V * (M / (K : ℝ)) ≤ η / 3)
    (hgrid0 : |y 0 / Real.sqrt V - w 0| ≤ η / 3)
    (hgrid : ∀ k : Fin K,
      |(y (V * (((k.1 + 1 : ℕ) : ℝ) * (M / (K : ℝ)))) -
        V * (((k.1 + 1 : ℕ) : ℝ) * (M / (K : ℝ)))) / Real.sqrt V -
        w (((k.1 + 1 : ℕ) : ℝ) * (M / (K : ℝ)))| ≤ η / 3)
    (hmod : ∀ s ∈ Icc (0 : ℝ) M, ∀ t ∈ Icc (0 : ℝ) M, |s - t| ≤ M / (K : ℝ) → |w s - w t| ≤ η / 3) :
    ∀ u ∈ Icc (0 : ℝ) M, |(y (V * u) - V * u) / Real.sqrt V - w u| ≤ η := by
  intro u hu
  set h : ℝ := M / (K : ℝ)
  have hh : 0 < h := div_pos hM (Nat.cast_pos.mpr hK)
  have hsq : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  set j : ℕ := min ⌊u / h⌋₊ (K - 1)
  have hj_lt : j < K := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hK zero_lt_one)
  have hlo : (j : ℝ) * h ≤ u := by
    have h1 : (j : ℝ) ≤ u / h :=
      (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le (div_nonneg hu.1 hh.le))
    exact (le_div_iff₀ hh).mp h1
  have hhi : u ≤ ((j + 1 : ℕ) : ℝ) * h := by
    by_cases hcase : ⌊u / h⌋₊ ≤ K - 1
    · have hjeq : j = ⌊u / h⌋₊ := min_eq_left hcase
      have hlt : u / h < (j : ℝ) + 1 := by rw [hjeq]; exact Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hh).mp hlt
      push_cast; linarith
    · have hjeq : j = K - 1 := min_eq_right (by omega)
      have hj1 : j + 1 = K := by omega
      rw [hj1]
      have hKh : (K : ℝ) * h = M := mul_div_cancel₀ M (Nat.cast_pos.mpr hK).ne'
      rw [hKh]; exact hu.2
  have hlo_mem : (j : ℝ) * h ∈ Icc (0 : ℝ) M := ⟨by positivity, hlo.trans hu.2⟩
  have hhi_mem : ((j + 1 : ℕ) : ℝ) * h ∈ Icc (0 : ℝ) M := by
    refine ⟨by positivity, ?_⟩
    have hleK : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    have hKh : (K : ℝ) * h = M := mul_div_cancel₀ M (Nat.cast_pos.mpr hK).ne'
    calc ((j + 1 : ℕ) : ℝ) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hleK hh.le
      _ = M := hKh
  have hstep : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
  have hmod_lo : |w u - w ((j : ℝ) * h)| ≤ η / 3 :=
    hmod u hu _ hlo_mem (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hmod_hi : |w (((j + 1 : ℕ) : ℝ) * h) - w u| ≤ η / 3 :=
    hmod _ hhi_mem u hu (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hgrid_hi : |(y (V * (((j + 1 : ℕ) : ℝ) * h)) - V * (((j + 1 : ℕ) : ℝ) * h)) / Real.sqrt V -
      w (((j + 1 : ℕ) : ℝ) * h)| ≤ η / 3 := hgrid ⟨j, hj_lt⟩
  have hgrid_lo : |(y (V * ((j : ℝ) * h)) - V * ((j : ℝ) * h)) / Real.sqrt V -
      w ((j : ℝ) * h)| ≤ η / 3 := by
    cases hj_eq : j with
    | zero => simpa using hgrid0
    | succ j' =>
      have hj'_lt : j' < K := by omega
      exact hgrid ⟨j', hj'_lt⟩
  have hmono_lo : y (V * ((j : ℝ) * h)) ≤ y (V * u) := hy_mono (mul_le_mul_of_nonneg_left hlo hV.le)
  have hmono_hi : y (V * u) ≤ y (V * (((j + 1 : ℕ) : ℝ) * h)) := hy_mono (mul_le_mul_of_nonneg_left hhi hV.le)
  have hsq_ne : Real.sqrt V ≠ 0 := hsq.ne'
  have hupper : (y (V * u) - V * u) / Real.sqrt V - w u ≤ η := by
    have h1 : (y (V * u) - V * u) / Real.sqrt V ≤
        (y (V * (((j + 1 : ℕ) : ℝ) * h)) - V * (((j + 1 : ℕ) : ℝ) * h)) / Real.sqrt V +
          Real.sqrt V * (((j + 1 : ℕ) : ℝ) * h - u) := by
      have halg : (y (V * (((j + 1 : ℕ) : ℝ) * h)) - V * u) / Real.sqrt V =
          (y (V * (((j + 1 : ℕ) : ℝ) * h)) - V * (((j + 1 : ℕ) : ℝ) * h)) / Real.sqrt V +
            Real.sqrt V * (((j + 1 : ℕ) : ℝ) * h - u) := by
        field_simp
        rw [Real.sq_sqrt hV.le]; ring
      rw [← halg]
      exact div_le_div_of_nonneg_right (by linarith) hsq.le
    have h2 : Real.sqrt V * (((j + 1 : ℕ) : ℝ) * h - u) ≤ Real.sqrt V * h :=
      mul_le_mul_of_nonneg_left (by linarith) hsq.le
    have h3 := (abs_le.mp hgrid_hi).2
    have h4 := (abs_le.mp hmod_hi).2
    linarith
  have hlower : -η ≤ (y (V * u) - V * u) / Real.sqrt V - w u := by
    have h1 : (y (V * ((j : ℝ) * h)) - V * ((j : ℝ) * h)) / Real.sqrt V -
          Real.sqrt V * (u - (j : ℝ) * h) ≤ (y (V * u) - V * u) / Real.sqrt V := by
      have halg : (y (V * ((j : ℝ) * h)) - V * u) / Real.sqrt V =
          (y (V * ((j : ℝ) * h)) - V * ((j : ℝ) * h)) / Real.sqrt V -
            Real.sqrt V * (u - (j : ℝ) * h) := by
        field_simp
        rw [Real.sq_sqrt hV.le]; ring
      rw [← halg]
      exact div_le_div_of_nonneg_right (by linarith) hsq.le
    have h2 : Real.sqrt V * (u - (j : ℝ) * h) ≤ Real.sqrt V * h :=
      mul_le_mul_of_nonneg_left (by linarith) hsq.le
    have h3 := (abs_le.mp hgrid_lo).1
    have h4 := (abs_le.mp hmod_lo).2
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Single-reaction Strong Approximation Theorem**:
for any horizon `M > 0`, tolerance `η > 0`, and volume sequence `V n → ∞`,
`P(∃ u ∈ [0, M], η < |(Y_{V n}(V n * u) - V n * u) / √(V n) - W(u)|) → 0`. -/
theorem coupledPoisson_strong_approx_tendsto_zero {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    {V : ℕ → ℝ} (hV : Tendsto V atTop atTop) :
    Tendsto (fun n : ℕ => coupledSingleMeasure
      {ω : CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
        η < |(coupledPoisson (V n) (blockWidth (V n) M) ω (V n * u) - V n * u) /
          Real.sqrt (V n) - coupledBM u.toNNReal ω|})
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  -- Split the probability budget into `ε / 2` (grid maximal inequality) + `ε / 2` (Brownian modulus).
  have hε2_pos : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  -- Pick `ε_q > 0` so that `M * ε_q / (η / 3)^2 ≤ (ε / 2).toReal` (or bounded by `ε / 2`).
  -- Better: choose real `δ_prob > 0` with `ENNReal.ofReal δ_prob ≤ ε / 2`.
  have hex_real : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ ε / 2 := by
    by_cases htop : ε / 2 = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨(ε / 2).toReal, ENNReal.toReal_pos hε2_pos.ne' htop,
        (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨c_prob, hc_prob_pos, hc_prob_le⟩ := hex_real
  set ε_q : ℝ := c_prob * (η / 3) ^ 2 / M
  have hεq_pos : 0 < ε_q := by positivity
  obtain ⟨Λ₀, hΛ₀_pos, hΛ₀⟩ := eventually_lintegral_sq_poissonStdQuantile_sub_le hεq_pos
  -- Pick integer `m_bm` so Brownian modulus probability at scale `1 / (m_bm + 1)` is `≤ ε / 2`.
  obtain ⟨m_bm, hm_bm⟩ := (ENNReal.tendsto_atTop_zero.mp
    (canonicalBM_modulus_tendsto_zero hM.le (show 0 < η / 3 by linarith))) (ε / 2) hε2_pos
  have hmod_le : wienerPreMeasure (bmModulusEvent M (1 / ((m_bm : ℝ) + 1)) (η / 3)) ≤ ε / 2 :=
    hm_bm m_bm le_rfl
  -- Eventually: `V n > 0`, `V n * h n ≥ Λ₀`, `√(V n) * h n ≤ η / 3`, and `h n ≤ 1 / (m_bm + 1)`.
  have hev1 : ∀ᶠ n in atTop, 0 < V n := hV.eventually (eventually_gt_atTop 0)
  have hev2 : ∀ᶠ n in atTop, Λ₀ ≤ V n * blockWidth (V n) M :=
    (tendsto_mul_blockWidth_atTop hM hV).eventually (eventually_ge_atTop Λ₀)
  have hev3 : ∀ᶠ n in atTop, Real.sqrt (V n) * blockWidth (V n) M ≤ η / 3 :=
    (tendsto_sqrt_mul_blockWidth_zero hM hV).eventually (ge_mem_nhds (by linarith))
  have hev4 : ∀ᶠ n in atTop, blockWidth (V n) M ≤ 1 / ((m_bm : ℝ) + 1) := by
    have hbw_zero : Tendsto (fun n => blockWidth (V n) M) atTop (𝓝 0) := by
      have h1 := tendsto_sqrt_mul_blockWidth_zero hM hV
      refine squeeze_zero' (Eventually.of_forall fun n => (blockWidth_pos hM _).le) ?_ h1
      filter_upwards [hV.eventually (eventually_ge_atTop 1)] with n hn
      have hsq : 1 ≤ Real.sqrt (V n) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      nlinarith [blockWidth_pos hM (V n)]
    exact hbw_zero.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and hev4)))
  refine ⟨N₀, fun n hn => ?_⟩
  rcases hN₀ n hn with ⟨hVn_pos, hlam_ge, hmesh_le, hbw_le⟩
  set K : ℕ := blockCountK (V n)
  have hK_pos : 0 < K := blockCountK_pos (V n)
  set h : ℝ := blockWidth (V n) M
  have hh_pos : 0 < h := blockWidth_pos hM (V n)
  set lam : ℝ≥0 := (V n * h).toNNReal
  have hlam_eq : (lam : ℝ) = V n * h := Real.coe_toNNReal _ (mul_pos hVn_pos hh_pos).le
  have hlam_pos : 0 < lam := by exact_mod_cast (hlam_eq ▸ mul_pos hVn_pos hh_pos)
  -- Define the `K` independent zero-mean `L²` increment errors `ξ j` on `wienerPreMeasure`.
  let ξ : Fin K → (ℝ≥0 → ℝ) → ℝ := fun j w =>
    Real.sqrt h * (poissonStdQuantile lam (blockStdNormal h j.1 w) - blockStdNormal h j.1 w)
  have hξ_meas : ∀ j : Fin K, Measurable (ξ j) := fun j =>
    measurable_const.mul
      (((measurable_poissonStdQuantile lam).comp (measurable_blockStdNormal h j.1)).sub
        (measurable_blockStdNormal h j.1))
  have hξ_ind : iIndepFun ξ wienerPreMeasure :=
    (iIndepFun_blockStdNormal hh_pos K).comp
      (fun _ x => Real.sqrt h * (poissonStdQuantile lam x - x))
      (fun _ => measurable_const.mul ((measurable_poissonStdQuantile lam).sub measurable_id))
  -- Second moment of each `ξ j` is `h * E[(poissonStdQuantile lam Z - Z)²] ≤ h * ε_q`.
  have hq_sq_le : ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2)
      ∂(gaussianReal 0 1) ≤ ENNReal.ofReal ε_q := hΛ₀ lam (hlam_eq ▸ hlam_ge)
  have hξ_sq_lintegral : ∀ j : Fin K,
      ∫⁻ w, ENNReal.ofReal ((ξ j w) ^ 2) ∂wienerPreMeasure ≤ ENNReal.ofReal (h * ε_q) := by
    intro j
    have hlawZ := hasLaw_blockStdNormal hh_pos j.1
    have hrew : ∀ w, ENNReal.ofReal ((ξ j w) ^ 2) =
        (fun x : ℝ => ENNReal.ofReal h * ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2))
          (blockStdNormal h j.1 w) := by
      intro w
      dsimp only [ξ]
      rw [mul_pow, Real.sq_sqrt hh_pos.le, ENNReal.ofReal_mul hh_pos.le]
    simp_rw [hrew]
    have hmsq : Measurable (fun x : ℝ => ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2)) :=
      (((measurable_poissonStdQuantile lam).sub measurable_id).pow_const 2).ennreal_ofReal
    rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal h *
        ENNReal.ofReal ((poissonStdQuantile lam x - x) ^ 2))
      (measurable_const.mul hmsq).aemeasurable hlawZ.aemeasurable, hlawZ.map_eq,
      lintegral_const_mul (ENNReal.ofReal h) hmsq, ENNReal.ofReal_mul hh_pos.le]
    exact mul_le_mul_right hq_sq_le (ENNReal.ofReal h)
  have hξ_mem2 : ∀ j : Fin K, MemLp (ξ j) 2 wienerPreMeasure := by
    intro j
    rw [memLp_two_iff_integrable_sq (hξ_meas j).aestronglyMeasurable]
    refine ⟨((hξ_meas j).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg (ξ j w))]
    exact lt_of_le_of_lt (hξ_sq_lintegral j) ENNReal.ofReal_lt_top
  have hξ_mean : ∀ j : Fin K, ∫ w, ξ j w ∂wienerPreMeasure = 0 := by
    intro j
    have hlawZ := hasLaw_blockStdNormal hh_pos j.1
    have hlawN := hasLaw_blockCount (V := V n) hh_pos j.1
    have hZ_int : Integrable (blockStdNormal h j.1) wienerPreMeasure := by
      have : MemLp (blockStdNormal h j.1) 2 wienerPreMeasure := by
        rw [memLp_two_iff_integrable_sq (measurable_blockStdNormal h j.1).aestronglyMeasurable]
        refine ⟨((measurable_blockStdNormal h j.1).pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg _)]
        have hmap : ∫⁻ w, ENNReal.ofReal ((blockStdNormal h j.1 w) ^ 2) ∂wienerPreMeasure =
            ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) := by
          rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
            ((measurable_id.pow_const 2).ennreal_ofReal).aemeasurable
            hlawZ.aemeasurable, hlawZ.map_eq]
        rw [hmap, lintegral_sq_id_stdGaussian]
        exact ENNReal.one_lt_top
      exact this.integrable one_le_two
    have hQ_int : Integrable (fun w => poissonStdQuantile lam (blockStdNormal h j.1 w)) wienerPreMeasure := by
      have hqm : Measurable (fun w => poissonStdQuantile lam (blockStdNormal h j.1 w)) :=
        (measurable_poissonStdQuantile lam).comp (measurable_blockStdNormal h j.1)
      have : MemLp (fun w => poissonStdQuantile lam (blockStdNormal h j.1 w)) 2 wienerPreMeasure := by
        rw [memLp_two_iff_integrable_sq hqm.aestronglyMeasurable]
        refine ⟨(hqm.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg _)]
        have hmap : ∫⁻ w, ENNReal.ofReal ((poissonStdQuantile lam (blockStdNormal h j.1 w)) ^ 2) ∂wienerPreMeasure =
            ∫⁻ x : ℝ, ENNReal.ofReal ((poissonStdQuantile lam x) ^ 2) ∂(gaussianReal 0 1) := by
          rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal ((poissonStdQuantile lam x) ^ 2))
            (((measurable_poissonStdQuantile lam).pow_const 2).ennreal_ofReal).aemeasurable
            hlawZ.aemeasurable, hlawZ.map_eq]
        rw [hmap, lintegral_sq_poissonStdQuantile hlam_pos]
        exact ENNReal.one_lt_top
      exact this.integrable one_le_two
    have hZ_mean : ∫ w, blockStdNormal h j.1 w ∂wienerPreMeasure = 0 := by
      rw [hlawZ.integral_eq, integral_id_gaussianReal]
    have hQ_mean : ∫ w, poissonStdQuantile lam (blockStdNormal h j.1 w) ∂wienerPreMeasure = 0 := by
      have hmap_int : ∫ w, poissonStdQuantile lam (blockStdNormal h j.1 w) ∂wienerPreMeasure =
          ∫ m : ℕ, ((m : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ) ∂(poissonMeasure lam) := by
        rw [← hlawN.map_eq, integral_map hlawN.aemeasurable measurable_from_top.aestronglyMeasurable]
        rfl
      rw [hmap_int]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
      have hpo_mean : ∫ m : ℕ, ((m : ℝ) - (lam : ℝ)) ∂(poissonMeasure lam) = 0 := by
        have hint_cast : Integrable (fun m : ℕ => (m : ℝ)) (poissonMeasure lam) := by
          rw [integrable_poissonMeasure_iff]
          have hhs : HasSum (fun m : ℕ => (m : ℝ) * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ m / (m.factorial : ℝ))) (lam : ℝ) := by
            have h1 := hasSum_one_poissonMeasure lam
            have hshift : HasSum (fun m : ℕ => (lam : ℝ) * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ m / (m.factorial : ℝ))) (lam : ℝ) := by
              simpa using h1.mul_left (lam : ℝ)
            rw [← hasSum_nat_add_iff' 1]
            simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
            refine hshift.congr_fun fun m => ?_
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
          exact (hhs.summable.congr fun m => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m), mul_comm])
        rw [integral_sub hint_cast (integrable_const _), integral_const, probReal_univ,
          one_smul, integral_poissonMeasure]
        have hhs : HasSum (fun m : ℕ => (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ m / (m.factorial : ℝ)) • (m : ℝ)) (lam : ℝ) := by
          have h1 := hasSum_one_poissonMeasure lam
          have hshift : HasSum (fun m : ℕ => (lam : ℝ) * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ m / (m.factorial : ℝ))) (lam : ℝ) := by
            simpa using h1.mul_left (lam : ℝ)
          rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, Nat.cast_zero, smul_zero, sub_zero]
          refine hshift.congr_fun fun m => ?_
          rw [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hhs.tsum_eq, sub_self]
      rw [hpo_mean, zero_mul]
    dsimp only [ξ]
    rw [integral_const_mul, integral_sub hQ_int hZ_int, hQ_mean, hZ_mean, sub_self, mul_zero]
  have hξ_sq_int : ∀ j : Fin K, ∫ w, (ξ j w) ^ 2 ∂wienerPreMeasure ≤ h * ε_q := by
    intro j
    have h1 := hξ_sq_lintegral j
    rw [← ofReal_integral_eq_lintegral_ofReal (hξ_mem2 j).integrable_sq
      (ae_of_all _ fun w => sq_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh_pos.le hεq_pos.le)).mp h1
  -- Apply Kolmogorov's maximal inequality to `ξ`.
  have hkol := kolmogorov_maximal_inequality hξ_ind hξ_meas hξ_mem2 hξ_mean (show 0 < η / 3 by linarith)
  have hkol_le : wienerPreMeasure {w | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|} ≤ ε / 2 := by
    have hsum_le : (∑ j : Fin K, ∫ w, (ξ j w) ^ 2 ∂wienerPreMeasure) / (η / 3) ^ 2 ≤ c_prob := by
      have hnum : ∑ j : Fin K, ∫ w, (ξ j w) ^ 2 ∂wienerPreMeasure ≤ M * ε_q := by
        calc ∑ j : Fin K, ∫ w, (ξ j w) ^ 2 ∂wienerPreMeasure
            ≤ ∑ _j : Fin K, (h * ε_q) := Finset.sum_le_sum fun j _ => hξ_sq_int j
          _ = (K : ℝ) * (h * ε_q) := by simp
          _ = M * ε_q := by
              have hKh : (K : ℝ) * h = M := mul_div_cancel₀ M (Nat.cast_pos.mpr hK_pos).ne'
              rw [← mul_assoc, hKh]
      calc (∑ j : Fin K, ∫ w, (ξ j w) ^ 2 ∂wienerPreMeasure) / (η / 3) ^ 2
          ≤ (M * ε_q) / (η / 3) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = c_prob := by
            dsimp only [ε_q]
            have hMne : M ≠ 0 := hM.ne'
            have hηne : (η / 3) ^ 2 ≠ 0 := by positivity
            field_simp
    exact hkol.trans ((ENNReal.ofReal_le_ofReal hsum_le).trans hc_prob_le)
  -- Identify `finPartialSum ξ k ω.1` with the grid error at `(k + 1) * h`.
  have hgrid_id : ∀ ω : CoupledSingleΩ, ∀ k : Fin K,
      (coupledPoisson (V n) h ω (V n * (((k.1 + 1 : ℕ) : ℝ) * h)) -
        V n * (((k.1 + 1 : ℕ) : ℝ) * h)) / Real.sqrt (V n) -
        coupledBM (((k.1 + 1 : ℕ) : ℝ) * h).toNNReal ω = finPartialSum ξ k ω.1 := by
    intro ω k
    have hnonneg : 0 ≤ V n * (((k.1 + 1 : ℕ) : ℝ) * h) := by positivity
    have hrew_arg : V n * (((k.1 + 1 : ℕ) : ℝ) * h) = ((k.1 + 1 : ℕ) : ℝ) * (V n * h) := by ring
    rw [coupledPoisson, ite_eq_left hnonneg, hrew_arg, coupledPoissonNat_grid hVn_pos hh_pos ω (k.1 + 1)]
    have hfilter : Finset.univ.filter (· ≤ k) = (Finset.range (k.1 + 1)).attach.image
        (fun i => ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) (Nat.succ_le_of_lt k.2)⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · intro hj
        exact ⟨⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum_fin : finPartialSum ξ k ω.1 = ∑ i ∈ Finset.range (k.1 + 1),
        Real.sqrt h * (poissonStdQuantile lam (blockStdNormal h i ω.1) - blockStdNormal h i ω.1) := by
      unfold finPartialSum
      refine Finset.sum_bij (fun j _ => j.1)
        (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2)))
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt k.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_fin]
    have htel : coupledBM (((k.1 + 1 : ℕ) : ℝ) * h).toNNReal ω =
        ∑ i ∈ Finset.range (k.1 + 1),
          (canonicalBM (((i + 1 : ℕ) : ℝ) * h).toNNReal ω.1 -
            canonicalBM ((i : ℝ) * h).toNNReal ω.1) := by
      have h0 : canonicalBM ((0 : ℕ) * h).toNNReal ω.1 = 0 := by
        simpa using canonicalBM_zero ω.1
      have hsum := Finset.sum_range_sub (fun i : ℕ => canonicalBM ((i : ℝ) * h).toNNReal ω.1) (k.1 + 1)
      rw [h0, sub_zero] at hsum
      exact hsum.symm
    rw [htel, Nat.cast_sum]
    have hsq_lam : Real.sqrt h / Real.sqrt (lam : ℝ) = 1 / Real.sqrt (V n) := by
      rw [hlam_eq, Real.sqrt_mul hVn_pos.le]
      have h1 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
      have h2 : Real.sqrt (V n) ≠ 0 := (Real.sqrt_pos.mpr hVn_pos).ne'
      field_simp
    have hterm_eq : ∀ i : ℕ,
        Real.sqrt h * (poissonStdQuantile lam (blockStdNormal h i ω.1) - blockStdNormal h i ω.1) =
          ((blockCount (V n) h i ω.1 : ℝ) - V n * h) / Real.sqrt (V n) -
            (canonicalBM (((i + 1 : ℕ) : ℝ) * h).toNNReal ω.1 -
              canonicalBM ((i : ℝ) * h).toNNReal ω.1) := by
      intro i
      dsimp only [poissonStdQuantile, blockCount]
      have hsqh_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
      have h1 : Real.sqrt h * (((poissonQuantile lam (stdNormalCDF (blockStdNormal h i ω.1)) : ℝ) -
            (lam : ℝ)) / Real.sqrt (lam : ℝ)) =
          ((poissonQuantile lam (stdNormalCDF (blockStdNormal h i ω.1)) : ℝ) - V n * h) /
            Real.sqrt (V n) := by
        rw [← mul_div_assoc, mul_div_right_comm, hsq_lam, hlam_eq]; ring
      have h2 : Real.sqrt h * (blockStdNormal h i ω.1) =
          canonicalBM (((i + 1 : ℕ) : ℝ) * h).toNNReal ω.1 -
            canonicalBM ((i : ℝ) * h).toNNReal ω.1 := by
        dsimp only [blockStdNormal]
        field_simp
      rw [mul_sub, h1, h2]
    simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Union bound via `deterministic_block_sandwich`.
  have hsub : {ω : CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
      η < |(coupledPoisson (V n) h ω (V n * u) - V n * u) / Real.sqrt (V n) -
        coupledBM u.toNNReal ω|} ⊆
      (Prod.fst ⁻¹' {w | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|}) ∪
      (Prod.fst ⁻¹' bmModulusEvent M (1 / ((m_bm : ℝ) + 1)) (η / 3)) := by
    intro ω ⟨u, hu, hgt⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred, not_or, not_exists, not_lt] at hnot
    rcases hnot with ⟨hgrid_ok, hmod_ok⟩
    have hgrid0 : |coupledPoisson (V n) h ω 0 / Real.sqrt (V n) - coupledBM (0 : ℝ).toNNReal ω| ≤ η / 3 := by
      have hy0 : coupledPoisson (V n) h ω 0 = 0 := by
        have := coupledPoissonNat_grid hVn_pos hh_pos ω 0
        simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty] at this
        simp [coupledPoisson, this]
      have hw0 : coupledBM (0 : ℝ).toNNReal ω = 0 := by simpa using coupledBM_zero ω
      rw [hy0, hw0, zero_div, sub_zero, abs_zero]
      linarith
    have hle := deterministic_block_sandwich (w := fun u : ℝ => coupledBM u.toNNReal ω)
      (coupledPoisson_mono hVn_pos hh_pos ω)
      hVn_pos hM hK_pos hmesh_le hgrid0
      (fun k => by
        change |(coupledPoisson (V n) h ω (V n * (((k.1 + 1 : ℕ) : ℝ) * h)) -
          V n * (((k.1 + 1 : ℕ) : ℝ) * h)) / Real.sqrt (V n) -
          coupledBM (((k.1 + 1 : ℕ) : ℝ) * h).toNNReal ω| ≤ η / 3
        rw [hgrid_id ω k]; exact hgrid_ok k)
      (fun s hs t ht hst => by
        by_contra hbad
        push Not at hbad
        exact hmod_ok ⟨s, hs, t, ht, hst.trans hbw_le, hbad⟩)
      u hu
    linarith
  have hmp : MeasurePreserving (Prod.fst : CoupledSingleΩ → (ℝ≥0 → ℝ))
      coupledSingleMeasure wienerPreMeasure := measurePreserving_coupledFst
  have hm_grid : MeasurableSet {w : ℝ≥0 → ℝ | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|} := by
    have : {w : ℝ≥0 → ℝ | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|} =
        ⋃ k : Fin K, {w | η / 3 < |finPartialSum ξ k w|} := by ext w; simp
    rw [this]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => hξ_meas j))
  calc coupledSingleMeasure {ω : CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
          η < |(coupledPoisson (V n) h ω (V n * u) - V n * u) / Real.sqrt (V n) -
            coupledBM u.toNNReal ω|}
      ≤ coupledSingleMeasure
          ((Prod.fst ⁻¹' {w | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|}) ∪
           (Prod.fst ⁻¹' bmModulusEvent M (1 / ((m_bm : ℝ) + 1)) (η / 3))) :=
        measure_mono hsub
    _ ≤ coupledSingleMeasure (Prod.fst ⁻¹' {w | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|}) +
        coupledSingleMeasure (Prod.fst ⁻¹' bmModulusEvent M (1 / ((m_bm : ℝ) + 1)) (η / 3)) :=
        measure_union_le _ _
    _ = wienerPreMeasure {w | ∃ k : Fin K, η / 3 < |finPartialSum ξ k w|} +
        wienerPreMeasure (bmModulusEvent M (1 / ((m_bm : ℝ) + 1)) (η / 3)) := by
        rw [hmp.measure_preimage hm_grid.nullMeasurableSet,
          hmp.measure_preimage (measurableSet_bmModulusEvent hM.le (by positivity)).nullMeasurableSet]
    _ ≤ ε / 2 + ε / 2 := add_le_add hkol_le hmod_le
    _ = ε := ENNReal.add_halves ε

/-! ## 4. Independent multi-reaction coupled Poisson–Brownian family -/

/-- Canonical product probability space carrying `|R|` independent coupled Poisson–Brownian pairs. -/
noncomputable def coupledMultiMeasure (R : Type*) [Fintype R] : Measure (R → CoupledSingleΩ) :=
  Measure.pi (fun _ : R => coupledSingleMeasure)

instance isProbabilityMeasure_coupledMultiMeasure (R : Type*) [Fintype R] :
    IsProbabilityMeasure (coupledMultiMeasure R) := by
  unfold coupledMultiMeasure
  infer_instance

/-- The `r`-th coordinate Brownian motion on `R → CoupledSingleΩ`. -/
noncomputable def coupledMultiBM {R : Type*} (r : R) (t : ℝ≥0) (ω : R → CoupledSingleΩ) : ℝ :=
  coupledBM t (ω r)

/-- The `r`-th coordinate coupled Poisson clock on `R → CoupledSingleΩ`. -/
noncomputable def coupledMultiPoisson {R : Type*} (V h : ℝ) (r : R) (ω : R → CoupledSingleΩ) (s : ℝ) : ℝ :=
  coupledPoisson V h (ω r) s

theorem coupledMultiBM_continuous {R : Type*} (r : R) (ω : R → CoupledSingleΩ) :
    Continuous (fun t : ℝ≥0 => coupledMultiBM r t ω) :=
  coupledBM_continuous (ω r)

theorem coupledMultiBM_zero {R : Type*} (r : R) (ω : R → CoupledSingleΩ) :
    coupledMultiBM r 0 ω = 0 :=
  coupledBM_zero (ω r)

theorem isBrownianReal_coupledMultiBM {R : Type*} [Fintype R] (r : R) :
    IsBrownianReal (coupledMultiBM r) (coupledMultiMeasure R) := by
  have hmp : MeasurePreserving (fun ω : R → CoupledSingleΩ => ω r)
      (coupledMultiMeasure R) coupledSingleMeasure :=
    measurePreserving_eval (fun _ : R => coupledSingleMeasure) r
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ (coupledMultiBM_continuous r)⟩
  exact (isBrownianReal_coupledBM.hasLaw I).comp hmp.hasLaw

theorem iIndepFun_coupledMultiBM (R : Type*) [Fintype R] :
    iIndepFun (fun (r : R) (ω : R → CoupledSingleΩ) => fun (t : ℝ≥0) => coupledMultiBM r t ω)
      (coupledMultiMeasure R) := by
  have hmeas : ∀ r : R, Measurable (fun ω₀ : CoupledSingleΩ => fun t : ℝ≥0 => coupledBM t ω₀) :=
    fun _ => Measurable.of_eval (fun t => measurable_coupledBM t)
  exact iIndepFun_pi (μ := fun _ : R => coupledSingleMeasure)
    (X := fun (_ : R) (ω₀ : CoupledSingleΩ) => fun t : ℝ≥0 => coupledBM t ω₀)
    (fun r => (hmeas r).aemeasurable)

/-- Each coordinate coupled Poisson clock `r : R` is a genuine `UnitRateClock` under
`coupledMultiMeasure R`. -/
noncomputable def coupledMultiUnitRateClock {R : Type*} [Fintype R] {V h : ℝ}
    (hV : 0 < V) (hh : 0 < h) (r : R) : UnitRateClock (coupledMultiMeasure R) where
  count := coupledMultiPoisson V h r
  mono ω := coupledPoisson_mono hV hh (ω r)
  measurable s := (measurable_coupledPoisson V h s).comp (measurable_pi_apply r)
  secondMoment_le s hs := by
    have hmp : MeasurePreserving (fun ω : R → CoupledSingleΩ => ω r)
        (coupledMultiMeasure R) coupledSingleMeasure :=
      measurePreserving_eval (fun _ : R => coupledSingleMeasure) r
    have hrew : ∀ ω : R → CoupledSingleΩ,
        ENNReal.ofReal ((coupledMultiPoisson V h r ω s - s) ^ 2) =
          (fun ω₀ : CoupledSingleΩ => ENNReal.ofReal ((coupledPoisson V h ω₀ s - s) ^ 2)) (ω r) :=
      fun _ => rfl
    simp_rw [hrew]
    rw [← lintegral_map'
      (f := fun ω₀ : CoupledSingleΩ => ENNReal.ofReal ((coupledPoisson V h ω₀ s - s) ^ 2))
      ((((measurable_coupledPoisson V h s).sub measurable_const).pow_const 2).ennreal_ofReal).aemeasurable
      hmp.measurable.aemeasurable, hmp.map_eq]
    exact (coupledUnitRateClock hV hh).secondMoment_le s hs

/-- **Multi-reaction strong approximation**: for every reaction `r : R`, horizon `M > 0`,
and tolerance `η > 0`, the uniform coupled error on `[0, M]` converges to `0` in probability. -/
theorem coupledMultiPoisson_strong_approx_tendsto_zero {R : Type*} [Fintype R]
    {M η : ℝ} (hM : 0 < M) (hη : 0 < η) {V : ℕ → ℝ} (hV : Tendsto V atTop atTop) (r : R) :
    Tendsto (fun n : ℕ => coupledMultiMeasure R
      {ω : R → CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
        η < |(coupledMultiPoisson (V n) (blockWidth (V n) M) r ω (V n * u) - V n * u) /
          Real.sqrt (V n) - coupledMultiBM r u.toNNReal ω|})
      atTop (𝓝 0) := by
  have hmp : MeasurePreserving (fun ω : R → CoupledSingleΩ => ω r)
      (coupledMultiMeasure R) coupledSingleMeasure :=
    measurePreserving_eval (fun _ : R => coupledSingleMeasure) r
  have hle : ∀ n : ℕ,
      coupledMultiMeasure R
        {ω : R → CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
          η < |(coupledMultiPoisson (V n) (blockWidth (V n) M) r ω (V n * u) - V n * u) /
            Real.sqrt (V n) - coupledMultiBM r u.toNNReal ω|} ≤
      coupledSingleMeasure
        {ω₀ : CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
          η < |(coupledPoisson (V n) (blockWidth (V n) M) ω₀ (V n * u) - V n * u) /
            Real.sqrt (V n) - coupledBM u.toNNReal ω₀|} := by
    intro n
    have hpre : {ω : R → CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
          η < |(coupledMultiPoisson (V n) (blockWidth (V n) M) r ω (V n * u) - V n * u) /
            Real.sqrt (V n) - coupledMultiBM r u.toNNReal ω|} =
        (fun ω : R → CoupledSingleΩ => ω r) ⁻¹'
          {ω₀ : CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) M,
            η < |(coupledPoisson (V n) (blockWidth (V n) M) ω₀ (V n * u) - V n * u) /
              Real.sqrt (V n) - coupledBM u.toNNReal ω₀|} := rfl
    rw [hpre, ← hmp.map_eq]
    exact Measure.le_map_apply hmp.measurable.aemeasurable _
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp
    (coupledPoisson_strong_approx_tendsto_zero hM hη hV)) ε hε
  exact ⟨N₀, fun n hn => (hle n).trans (hN₀ n hn)⟩

end Stochastic
end CRNT
