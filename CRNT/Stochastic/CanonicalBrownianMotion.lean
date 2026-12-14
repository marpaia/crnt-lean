import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Basic

/-!
# Canonical Continuous Brownian Motion via Kolmogorov Extension & Kolmogorov–Chentsov

This module constructs a genuine continuous standard Brownian motion (`IsBrownianReal`) and
finite families of independent continuous standard Brownian motions on canonical probability
spaces, with no axioms and no `sorry`:

1. `wienerPreMeasure`: Kolmogorov projective limit of `BrownianReal.projectiveFamily` on
   `ℝ≥0 → ℝ`, proved to be a probability measure carrying a pre-Brownian process
   `isPreBrownianReal_eval`.
2. `gaussianReal_fourthMoment_le` & `isKolmogorovProcess_preBrownian`: fourth-moment
   increment bound `∫⁻ ω, edist (ω s) (ω t) ^ 4 ≤ M₄ * edist s t ^ 2`, establishing
   `IsKolmogorovProcess` with exponents `(4, 2)`.
3. **Kolmogorov–Chentsov dyadic chaining & Borel–Cantelli**: explicit continuous modification
   `canonicalBM : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ` with `canonicalBM 0 ω = 0` and
   `Continuous (canonicalBM · ω)` for every `ω`, satisfying `isBrownianReal_canonicalBM`.
4. **Uniform modulus of continuity & supremum tails**: `canonicalBM_modulus_tendsto_zero` and
   `canonicalBM_sup_tail_tendsto_zero`, giving quantitative tightness of continuous Brownian
   sample paths on every compact interval `[0, M]`.
5. **Independent multi-reaction Brownian family**: `multiWienerMeasure R` (`Measure.pi`) carrying
   `|R|` independent continuous standard Brownian motions `multiBM r` (`isBrownianReal_multiBM`,
   `iIndepFun_multiBM`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Stochastic

/-! ## 1. Canonical pre-Brownian measure via Kolmogorov extension -/

/-- The canonical pre-Brownian probability measure on `ℝ≥0 → ℝ` obtained from Mathlib's
Kolmogorov extension theorem applied to `BrownianReal.projectiveFamily`. -/
noncomputable def wienerPreMeasure : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance isProbabilityMeasure_wienerPreMeasure : IsProbabilityMeasure wienerPreMeasure := by
  unfold wienerPreMeasure
  infer_instance

/-- The coordinate evaluation process `(t, ω) ↦ ω t` under `wienerPreMeasure` is a genuine
pre-Brownian motion (`IsPreBrownianReal`). -/
theorem isPreBrownianReal_eval :
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) wienerPreMeasure where
  hasLaw I := by
    refine ⟨I.measurable_restrict.aemeasurable, ?_⟩
    exact isProjectiveLimit_projectiveLimit
      BrownianReal.isProjectiveMeasureFamily_projectiveFamily I

/-! ## 2. Fourth-moment Kolmogorov condition `(p = 4, q = 2)` -/

/-- The finite fourth moment constant `∫⁻ z, (‖z‖ₑ)^4 ∂N(0,1)` of a standard Gaussian. -/
noncomputable def stdGaussianFourthMomentENN : ℝ≥0∞ :=
  ∫⁻ z : ℝ, (‖z‖ₑ) ^ (4 : ℕ) ∂(gaussianReal 0 1)

theorem stdGaussianFourthMomentENN_lt_top : stdGaussianFourthMomentENN < ⊤ := by
  have hmem : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (gaussianReal 0 1) :=
    memLp_id_gaussianReal 4
  have hint : Integrable (fun z : ℝ => ‖z‖ ^ (4 : ℕ)) (gaussianReal 0 1) :=
    hmem.integrable_norm_pow (by norm_num)
  have hfin : ∫⁻ z : ℝ, ‖‖z‖ ^ (4 : ℕ)‖ₑ ∂(gaussianReal 0 1) < ⊤ := hint.2
  have heq : stdGaussianFourthMomentENN = ∫⁻ z : ℝ, ‖‖z‖ ^ (4 : ℕ)‖ₑ ∂(gaussianReal 0 1) := by
    unfold stdGaussianFourthMomentENN
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg z) 4), ENNReal.ofReal_pow (norm_nonneg z),
      Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rwa [heq]

/-- Nonnegative real constant `M₄` for the Brownian fourth-moment Kolmogorov condition. -/
noncomputable def brownianFourthMomentConst : ℝ≥0 :=
  stdGaussianFourthMomentENN.toNNReal

theorem coe_brownianFourthMomentConst :
    (brownianFourthMomentConst : ℝ≥0∞) = stdGaussianFourthMomentENN :=
  ENNReal.coe_toNNReal stdGaussianFourthMomentENN_lt_top.ne

/-- Exact scaling of the centered Gaussian fourth moment:
`∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 v = M₄ * v ^ 2`. -/
theorem lintegral_enorm_pow_four_gaussianReal (v : ℝ≥0) :
    ∫⁻ x : ℝ, (‖x‖ₑ) ^ (4 : ℕ) ∂(gaussianReal 0 v) =
      (brownianFourthMomentConst : ℝ≥0∞) * (v : ℝ≥0∞) ^ (2 : ℕ) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · have hscale : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt v * z) := by
      rw [gaussianReal_map_const_mul (Real.sqrt v)]
      congr 1
      · simp
      · ext
        simp
    rw [hscale, lintegral_map (by fun_prop) (by fun_prop)]
    have hpull : ∀ z : ℝ, (‖Real.sqrt v * z‖ₑ) ^ (4 : ℕ) =
        ((v : ℝ≥0∞) ^ (2 : ℕ)) * (‖z‖ₑ) ^ (4 : ℕ) := by
      intro z
      rw [eNorm_mul, mul_pow]
      congr 1
      have hsq : ‖Real.sqrt (v : ℝ)‖ₑ ^ 2 = (v : ℝ≥0∞) := by
        rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (NNReal.coe_nonneg v), ENNReal.ofReal_coe_nnreal]
      calc ‖Real.sqrt (v : ℝ)‖ₑ ^ 4
          = (‖Real.sqrt (v : ℝ)‖ₑ ^ 2) ^ 2 := by ring
        _ = (v : ℝ≥0∞) ^ 2 := by rw [hsq]
    simp_rw [hpull]
    rw [lintegral_const_mul _ (by fun_prop), coe_brownianFourthMomentConst,
      stdGaussianFourthMomentENN, mul_comm]

/-- The canonical pre-Brownian process satisfies `IsKolmogorovProcess` with `p = 4`, `q = 2`. -/
theorem isKolmogorovProcess_preBrownian :
    IsKolmogorovProcess (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t)
      wienerPreMeasure 4 2 brownianFourthMomentConst := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun s => measurable_pi_apply s) (fun s t => ?_) (by norm_num) (by norm_num)
  have hlaw : HasLaw (fun ω : ℝ≥0 → ℝ => ω s - ω t)
      (gaussianReal 0 (nndist s.1 t.1)) wienerPreMeasure :=
    isPreBrownianReal_eval.hasLaw_sub s t
  have hEq : ∫⁻ ω, edist (ω s) (ω t) ^ (4 : ℝ) ∂wienerPreMeasure =
      ∫⁻ x : ℝ, (‖x‖ₑ) ^ (4 : ℕ) ∂(gaussianReal 0 (nndist s.1 t.1)) := by
    have h1 : ∫⁻ ω, edist (ω s) (ω t) ^ (4 : ℝ) ∂wienerPreMeasure =
        ∫⁻ ω, (fun x : ℝ => (‖x‖ₑ) ^ (4 : ℕ)) ((fun ω : ℝ≥0 → ℝ => ω s - ω t) ω)
          ∂wienerPreMeasure := by
      refine lintegral_congr fun ω => ?_
      simp [eDist_eq_eNorm_sub]
    rw [h1, ← lintegral_map' (f := fun x : ℝ => (‖x‖ₑ) ^ (4 : ℕ)) (by fun_prop) hlaw.aemeasurable,
      hlaw.map_eq]
  rw [hEq, lintegral_enorm_pow_four_gaussianReal]
  have hed : edist s t = (nndist s.1 t.1 : ℝ≥0∞) := by
    rw [edist_nndist]; rfl
  rw [hed, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-! ## 3. Dyadic chaining & Kolmogorov–Chentsov continuous modification -/

/-- Dyadic rational `k / 2^m` as a nonnegative real. -/
noncomputable def dyadicNNReal (m k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity⟩

@[simp] theorem coe_dyadicNNReal (m k : ℕ) :
    ((dyadicNNReal m k : ℝ≥0) : ℝ) = (k : ℝ) / (2 : ℝ) ^ m := rfl

theorem dyadicNNReal_zero (m : ℕ) : dyadicNNReal m 0 = 0 := by
  ext
  change ((0 : ℕ) : ℝ) / (2 : ℝ) ^ m = 0
  simp

theorem dyadicNNReal_succ_mul_two (m k : ℕ) :
    dyadicNNReal (m + 1) (2 * k) = dyadicNNReal m k := by
  ext
  simp only [coe_dyadicNNReal, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

theorem dyadicNNReal_add_mul_pow (m d k : ℕ) :
    dyadicNNReal (m + d) (k * 2 ^ d) = dyadicNNReal m k := by
  ext
  simp only [coe_dyadicNNReal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have h1 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

theorem nndist_dyadicNNReal_succ (m k : ℕ) :
    nndist (dyadicNNReal m (k + 1)) (dyadicNNReal m k) =
      ⟨1 / (2 : ℝ) ^ m, by positivity⟩ := by
  ext
  rw [coe_nndist, NNReal.dist_eq]
  have hsub : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by
    push_cast; ring
  simp only [coe_dyadicNNReal, hsub, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m)]
  rfl

/-- Geometric-sum bound `∑_{i < d} (7/8)^(m + 1 + i) ≤ 8 * (7/8)^m`. -/
theorem sum_seven_eighths_le (m d : ℕ) :
    ∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ (m + 1 + i) ≤ 8 * ((7 : ℝ) / 8) ^ m := by
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((7 : ℝ) / 8) ^ i ≤ 8 := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, ((7 : ℝ) / 8) ^ i =
        (1 - ((7 : ℝ) / 8) ^ n) / (1 - (7 : ℝ) / 8) := by
      have := geom_sum_eq (show ((7 : ℝ) / 8) ≠ 1 by norm_num) n
      linarith [show (((7 : ℝ) / 8) ^ n - 1) / ((7 : ℝ) / 8 - 1) =
        (1 - ((7 : ℝ) / 8) ^ n) / (1 - (7 : ℝ) / 8) by ring]
    rw [h1, show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num]
    have hnn : (0 : ℝ) ≤ ((7 : ℝ) / 8) ^ n := by positivity
    linarith
  calc ∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ (m + 1 + i)
      = ((7 : ℝ) / 8) ^ (m + 1) * ∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
    _ ≤ ((7 : ℝ) / 8) ^ (m + 1) * 8 :=
        mul_le_mul_of_nonneg_left (hgeom d) (by positivity)
    _ ≤ ((7 : ℝ) / 8) ^ m * 8 := by
        have hle : ((7 : ℝ) / 8) ^ (m + 1) ≤ ((7 : ℝ) / 8) ^ m := by
          rw [pow_succ]
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num) m]
        linarith
    _ = 8 * ((7 : ℝ) / 8) ^ m := by ring

/-- **Deterministic dyadic chaining lemma**: if consecutive dyadic increments at all levels
`l ≥ m` up to `J` satisfy `|f(dyadic l (k+1)) - f(dyadic l k)| ≤ (7/8)^l`, then every dyadic
point inside `[dyadic m k, dyadic m (k+1))` lies within `8 * (7/8)^m` of `f(dyadic m k)`. -/
theorem dyadic_chaining_step {f : ℝ≥0 → ℝ} {J m : ℕ}
    (hstep : ∀ l ≥ m, ∀ k < J * 2 ^ l,
      |f (dyadicNNReal l (k + 1)) - f (dyadicNNReal l k)| ≤ ((7 : ℝ) / 8) ^ l) :
    ∀ d : ℕ, ∀ k r : ℕ, r < 2 ^ d → k * 2 ^ d + r < J * 2 ^ (m + d) →
      |f (dyadicNNReal (m + d) (k * 2 ^ d + r)) - f (dyadicNNReal m k)| ≤
        ∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ (m + 1 + i) := by
  intro d
  induction d with
  | zero =>
    intro k r hr _
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr
    subst hr0
    simp [dyadicNNReal]
  | succ d ih =>
    intro k r hr hlt
    set q : ℕ := r / 2 with hqdef
    set b : ℕ := r % 2 with hbdef
    have hrb : 2 * q + b = r := Nat.div_add_mod r 2
    have hq_lt : q < 2 ^ d := by
      have : 2 * q ≤ r := by omega
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hq_bound : k * 2 ^ d + q < J * 2 ^ (m + d) := by
      have h1 : 2 * (k * 2 ^ d + q) = k * 2 ^ (d + 1) + 2 * q := by ring
      have h2 : J * 2 ^ (m + (d + 1)) = 2 * (J * 2 ^ (m + d)) := by
        rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ]; ring
      omega
    have hmid_eq : dyadicNNReal (m + (d + 1)) (k * 2 ^ (d + 1) + 2 * q) =
        dyadicNNReal (m + d) (k * 2 ^ d + q) := by
      have hrew : k * 2 ^ (d + 1) + 2 * q = 2 * (k * 2 ^ d + q) := by ring
      rw [hrew, show m + (d + 1) = (m + d) + 1 by omega]
      exact dyadicNNReal_succ_mul_two (m + d) (k * 2 ^ d + q)
    have htail : |f (dyadicNNReal (m + (d + 1)) (k * 2 ^ (d + 1) + r)) -
        f (dyadicNNReal (m + d) (k * 2 ^ d + q))| ≤ ((7 : ℝ) / 8) ^ (m + 1 + d) := by
      have hb_cases : b = 0 ∨ b = 1 := by omega
      rcases hb_cases with hb0 | hb1
      · have hr_eq : r = 2 * q := by omega
        rw [hr_eq, hmid_eq, sub_self, abs_zero]
        positivity
      · have hr_eq : r = 2 * q + 1 := by omega
        rw [hr_eq, ← add_assoc, ← hmid_eq]
        have hk_lt : k * 2 ^ (d + 1) + 2 * q < J * 2 ^ (m + (d + 1)) := by omega
        have hs := hstep (m + (d + 1)) (by omega) (k * 2 ^ (d + 1) + 2 * q) hk_lt
        rwa [show m + 1 + d = m + (d + 1) by omega]
    have hih := ih k q hq_lt hq_bound
    rw [Finset.sum_range_succ]
    calc |f (dyadicNNReal (m + (d + 1)) (k * 2 ^ (d + 1) + r)) - f (dyadicNNReal m k)|
        = |(f (dyadicNNReal (m + (d + 1)) (k * 2 ^ (d + 1) + r)) -
            f (dyadicNNReal (m + d) (k * 2 ^ d + q))) +
           (f (dyadicNNReal (m + d) (k * 2 ^ d + q)) - f (dyadicNNReal m k))| := by ring_nf
      _ ≤ |f (dyadicNNReal (m + (d + 1)) (k * 2 ^ (d + 1) + r)) -
            f (dyadicNNReal (m + d) (k * 2 ^ d + q))| +
          |f (dyadicNNReal (m + d) (k * 2 ^ d + q)) - f (dyadicNNReal m k)| :=
            abs_add_le _ _
      _ ≤ ((7 : ℝ) / 8) ^ (m + 1 + d) +
          ∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ (m + 1 + i) := add_le_add htail hih
      _ = (∑ i ∈ Finset.range d, ((7 : ℝ) / 8) ^ (m + 1 + i)) +
          ((7 : ℝ) / 8) ^ (m + 1 + d) := by ring

/-- Two dyadic points in `[0, J)` within distance `2^(-m)` differ in `f`-value by at most
`17 * (7/8)^m`. -/
theorem dyadic_chaining_pair {f : ℝ≥0 → ℝ} {J m : ℕ}
    (hstep : ∀ l ≥ m, ∀ k < J * 2 ^ l,
      |f (dyadicNNReal l (k + 1)) - f (dyadicNNReal l k)| ≤ ((7 : ℝ) / 8) ^ l)
    {n₁ n₂ k₁ k₂ : ℕ} (hn₁ : m ≤ n₁) (hn₂ : m ≤ n₂)
    (hk₁ : k₁ < J * 2 ^ n₁) (hk₂ : k₂ < J * 2 ^ n₂)
    (hdist : |(dyadicNNReal n₁ k₁ : ℝ) - (dyadicNNReal n₂ k₂ : ℝ)| < 1 / (2 : ℝ) ^ m) :
    |f (dyadicNNReal n₁ k₁) - f (dyadicNNReal n₂ k₂)| ≤ 17 * ((7 : ℝ) / 8) ^ m := by
  set d₁ : ℕ := n₁ - m with hd₁
  set d₂ : ℕ := n₂ - m with hd₂
  have hn₁_eq : m + d₁ = n₁ := by omega
  have hn₂_eq : m + d₂ = n₂ := by omega
  set q₁ : ℕ := k₁ / 2 ^ d₁
  set r₁ : ℕ := k₁ % 2 ^ d₁
  set q₂ : ℕ := k₂ / 2 ^ d₂
  set r₂ : ℕ := k₂ % 2 ^ d₂
  have hr₁_lt : r₁ < 2 ^ d₁ := Nat.mod_lt _ (by positivity)
  have hr₂_lt : r₂ < 2 ^ d₂ := Nat.mod_lt _ (by positivity)
  have hk₁_eq : q₁ * 2 ^ d₁ + r₁ = k₁ := by
    simpa [mul_comm] using Nat.div_add_mod k₁ (2 ^ d₁)
  have hk₂_eq : q₂ * 2 ^ d₂ + r₂ = k₂ := by
    simpa [mul_comm] using Nat.div_add_mod k₂ (2 ^ d₂)
  have h1 : |f (dyadicNNReal n₁ k₁) - f (dyadicNNReal m q₁)| ≤ 8 * ((7 : ℝ) / 8) ^ m := by
    have := dyadic_chaining_step hstep d₁ q₁ r₁ hr₁_lt (by rwa [hk₁_eq, hn₁_eq])
    rw [hk₁_eq, hn₁_eq] at this
    exact this.trans (sum_seven_eighths_le m d₁)
  have h2 : |f (dyadicNNReal n₂ k₂) - f (dyadicNNReal m q₂)| ≤ 8 * ((7 : ℝ) / 8) ^ m := by
    have := dyadic_chaining_step hstep d₂ q₂ r₂ hr₂_lt (by rwa [hk₂_eq, hn₂_eq])
    rw [hk₂_eq, hn₂_eq] at this
    exact this.trans (sum_seven_eighths_le m d₂)
  have hq₁_lt : q₁ < J * 2 ^ m := by
    have : q₁ * 2 ^ d₁ < J * 2 ^ m * 2 ^ d₁ := by
      have hpow : J * 2 ^ n₁ = J * 2 ^ m * 2 ^ d₁ := by rw [← hn₁_eq, pow_add]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hq₂_lt : q₂ < J * 2 ^ m := by
    have : q₂ * 2 ^ d₂ < J * 2 ^ m * 2 ^ d₂ := by
      have hpow : J * 2 ^ n₂ = J * 2 ^ m * 2 ^ d₂ := by rw [← hn₂_eq, pow_add]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hq₁_lo : (q₁ : ℝ) / (2 : ℝ) ^ m ≤ (dyadicNNReal n₁ k₁ : ℝ) := by
    simp only [coe_dyadicNNReal]
    rw [← hn₁_eq, pow_add, div_le_div_iff₀ hpos_m (by positivity)]
    have hcast : (q₁ : ℝ) * (2 : ℝ) ^ d₁ ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : q₁ * 2 ^ d₁ ≤ k₁)
    nlinarith
  have hq₁_hi : (dyadicNNReal n₁ k₁ : ℝ) < ((q₁ : ℝ) + 1) / (2 : ℝ) ^ m := by
    simp only [coe_dyadicNNReal]
    rw [← hn₁_eq, pow_add, div_lt_div_iff₀ (by positivity) hpos_m]
    have hcast : (k₁ : ℝ) < ((q₁ : ℝ) + 1) * (2 : ℝ) ^ d₁ := by
      have : k₁ < (q₁ + 1) * 2 ^ d₁ := by nlinarith
      exact_mod_cast this
    nlinarith
  have hq₂_lo : (q₂ : ℝ) / (2 : ℝ) ^ m ≤ (dyadicNNReal n₂ k₂ : ℝ) := by
    simp only [coe_dyadicNNReal]
    rw [← hn₂_eq, pow_add, div_le_div_iff₀ hpos_m (by positivity)]
    have hcast : (q₂ : ℝ) * (2 : ℝ) ^ d₂ ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : q₂ * 2 ^ d₂ ≤ k₂)
    nlinarith
  have hq₂_hi : (dyadicNNReal n₂ k₂ : ℝ) < ((q₂ : ℝ) + 1) / (2 : ℝ) ^ m := by
    simp only [coe_dyadicNNReal]
    rw [← hn₂_eq, pow_add, div_lt_div_iff₀ (by positivity) hpos_m]
    have hcast : (k₂ : ℝ) < ((q₂ : ℝ) + 1) * (2 : ℝ) ^ d₂ := by
      have : k₂ < (q₂ + 1) * 2 ^ d₂ := by nlinarith
      exact_mod_cast this
    nlinarith
  have hq_close : q₁ = q₂ ∨ q₁ + 1 = q₂ ∨ q₂ + 1 = q₁ := by
    have h12 : (q₁ : ℝ) - (q₂ : ℝ) < 2 := by
      have habs := abs_lt.mp hdist
      have hdiv : ((q₁ : ℝ) - (q₂ : ℝ) - 1) / (2 : ℝ) ^ m < 1 / (2 : ℝ) ^ m := by
        have : ((q₁ : ℝ) - (q₂ : ℝ) - 1) / (2 : ℝ) ^ m =
            (q₁ : ℝ) / (2 : ℝ) ^ m - ((q₂ : ℝ) + 1) / (2 : ℝ) ^ m := by ring
        linarith
      have := (div_lt_div_iff_of_pos_right hpos_m).mp hdiv
      linarith
    have h21 : (q₂ : ℝ) - (q₁ : ℝ) < 2 := by
      have habs := abs_lt.mp hdist
      have hdiv : ((q₂ : ℝ) - (q₁ : ℝ) - 1) / (2 : ℝ) ^ m < 1 / (2 : ℝ) ^ m := by
        have : ((q₂ : ℝ) - (q₁ : ℝ) - 1) / (2 : ℝ) ^ m =
            (q₂ : ℝ) / (2 : ℝ) ^ m - ((q₁ : ℝ) + 1) / (2 : ℝ) ^ m := by ring
        linarith
      have := (div_lt_div_iff_of_pos_right hpos_m).mp hdiv
      linarith
    have h12' : (q₁ : ℤ) - (q₂ : ℤ) < 2 := by exact_mod_cast h12
    have h21' : (q₂ : ℤ) - (q₁ : ℤ) < 2 := by exact_mod_cast h21
    omega
  have h3 : |f (dyadicNNReal m q₁) - f (dyadicNNReal m q₂)| ≤ ((7 : ℝ) / 8) ^ m := by
    rcases hq_close with hqeq | h12 | h21
    · rw [hqeq, sub_self, abs_zero]; positivity
    · rw [← h12, abs_sub_comm]
      exact hstep m le_rfl q₁ hq₁_lt
    · rw [← h21]
      exact hstep m le_rfl q₂ hq₂_lt
  calc |f (dyadicNNReal n₁ k₁) - f (dyadicNNReal n₂ k₂)|
      = |(f (dyadicNNReal n₁ k₁) - f (dyadicNNReal m q₁)) +
         (f (dyadicNNReal m q₁) - f (dyadicNNReal m q₂)) -
         (f (dyadicNNReal n₂ k₂) - f (dyadicNNReal m q₂))| := by ring_nf
    _ ≤ |f (dyadicNNReal n₁ k₁) - f (dyadicNNReal m q₁)| +
        |f (dyadicNNReal m q₁) - f (dyadicNNReal m q₂)| +
        |f (dyadicNNReal n₂ k₂) - f (dyadicNNReal m q₂)| := by
          calc _ ≤ |(f (dyadicNNReal n₁ k₁) - f (dyadicNNReal m q₁)) +
                    (f (dyadicNNReal m q₁) - f (dyadicNNReal m q₂))| +
                   |f (dyadicNNReal n₂ k₂) - f (dyadicNNReal m q₂)| := abs_sub _ _
            _ ≤ _ := add_le_add_left (abs_add_le _ _) _
    _ ≤ 8 * ((7 : ℝ) / 8) ^ m + ((7 : ℝ) / 8) ^ m + 8 * ((7 : ℝ) / 8) ^ m :=
          add_le_add (add_le_add h1 h3) h2
    _ = 17 * ((7 : ℝ) / 8) ^ m := by ring

/-- The bad dyadic increment event at scale `m` on `[0, J]`. -/
def badDyadicEvent (J m : ℕ) : Set (ℝ≥0 → ℝ) :=
  ⋃ k : Fin (J * 2 ^ m),
    {ω : ℝ≥0 → ℝ | ((7 : ℝ) / 8) ^ m < |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|}

theorem measurableSet_badDyadicEvent (J m : ℕ) : MeasurableSet (badDyadicEvent J m) := by
  refine MeasurableSet.iUnion fun k => ?_
  have hsub : Measurable (fun ω : ℝ≥0 → ℝ =>
      ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)) :=
    (measurable_pi_apply (dyadicNNReal m (k.1 + 1))).sub (measurable_pi_apply (dyadicNNReal m k.1))
  have hmeas : Measurable (fun ω : ℝ≥0 → ℝ =>
      |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|) :=
    continuous_abs.measurable.comp hsub
  exact measurableSet_lt measurable_const hmeas

/-- Markov bound on `badDyadicEvent J m` using the fourth-moment Kolmogorov condition. -/
theorem measure_badDyadicEvent_le (J m : ℕ) :
    wienerPreMeasure (badDyadicEvent J m) ≤
      (J : ℝ≥0∞) * (brownianFourthMomentConst : ℝ≥0∞) *
        (ENNReal.ofReal ((4096 : ℝ) / 4802)) ^ m := by
  have hsingle : ∀ k : Fin (J * 2 ^ m),
      wienerPreMeasure {ω : ℝ≥0 → ℝ |
          ((7 : ℝ) / 8) ^ m < |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|} ≤
        (brownianFourthMomentConst : ℝ≥0∞) *
          (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m) := by
    intro k
    set c : ℝ := ((7 : ℝ) / 8) ^ m
    have hc_pos : 0 < c := by positivity
    have hsub : {ω : ℝ≥0 → ℝ | c < |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|} ⊆
        {ω : ℝ≥0 → ℝ | ENNReal.ofReal (c ^ 4) ≤
          edist (ω (dyadicNNReal m (k.1 + 1))) (ω (dyadicNNReal m k.1)) ^ (4 : ℝ)} := by
      intro ω hω
      change ENNReal.ofReal (c ^ 4) ≤ _
      have h1 : c ≤ |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)| := le_of_lt hω
      have h2 : c ^ 4 ≤ |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)| ^ 4 :=
        pow_le_pow_left₀ hc_pos.le h1 4
      rw [edist_dist, Real.dist_eq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h2
    have hmeas : AEMeasurable (fun ω : ℝ≥0 → ℝ =>
        edist (ω (dyadicNNReal m (k.1 + 1))) (ω (dyadicNNReal m k.1)) ^ (4 : ℝ))
        wienerPreMeasure :=
      (isKolmogorovProcess_preBrownian.measurable_edist.pow_const 4).aemeasurable
    have hmarkov := meas_ge_le_lintegral_div hmeas
      (ENNReal.ofReal_pos.mpr (pow_pos hc_pos 4)).ne' ENNReal.ofReal_ne_top
    have hkol := isKolmogorovProcess_preBrownian.kolmogorovCondition
      (dyadicNNReal m (k.1 + 1)) (dyadicNNReal m k.1)
    have hed : edist (dyadicNNReal m (k.1 + 1)) (dyadicNNReal m k.1) ^ (2 : ℝ) =
        ENNReal.ofReal ((1 / (2 : ℝ) ^ m) ^ 2) := by
      have h2r : edist (dyadicNNReal m (k.1 + 1)) (dyadicNNReal m k.1) ^ (2 : ℝ) =
          edist (dyadicNNReal m (k.1 + 1)) (dyadicNNReal m k.1) ^ (2 : ℕ) := by simp
      rw [h2r, edist_dist, ← ENNReal.ofReal_pow dist_nonneg, NNReal.dist_eq]
      congr 2
      simp only [coe_dyadicNNReal]
      have hsub : ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (k.1 : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by
        push_cast; ring
      rw [hsub, abs_of_pos (by positivity)]
    have hcalc : (brownianFourthMomentConst : ℝ≥0∞) *
          ENNReal.ofReal ((1 / (2 : ℝ) ^ m) ^ 2) / ENNReal.ofReal (c ^ 4) =
        (brownianFourthMomentConst : ℝ≥0∞) *
          (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m) := by
      have hnum : ENNReal.ofReal ((1 / (2 : ℝ) ^ m) ^ 2) / ENNReal.ofReal (c ^ 4) =
          (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m) := by
        rw [← ENNReal.ofReal_div_of_pos (pow_pos hc_pos 4)]
        rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4096 / 2401)]
        have h2pow : (2 : ℝ≥0∞) ^ (2 * m) = ENNReal.ofReal ((2 : ℝ) ^ (2 * m)) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
        rw [h2pow, ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        dsimp only [c]
        have hpow4 : (((7 : ℝ) / 8) ^ m) ^ 4 = ((2401 : ℝ) / 4096) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hpow2 : (1 / (2 : ℝ) ^ m) ^ 2 = 1 / (2 : ℝ) ^ (2 * m) := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm]
        rw [hpow4, hpow2]
        have hinv : ((4096 : ℝ) / 2401) ^ m = 1 / ((2401 : ℝ) / 4096) ^ m := by
          rw [one_div, ← inv_pow]; norm_num
        rw [hinv]
        ring
      rw [mul_div_assoc, mul_div_assoc, hnum]
    calc wienerPreMeasure {ω : ℝ≥0 → ℝ |
            c < |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|}
        ≤ wienerPreMeasure {ω : ℝ≥0 → ℝ | ENNReal.ofReal (c ^ 4) ≤
            edist (ω (dyadicNNReal m (k.1 + 1))) (ω (dyadicNNReal m k.1)) ^ (4 : ℝ)} :=
          measure_mono hsub
      _ ≤ (∫⁻ ω, edist (ω (dyadicNNReal m (k.1 + 1))) (ω (dyadicNNReal m k.1)) ^ (4 : ℝ)
            ∂wienerPreMeasure) / ENNReal.ofReal (c ^ 4) := hmarkov
      _ ≤ ((brownianFourthMomentConst : ℝ≥0∞) *
            edist (dyadicNNReal m (k.1 + 1)) (dyadicNNReal m k.1) ^ (2 : ℝ)) /
            ENNReal.ofReal (c ^ 4) := ENNReal.div_le_div_right hkol _
      _ = (brownianFourthMomentConst : ℝ≥0∞) *
            (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m) := by
          rw [hed]; exact hcalc
  calc wienerPreMeasure (badDyadicEvent J m)
      ≤ ∑ k : Fin (J * 2 ^ m), wienerPreMeasure {ω : ℝ≥0 → ℝ |
          ((7 : ℝ) / 8) ^ m < |ω (dyadicNNReal m (k.1 + 1)) - ω (dyadicNNReal m k.1)|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin (J * 2 ^ m), ((brownianFourthMomentConst : ℝ≥0∞) *
          (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m)) :=
        Finset.sum_le_sum fun k _ => hsingle k
    _ = ((J * 2 ^ m : ℕ) : ℝ≥0∞) * ((brownianFourthMomentConst : ℝ≥0∞) *
          (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = (J : ℝ≥0∞) * (brownianFourthMomentConst : ℝ≥0∞) *
          (ENNReal.ofReal ((4096 : ℝ) / 4802)) ^ m := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hfrac : (2 : ℝ≥0∞) ^ m * ((ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m /
            (2 : ℝ≥0∞) ^ (2 * m)) = (ENNReal.ofReal ((4096 : ℝ) / 4802)) ^ m := by
          have h2m : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          have h22m : (2 : ℝ≥0∞) ^ (2 * m) = ENNReal.ofReal ((2 : ℝ) ^ (2 * m)) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          rw [h2m, h22m, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2split : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
            rw [← pow_add, two_mul]
          rw [h2split]
          have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
          calc (2 : ℝ) ^ m * (((4096 : ℝ) / 2401) ^ m / ((2 : ℝ) ^ m * (2 : ℝ) ^ m))
              = ((4096 : ℝ) / 2401) ^ m / (2 : ℝ) ^ m := by field_simp
            _ = ((4096 : ℝ) / 4802) ^ m := by
                rw [← div_pow]; norm_num
        calc (J : ℝ≥0∞) * (2 : ℝ≥0∞) ^ m * ((brownianFourthMomentConst : ℝ≥0∞) *
              (ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m / (2 : ℝ≥0∞) ^ (2 * m))
            = (J : ℝ≥0∞) * (brownianFourthMomentConst : ℝ≥0∞) *
              ((2 : ℝ≥0∞) ^ m * ((ENNReal.ofReal ((4096 : ℝ) / 2401)) ^ m /
                (2 : ℝ≥0∞) ^ (2 * m))) := by
              rw [mul_div_assoc]; ring
          _ = (J : ℝ≥0∞) * (brownianFourthMomentConst : ℝ≥0∞) *
              (ENNReal.ofReal ((4096 : ℝ) / 4802)) ^ m := by rw [hfrac]

/-- The good sample-path event `goodBrownianSet`: `ω 0 = 0` and on every `[0, J]` (`J : ℕ`)
the dyadic increments eventually satisfy the `(7/8)^m` bound. -/
def goodBrownianSet : Set (ℝ≥0 → ℝ) :=
  {ω : ℝ≥0 → ℝ | ω 0 = 0} ∩
    ⋂ J : ℕ, ⋃ m₀ : ℕ, ⋂ m ≥ m₀, (badDyadicEvent J m)ᶜ

theorem measurableSet_goodBrownianSet : MeasurableSet goodBrownianSet := by
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_pi_apply (0 : ℝ≥0)) (measurableSet_singleton 0)
  · refine MeasurableSet.iInter fun J => MeasurableSet.iUnion fun m₀ =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        (measurableSet_badDyadicEvent J m).compl

/-- `goodBrownianSet` has full `wienerPreMeasure` measure (Borel–Cantelli over all `J : ℕ`). -/
theorem goodBrownianSet_ae : ∀ᵐ ω ∂wienerPreMeasure, ω ∈ goodBrownianSet := by
  have h0 : ∀ᵐ ω ∂wienerPreMeasure, ω 0 = 0 := isPreBrownianReal_eval.eval_zero_ae_eq_zero
  have hJ : ∀ J : ℕ, ∀ᵐ ω ∂wienerPreMeasure,
      ω ∈ ⋃ m₀ : ℕ, ⋂ m ≥ m₀, (badDyadicEvent J m)ᶜ := by
    intro J
    have hsum : ∑' m : ℕ, wienerPreMeasure (badDyadicEvent J m) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (measure_badDyadicEvent_le J))
      rw [ENNReal.tsum_mul_left]
      have hgeom : ∑' m : ℕ, (ENNReal.ofReal ((4096 : ℝ) / 4802)) ^ m ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        have hlt : ENNReal.ofReal ((4096 : ℝ) / 4802) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
        exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne'
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top J) ENNReal.coe_ne_top)
        hgeom
    have hbc : wienerPreMeasure (Filter.limsup (badDyadicEvent J) atTop) = 0 :=
      measure_limsup_atTop_eq_zero hsum
    have hae : ∀ᵐ ω ∂wienerPreMeasure, ω ∉ Filter.limsup (badDyadicEvent J) atTop := by
      rw [ae_iff]; simpa using hbc
    filter_upwards [hae] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists, Set.mem_compl_iff] at hω ⊢
    exact hω
  have hall : ∀ᵐ ω ∂wienerPreMeasure,
      ∀ J : ℕ, ω ∈ ⋃ m₀ : ℕ, ⋂ m ≥ m₀, (badDyadicEvent J m)ᶜ :=
    ae_all_iff.mpr hJ
  filter_upwards [h0, hall] with ω hω0 hωall
  exact ⟨hω0, Set.mem_iInter.mpr hωall⟩

/-- Dyadic floor approximation of `t : ℝ≥0` at scale `n`: `⌊2^n * t⌋ / 2^n`. -/
noncomputable def dyadicApprox (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  dyadicNNReal n ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊

theorem dyadicApprox_le (n : ℕ) (t : ℝ≥0) : (dyadicApprox n t : ℝ) ≤ (t : ℝ) := by
  simp only [dyadicApprox, coe_dyadicNNReal]
  rw [div_le_iff₀ (by positivity)]
  calc (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ)
      ≤ (2 : ℝ) ^ n * (t : ℝ) := Nat.floor_le (mul_nonneg (by positivity) t.2)
    _ = (t : ℝ) * (2 : ℝ) ^ n := mul_comm _ _

theorem sub_dyadicApprox_lt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - (dyadicApprox n t : ℝ) < 1 / (2 : ℝ) ^ n := by
  simp only [dyadicApprox, coe_dyadicNNReal]
  have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [lt_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  linarith

theorem dist_dyadicApprox_lt (n : ℕ) (t : ℝ≥0) :
    |(dyadicApprox n t : ℝ) - (t : ℝ)| < 1 / (2 : ℝ) ^ n := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (dyadicApprox_le n t))]
  exact sub_dyadicApprox_lt n t

theorem dyadicApprox_zero (n : ℕ) : dyadicApprox n 0 = 0 := by
  simp [dyadicApprox, dyadicNNReal_zero]

/-- On `goodBrownianSet`, `n ↦ ω (dyadicApprox n t)` is a Cauchy sequence for every `t : ℝ≥0`. -/
theorem cauchySeq_dyadicApprox_of_good {ω : ℝ≥0 → ℝ} (hω : ω ∈ goodBrownianSet) (t : ℝ≥0) :
    CauchySeq (fun n => ω (dyadicApprox n t)) := by
  set J : ℕ := ⌊(t : ℝ)⌋₊ + 2
  have ht_lt_J : (t : ℝ) < (J : ℝ) := by
    have h1 := Nat.lt_floor_add_one (t : ℝ)
    push_cast [J]; linarith
  have hJ_good := Set.mem_iInter.mp hω.2 J
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hJ_good
  have hstep : ∀ l ≥ m₀, ∀ k < J * 2 ^ l,
      |ω (dyadicNNReal l (k + 1)) - ω (dyadicNNReal l k)| ≤ ((7 : ℝ) / 8) ^ l := by
    intro l hl k hk
    have hnot : ω ∉ badDyadicEvent J l := by
      have := Set.mem_iInter.mp (Set.mem_iInter.mp hm₀ l) hl
      exact this
    by_contra hgt
    push Not at hgt
    exact hnot (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hgt⟩)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun m : ℕ => 17 * ((7 : ℝ) / 8) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 : ℝ) / 8)
      (by norm_num) (by norm_num)).const_mul 17
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  set m : ℕ := max m₀ m₁
  refine ⟨m + 1, fun n₁ hn₁ n₂ hn₂ => ?_⟩
  have hdist : |(dyadicApprox n₁ t : ℝ) - (dyadicApprox n₂ t : ℝ)| < 1 / (2 : ℝ) ^ m := by
    have h1 := dist_dyadicApprox_lt n₁ t
    have h2 := dist_dyadicApprox_lt n₂ t
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ n₁ ≤ 1 / (2 : ℝ) ^ (m + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn₁)
    have hle2 : (1 : ℝ) / (2 : ℝ) ^ n₂ ≤ 1 / (2 : ℝ) ^ (m + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn₂)
    have hhalf : 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ m := by
      rw [pow_succ]; ring
    calc |(dyadicApprox n₁ t : ℝ) - (dyadicApprox n₂ t : ℝ)|
        = |((dyadicApprox n₁ t : ℝ) - (t : ℝ)) - ((dyadicApprox n₂ t : ℝ) - (t : ℝ))| := by
          ring_nf
      _ ≤ |(dyadicApprox n₁ t : ℝ) - (t : ℝ)| + |(dyadicApprox n₂ t : ℝ) - (t : ℝ)| :=
          abs_sub _ _
      _ < 1 / (2 : ℝ) ^ n₁ + 1 / (2 : ℝ) ^ n₂ := add_lt_add h1 h2
      _ ≤ 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 1) := add_le_add hle1 hle2
      _ = 1 / (2 : ℝ) ^ m := hhalf
  have hk_lt : ∀ n : ℕ, ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ < J * 2 ^ n := by
    intro n
    have hle : (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) t.2)
    have hmul : (2 : ℝ) ^ n * (t : ℝ) < (J : ℝ) * (2 : ℝ) ^ n := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_right ht_lt_J (by positivity)
    have hltR : (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) < ((J * 2 ^ n : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using lt_of_le_of_lt hle hmul
    exact_mod_cast hltR
  have hpair := dyadic_chaining_pair
    (f := ω) (J := J) (m := m) (fun l hl => hstep l (le_trans (le_max_left _ _) hl))
    (by omega) (by omega) (hk_lt n₁) (hk_lt n₂) hdist
  have h17 : 17 * ((7 : ℝ) / 8) ^ m < ε := by
    have := hm₁ m (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hpair h17

/-- The **canonical continuous standard Brownian motion** on `(ℝ≥0 → ℝ, wienerPreMeasure)`:
every path `t ↦ canonicalBM t ω` is continuous on `ℝ≥0` and satisfies `canonicalBM 0 ω = 0`. -/
noncomputable def canonicalBM (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ :=
  open Classical in
  if ω ∈ goodBrownianSet then
    limUnder atTop (fun n => ω (dyadicApprox n t))
  else 0

theorem canonicalBM_zero (ω : ℝ≥0 → ℝ) : canonicalBM 0 ω = 0 := by
  classical
  unfold canonicalBM
  split_ifs with hω
  · have hconst : (fun n => ω (dyadicApprox n 0)) = fun _ => 0 := by
      ext n; rw [dyadicApprox_zero, hω.1]
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · rfl

/-- On `goodBrownianSet`, `n ↦ ω (dyadicApprox n t)` converges to `canonicalBM t ω`. -/
theorem tendsto_dyadicApprox_canonicalBM {ω : ℝ≥0 → ℝ} (hω : ω ∈ goodBrownianSet) (t : ℝ≥0) :
    Tendsto (fun n => ω (dyadicApprox n t)) atTop (𝓝 (canonicalBM t ω)) := by
  classical
  have hcauchy := cauchySeq_dyadicApprox_of_good hω t
  have hlim : Tendsto (fun n => ω (dyadicApprox n t)) atTop
      (𝓝 (limUnder atTop (fun n => ω (dyadicApprox n t)))) :=
    hcauchy.tendsto_limUnder
  simpa [canonicalBM, hω] using hlim

/-- **Every** sample path `t ↦ canonicalBM t ω` is continuous on `ℝ≥0`. -/
theorem canonicalBM_continuous (ω : ℝ≥0 → ℝ) : Continuous (fun t : ℝ≥0 => canonicalBM t ω) := by
  classical
  by_cases hω : ω ∈ goodBrownianSet
  · rw [Metric.continuous_iff]
    intro t ε hε
    set J : ℕ := ⌊(t : ℝ)⌋₊ + 3
    have hJ_good := Set.mem_iInter.mp hω.2 J
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hJ_good
    have hstep : ∀ l ≥ m₀, ∀ k < J * 2 ^ l,
        |ω (dyadicNNReal l (k + 1)) - ω (dyadicNNReal l k)| ≤ ((7 : ℝ) / 8) ^ l := by
      intro l hl k hk
      have hnot : ω ∉ badDyadicEvent J l := Set.mem_iInter.mp (Set.mem_iInter.mp hm₀ l) hl
      by_contra hgt
      push Not at hgt
      exact hnot (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hgt⟩)
    have htend : Tendsto (fun m : ℕ => 17 * ((7 : ℝ) / 8) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 : ℝ) / 8)
        (by norm_num) (by norm_num)).const_mul 17
    obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
    set m : ℕ := max m₀ m₁
    refine ⟨min (1 / (2 : ℝ) ^ (m + 1)) 1, lt_min (by positivity) zero_lt_one, fun s hs => ?_⟩
    have hs_dist : |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ) ^ (m + 1) := by
      rw [NNReal.dist_eq] at hs
      exact lt_of_lt_of_le hs (min_le_left _ _)
    have hs_lt_J : (s : ℝ) < (J : ℝ) := by
      have hs1 : |(s : ℝ) - (t : ℝ)| < 1 := by
        rw [NNReal.dist_eq] at hs
        exact lt_of_lt_of_le hs (min_le_right _ _)
      have hfl := Nat.lt_floor_add_one (t : ℝ)
      have := (abs_lt.mp hs1).2
      push_cast [J]; linarith
    have ht_lt_J : (t : ℝ) < (J : ℝ) := by
      have hfl := Nat.lt_floor_add_one (t : ℝ)
      push_cast [J]; linarith
    have hlim_sub : Tendsto (fun n => |ω (dyadicApprox n s) - ω (dyadicApprox n t)|) atTop
        (𝓝 |canonicalBM s ω - canonicalBM t ω|) :=
      ((tendsto_dyadicApprox_canonicalBM hω s).sub
        (tendsto_dyadicApprox_canonicalBM hω t)).abs
    have hev : ∀ᶠ n : ℕ in atTop,
        |ω (dyadicApprox n s) - ω (dyadicApprox n t)| ≤ 17 * ((7 : ℝ) / 8) ^ m := by
      filter_upwards [eventually_ge_atTop (m + 2)] with n hn
      have hds := dist_dyadicApprox_lt n s
      have hdt := dist_dyadicApprox_lt n t
      have hle_n : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ (m + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hdyad_dist : |(dyadicApprox n s : ℝ) - (dyadicApprox n t : ℝ)| < 1 / (2 : ℝ) ^ m := by
        have hsum : 1 / (2 : ℝ) ^ (m + 2) + 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 2) =
            1 / (2 : ℝ) ^ m := by
          rw [pow_succ, pow_succ]; ring
        calc |(dyadicApprox n s : ℝ) - (dyadicApprox n t : ℝ)|
            = |((dyadicApprox n s : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ)) -
               ((dyadicApprox n t : ℝ) - (t : ℝ))| := by ring_nf
          _ ≤ |((dyadicApprox n s : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ))| +
              |(dyadicApprox n t : ℝ) - (t : ℝ)| := abs_sub _ _
          _ ≤ |(dyadicApprox n s : ℝ) - (s : ℝ)| + |(s : ℝ) - (t : ℝ)| +
              |(dyadicApprox n t : ℝ) - (t : ℝ)| := add_le_add_left (abs_add_le _ _) _
          _ < 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ n := by linarith
          _ ≤ 1 / (2 : ℝ) ^ (m + 2) + 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 2) := by
              linarith
          _ = 1 / (2 : ℝ) ^ m := hsum
      have hk_s : ⌊(2 : ℝ) ^ n * (s : ℝ)⌋₊ < J * 2 ^ n := by
        have hle : (⌊(2 : ℝ) ^ n * (s : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (s : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) s.2)
        have hmul : (2 : ℝ) ^ n * (s : ℝ) < (J : ℝ) * (2 : ℝ) ^ n := by
          rw [mul_comm]; exact mul_lt_mul_of_pos_right hs_lt_J (by positivity)
        have : (⌊(2 : ℝ) ^ n * (s : ℝ)⌋₊ : ℝ) < ((J * 2 ^ n : ℕ) : ℝ) := by
          simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using lt_of_le_of_lt hle hmul
        exact_mod_cast this
      have hk_t : ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ < J * 2 ^ n := by
        have hle : (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) t.2)
        have hmul : (2 : ℝ) ^ n * (t : ℝ) < (J : ℝ) * (2 : ℝ) ^ n := by
          rw [mul_comm]; exact mul_lt_mul_of_pos_right ht_lt_J (by positivity)
        have : (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) < ((J * 2 ^ n : ℕ) : ℝ) := by
          simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using lt_of_le_of_lt hle hmul
        exact_mod_cast this
      exact dyadic_chaining_pair
        (f := ω) (J := J) (m := m) (fun l hl => hstep l (le_trans (le_max_left _ _) hl))
        (by omega) (by omega) hk_s hk_t hdyad_dist
    have hle_lim : |canonicalBM s ω - canonicalBM t ω| ≤ 17 * ((7 : ℝ) / 8) ^ m :=
      le_of_tendsto hlim_sub hev
    have h17 : 17 * ((7 : ℝ) / 8) ^ m < ε / 2 := by
      have := hm₁ m (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rw [Real.dist_eq]
    linarith
  · have hzero : (fun t : ℝ≥0 => canonicalBM t ω) = fun _ => 0 := by
      ext t; simp [canonicalBM, hω]
    rw [hzero]
    exact continuous_const

/-- For every fixed `t : ℝ≥0`, `canonicalBM t` is measurable. -/
theorem measurable_canonicalBM (t : ℝ≥0) : Measurable (canonicalBM t) := by
  classical
  have hlim : Measurable (fun ω : ℝ≥0 → ℝ => limUnder atTop (fun n => ω (dyadicApprox n t))) :=
    (StronglyMeasurable.limUnder (fun n =>
      (measurable_pi_apply (dyadicApprox n t)).stronglyMeasurable)).measurable
  exact hlim.ite measurableSet_goodBrownianSet measurable_const

/-- `canonicalBM` is a modification of the coordinate pre-Brownian process:
for every `t : ℝ≥0`, `canonicalBM t =ᵐ[wienerPreMeasure] (fun ω => ω t)`. -/
theorem canonicalBM_ae_eq (t : ℝ≥0) :
    canonicalBM t =ᵐ[wienerPreMeasure] (fun ω : ℝ≥0 → ℝ => ω t) := by
  -- Use Borel–Cantelli on the second moment `E[(ω(d_n) - ω(t))²] ≤ 2^(-n)` with threshold `(3/4)^n`.
  let bad : ℕ → Set (ℝ≥0 → ℝ) := fun n =>
    {ω : ℝ≥0 → ℝ | ((3 : ℝ) / 4) ^ n < |ω (dyadicApprox n t) - ω t|}
  have hbad_le : ∀ n : ℕ,
      wienerPreMeasure (bad n) ≤ ENNReal.ofReal (((8 : ℝ) / 9) ^ n) := by
    intro n
    have hlaw : HasLaw (fun ω : ℝ≥0 → ℝ => ω (dyadicApprox n t) - ω t)
        (gaussianReal 0 (nndist (dyadicApprox n t : ℝ) (t : ℝ))) wienerPreMeasure :=
      isPreBrownianReal_eval.hasLaw_sub (dyadicApprox n t) t
    set c : ℝ := ((3 : ℝ) / 4) ^ n
    have hc_pos : 0 < c := by positivity
    have hsub : bad n ⊆ {ω : ℝ≥0 → ℝ | ENNReal.ofReal (c ^ 2) ≤
        ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2)} := by
      intro ω hω
      change ENNReal.ofReal (c ^ 2) ≤ _
      apply ENNReal.ofReal_le_ofReal
      have h1 : c ≤ |ω (dyadicApprox n t) - ω t| := le_of_lt hω
      simpa [sq_abs] using pow_le_pow_left₀ hc_pos.le h1 2
    have hmeas : Measurable (fun ω : ℝ≥0 → ℝ =>
        ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2)) := by
      have hsub : Measurable (fun ω : ℝ≥0 → ℝ => ω (dyadicApprox n t) - ω t) :=
        (measurable_pi_apply (dyadicApprox n t)).sub (measurable_pi_apply t)
      exact (hsub.pow_const 2).ennreal_ofReal
    have hmarkov := meas_ge_le_lintegral_div (μ := wienerPreMeasure) hmeas.aemeasurable
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)).ne' ENNReal.ofReal_ne_top
    have hvar : ∫⁻ ω, ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2) ∂wienerPreMeasure =
        ENNReal.ofReal (nndist (dyadicApprox n t : ℝ) (t : ℝ) : ℝ) := by
      have hmap : ∫⁻ ω, ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2) ∂wienerPreMeasure =
          ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 (nndist (dyadicApprox n t : ℝ) (t : ℝ))) := by
        change ∫⁻ ω, (fun x : ℝ => ENNReal.ofReal (x ^ 2))
            ((fun ω : ℝ≥0 → ℝ => ω (dyadicApprox n t) - ω t) ω) ∂wienerPreMeasure = _
        rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop)
          hlaw.aemeasurable, hlaw.map_eq]
      rw [hmap]
      have hint : Integrable (fun x : ℝ => x ^ 2)
          (gaussianReal 0 (nndist (dyadicApprox n t : ℝ) (t : ℝ))) := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := nndist (dyadicApprox n t : ℝ) (t : ℝ)) 2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x)]
      congr 1
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := nndist (dyadicApprox n t : ℝ) (t : ℝ))
      rw [variance_eq_integral (by fun_prop)] at hv
      simpa [integral_id_gaussianReal] using hv
    have hdist_le : (nndist (dyadicApprox n t : ℝ) (t : ℝ) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by
      rw [coe_nndist, Real.dist_eq]
      exact (dist_dyadicApprox_lt n t).le
    calc wienerPreMeasure (bad n)
        ≤ wienerPreMeasure {ω : ℝ≥0 → ℝ | ENNReal.ofReal (c ^ 2) ≤
            ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2)} := measure_mono hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal ((ω (dyadicApprox n t) - ω t) ^ 2) ∂wienerPreMeasure) /
            ENNReal.ofReal (c ^ 2) := hmarkov
      _ = ENNReal.ofReal (nndist (dyadicApprox n t : ℝ) (t : ℝ) : ℝ) / ENNReal.ofReal (c ^ 2) := by
          rw [hvar]
      _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ n) / ENNReal.ofReal (c ^ 2) :=
          ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hdist_le) _
      _ = ENNReal.ofReal (((8 : ℝ) / 9) ^ n) := by
          rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hc_pos)]
          congr 1
          dsimp only [c]
          have hsq : (((3 : ℝ) / 4) ^ n) ^ 2 = ((9 : ℝ) / 16) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq]
          have h89 : ((8 : ℝ) / 9) ^ n = (1 / (2 : ℝ) ^ n) / ((9 : ℝ) / 16) ^ n := by
            rw [div_div, ← mul_pow, one_div, ← inv_pow]
            congr 1; norm_num
          exact h89.symm
  have hsum : ∑' n : ℕ, wienerPreMeasure (bad n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad_le)
    have hpow : (fun n : ℕ => ENNReal.ofReal (((8 : ℝ) / 9) ^ n)) =
        fun n : ℕ => (ENNReal.ofReal ((8 : ℝ) / 9)) ^ n := by
      ext n; exact ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8 / 9) n
    rw [hpow, ENNReal.tsum_geometric]
    have hlt : ENNReal.ofReal ((8 : ℝ) / 9) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne'
  have hbc : ∀ᵐ ω ∂wienerPreMeasure, ω ∉ Filter.limsup bad atTop := by
    rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero hsum
  filter_upwards [goodBrownianSet_ae, hbc] with ω hω hnot
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hnot
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] at hnot
  obtain ⟨N, hN⟩ := hnot
  have htend_ω : Tendsto (fun n => ω (dyadicApprox n t)) atTop (𝓝 (ω t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnotn := hN n hn
    change ¬ (((3 : ℝ) / 4) ^ n < |ω (dyadicApprox n t) - ω t|) at hnotn
    rw [Real.norm_eq_abs]
    exact le_of_not_gt hnotn
  exact tendsto_nhds_unique (tendsto_dyadicApprox_canonicalBM hω t) htend_ω

/-- **Existence of a canonical continuous standard Brownian motion**:
`canonicalBM` under `wienerPreMeasure` satisfies `IsBrownianReal`. -/
theorem isBrownianReal_canonicalBM :
    IsBrownianReal canonicalBM wienerPreMeasure where
  toIsPreBrownianReal := isPreBrownianReal_eval.congr (fun t => (canonicalBM_ae_eq t).symm)
  cont := ae_of_all _ canonicalBM_continuous

/-! ## 4. Uniform modulus of continuity and supremum tightness on `[0, M]` -/

/-- Modulus-of-continuity event for `canonicalBM` on `[0, M]` at mesh `δ` and threshold `η`. -/
def bmModulusEvent (M δ η : ℝ) : Set (ℝ≥0 → ℝ) :=
  {ω : ℝ≥0 → ℝ | ∃ s ∈ Icc (0 : ℝ) M, ∃ t ∈ Icc (0 : ℝ) M,
    |s - t| ≤ δ ∧ η < |canonicalBM s.toNNReal ω - canonicalBM t.toNNReal ω|}

/-- Helper: for any continuous `f : ℝ → ℝ`, a modulus exceedance on `[0, M]` at mesh `δ > 0`
is witnessed by a pair of rationals in `[0, M]` strictly within `δ`. -/
private theorem exists_rat_pair_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {M δ η : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (h : ∃ s ∈ Icc (0 : ℝ) M, ∃ t ∈ Icc (0 : ℝ) M, |s - t| ≤ δ ∧ η < |f s - f t|) :
    ∃ q₁ q₂ : ℚ, ((q₁ : ℝ) ∈ Icc (0 : ℝ) M ∧ (q₂ : ℝ) ∈ Icc (0 : ℝ) M ∧
      |(q₁ : ℝ) - (q₂ : ℝ)| < δ) ∧ η < |f q₁ - f q₂| := by
  rcases h with ⟨s, hs, t, ht, hst, hη⟩
  have hcont2 : Continuous (fun p : ℝ × ℝ => |f p.1 - f p.2|) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2) (s, t) hη
  rcases hM.eq_or_lt with rfl | hMpos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst hs0; subst ht0
    exact ⟨0, 0, ⟨by simp, by simp, by simpa using hδ⟩, by simpa using hη⟩
  · set θ : ℝ := min (r / (4 * (|s - t| + 1))) (1 / 4)
    have hθ_pos : 0 < θ := lt_min (by positivity) (by norm_num)
    have hθ_lt : θ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set s' : ℝ := (1 - θ) * s + θ * t
    set t' : ℝ := θ * s + (1 - θ) * t
    have hs'_mem : s' ∈ Icc (0 : ℝ) M := ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2, ht.2]⟩
    have ht'_mem : t' ∈ Icc (0 : ℝ) M := ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2, ht.2]⟩
    have hst'_lt : |s' - t'| < δ := by
      have hdiff : s' - t' = (1 - 2 * θ) * (s - t) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (s - t)]
    have hθ_mul : θ * |s - t| < r / 2 := by
      have hle : θ ≤ r / (4 * (|s - t| + 1)) := min_le_left _ _
      have hmul : θ * |s - t| ≤ r / (4 * (|s - t| + 1)) * |s - t| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      have hlt1 : r / (4 * (|s - t| + 1)) * |s - t| < r / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (s - t)]
      exact lt_of_le_of_lt hmul hlt1
    have hs'_dist : |s' - s| < r / 2 := by
      rw [show s' - s = θ * (t - s) by ring, abs_mul, abs_of_pos hθ_pos, abs_sub_comm]
      exact hθ_mul
    have ht'_dist : |t' - t| < r / 2 := by
      rw [show t' - t = θ * (s - t) by ring, abs_mul, abs_of_pos hθ_pos]
      exact hθ_mul
    set ρ : ℝ := min (r / 2) ((δ - |s' - t'|) / 2)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
    have hex_rat : ∀ u ∈ Icc (0 : ℝ) M, ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) M ∧ |(q : ℝ) - u| < ρ := by
      intro u hu
      by_cases hlo : u < M
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlo (show u < u + ρ by linarith))
        refine ⟨q, ⟨by linarith [hu.1], (lt_min_iff.mp hq2).1.le⟩, ?_⟩
        rw [abs_of_pos (by linarith)]
        linarith [(lt_min_iff.mp hq2).2]
      · have huM : u = M := le_antisymm hu.2 (le_of_not_gt hlo)
        rw [huM]
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hMpos (show M - ρ < M by linarith))
        refine ⟨q, ⟨(max_lt_iff.mp hq1).1.le, hq2.le⟩, ?_⟩
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith [(max_lt_iff.mp hq1).2]
    obtain ⟨q₁, hq₁_mem, hq₁_dist⟩ := hex_rat s' hs'_mem
    obtain ⟨q₂, hq₂_mem, hq₂_dist⟩ := hex_rat t' ht'_mem
    have hq_dist_lt : |(q₁ : ℝ) - (q₂ : ℝ)| < δ := by
      have hρ1 : ρ ≤ (δ - |s' - t'|) / 2 := min_le_right _ _
      calc |(q₁ : ℝ) - (q₂ : ℝ)|
          = |((q₁ : ℝ) - s') + (s' - t') - ((q₂ : ℝ) - t')| := by ring_nf
        _ ≤ |((q₁ : ℝ) - s') + (s' - t')| + |(q₂ : ℝ) - t'| := abs_sub _ _
        _ ≤ |(q₁ : ℝ) - s'| + |s' - t'| + |(q₂ : ℝ) - t'| := add_le_add_left (abs_add_le _ _) _
        _ < ρ + |s' - t'| + ρ := by linarith
        _ ≤ δ := by linarith
    have hball : ((q₁ : ℝ), (q₂ : ℝ)) ∈ Metric.ball (s, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hρ2 : ρ ≤ r / 2 := min_le_left _ _
      refine max_lt ?_ ?_
      · calc |(q₁ : ℝ) - s| = |((q₁ : ℝ) - s') + (s' - s)| := by ring_nf
          _ ≤ |(q₁ : ℝ) - s'| + |s' - s| := abs_add_le _ _
          _ < ρ + r / 2 := add_lt_add hq₁_dist hs'_dist
          _ ≤ r := by linarith
      · calc |(q₂ : ℝ) - t| = |((q₂ : ℝ) - t') + (t' - t)| := by ring_nf
          _ ≤ |(q₂ : ℝ) - t'| + |t' - t| := abs_add_le _ _
          _ < ρ + r / 2 := add_lt_add hq₂_dist ht'_dist
          _ ≤ r := by linarith
    exact ⟨q₁, q₂, ⟨hq₁_mem, hq₂_mem, hq_dist_lt⟩, hr_ball hball⟩

/-- By sample-path continuity, `bmModulusEvent M δ η` is equal to its countable rational
restriction (hence measurable!). -/
theorem bmModulusEvent_eq_rat {M δ η : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    bmModulusEvent M δ η =
      ⋃ q₁ : ℚ, ⋃ q₂ : ℚ,
        ⋃ (_ : (q₁ : ℝ) ∈ Icc (0 : ℝ) M ∧ (q₂ : ℝ) ∈ Icc (0 : ℝ) M ∧ |(q₁ : ℝ) - (q₂ : ℝ)| < δ),
          {ω : ℝ≥0 → ℝ | η < |canonicalBM (q₁ : ℝ).toNNReal ω -
            canonicalBM (q₂ : ℝ).toNNReal ω|} := by
  ext ω
  simp only [bmModulusEvent, Set.mem_iUnion, Set.mem_ofPred]
  constructor
  · intro h
    obtain ⟨q₁, q₂, hcond, hη⟩ := exists_rat_pair_of_continuous
      ((canonicalBM_continuous ω).comp continuous_real_toNNReal) hM hδ h
    exact ⟨q₁, q₂, hcond, hη⟩
  · rintro ⟨q₁, q₂, ⟨hq₁, hq₂, hlt⟩, hη⟩
    exact ⟨q₁, hq₁, q₂, hq₂, hlt.le, hη⟩

theorem measurableSet_bmModulusEvent {M δ η : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    MeasurableSet (bmModulusEvent M δ η) := by
  rw [bmModulusEvent_eq_rat hM hδ]
  refine MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun q₂ =>
    MeasurableSet.iUnion fun _ => ?_
  have hsub : Measurable (fun ω : ℝ≥0 → ℝ =>
      canonicalBM (q₁ : ℝ).toNNReal ω - canonicalBM (q₂ : ℝ).toNNReal ω) :=
    (measurable_canonicalBM _).sub (measurable_canonicalBM _)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hsub)

/-- **Uniform modulus-of-continuity tail convergence for `canonicalBM`**:
for every `M ≥ 0` and `η > 0`, the probability that `canonicalBM` oscillates by more than `η`
on `[0, M]` at scale `1 / (n + 1)` tends to `0` as `n → ∞`. -/
theorem canonicalBM_modulus_tendsto_zero {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    Tendsto (fun n : ℕ => wienerPreMeasure (bmModulusEvent M (1 / ((n : ℝ) + 1)) η))
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => bmModulusEvent M (1 / ((n : ℝ) + 1)) η) := by
    intro a b hab ω ⟨s, hs, t, ht, hst, hη'⟩
    refine ⟨s, hs, t, ht, hst.trans ?_, hη'⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hinter : (⋂ n : ℕ, bmModulusEvent M (1 / ((n : ℝ) + 1)) η) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have huc : UniformContinuousOn (fun u : ℝ => canonicalBM u.toNNReal ω) (Icc (0 : ℝ) M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        ((canonicalBM_continuous ω).comp continuous_real_toNNReal).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n, ?_⟩
    rintro ⟨s, hs, t, ht, hst, hgt⟩
    have hltδ : |s - t| < δ := by
      have h1 : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ_pos).mp hn
        linarith
      exact lt_of_le_of_lt hst h1
    have hle := hδ s hs t ht (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at hle
    linarith
  have hmeas : ∀ n : ℕ, NullMeasurableSet (bmModulusEvent M (1 / ((n : ℝ) + 1)) η) wienerPreMeasure :=
    fun n => (measurableSet_bmModulusEvent hM (by positivity)).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at hlim

/-- Supremum-exceedance event for `canonicalBM` on `[0, M]` at threshold `K`. -/
def bmSupEvent (M K : ℝ) : Set (ℝ≥0 → ℝ) :=
  {ω : ℝ≥0 → ℝ | ∃ s ∈ Icc (0 : ℝ) M, K < |canonicalBM s.toNNReal ω|}

theorem bmSupEvent_eq_rat {M K : ℝ} (hM : 0 ≤ M) :
    bmSupEvent M K =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) M},
        {ω : ℝ≥0 → ℝ | K < |canonicalBM (q.1 : ℝ).toNNReal ω|} := by
  ext ω
  simp only [bmSupEvent, Set.mem_iUnion, Set.mem_ofPred]
  constructor
  · rintro ⟨s, hs, hK⟩
    have hcont : Continuous (fun u : ℝ => |canonicalBM u.toNNReal ω|) :=
      ((canonicalBM_continuous ω).comp continuous_real_toNNReal).abs
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) s hK
    rcases hM.eq_or_lt with rfl | hMpos
    · have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact ⟨⟨0, by simp⟩, by simpa using hK⟩
    · by_cases hlo : s < M
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlo (show s < s + r by linarith))
        refine ⟨⟨q, ⟨by linarith [hs.1], (lt_min_iff.mp hq2).1.le⟩⟩, ?_⟩
        have hqr : (q : ℝ) < s + r := (lt_min_iff.mp hq2).2
        exact hr_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      · have hsM : s = M := le_antisymm hs.2 (le_of_not_gt hlo)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hMpos (show M - r < M by linarith))
        refine ⟨⟨q, ⟨(max_lt_iff.mp hq1).1.le, hq2.le⟩⟩, ?_⟩
        have hqr : M - r < (q : ℝ) := (max_lt_iff.mp hq1).2
        have hball : (q : ℝ) ∈ Metric.ball s r := by
          rw [hsM, Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
          linarith
        exact hr_ball hball
  · rintro ⟨⟨q, hq⟩, hK⟩
    exact ⟨q, hq, hK⟩

theorem measurableSet_bmSupEvent {M K : ℝ} (hM : 0 ≤ M) :
    MeasurableSet (bmSupEvent M K) := by
  rw [bmSupEvent_eq_rat hM]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_canonicalBM _))

/-- **Supremum tightness of `canonicalBM` on `[0, M]`**:
`P(∃ s ∈ [0, M], n < |canonicalBM s|) → 0` as `n → ∞`. -/
theorem canonicalBM_sup_tail_tendsto_zero {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ => wienerPreMeasure (bmSupEvent M (n : ℝ))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => bmSupEvent M (n : ℝ)) := by
    intro a b hab ω ⟨s, hs, hgt⟩
    exact ⟨s, hs, lt_of_le_of_lt (Nat.cast_le.mpr hab) hgt⟩
  have hinter : (⋂ n : ℕ, bmSupEvent M (n : ℝ)) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hbdd : BddAbove ((fun u : ℝ => |canonicalBM u.toNNReal ω|) '' Icc (0 : ℝ) M) :=
      (isCompact_Icc.image_of_continuousOn
        ((canonicalBM_continuous ω).comp continuous_real_toNNReal).abs.continuousOn).bddAbove
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, ?_⟩
    rintro ⟨s, hs, hgt⟩
    have hle : |canonicalBM s.toNNReal ω| ≤ B := hB ⟨s, hs, rfl⟩
    linarith
  have hmeas : ∀ n : ℕ, NullMeasurableSet (bmSupEvent M (n : ℝ)) wienerPreMeasure :=
    fun n => (measurableSet_bmSupEvent hM).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at hlim

/-! ## 5. Independent multi-reaction continuous Brownian family -/

/-- Canonical product probability measure carrying `|R|` independent continuous standard
Brownian motions indexed by `R`. -/
noncomputable def multiWienerMeasure (R : Type*) [Fintype R] : Measure (R → (ℝ≥0 → ℝ)) :=
  Measure.pi (fun _ : R => wienerPreMeasure)

instance isProbabilityMeasure_multiWienerMeasure (R : Type*) [Fintype R] :
    IsProbabilityMeasure (multiWienerMeasure R) := by
  unfold multiWienerMeasure
  infer_instance

/-- The `r`-th coordinate Brownian motion on `(R → (ℝ≥0 → ℝ), multiWienerMeasure R)`. -/
noncomputable def multiBM {R : Type*} (r : R) (t : ℝ≥0) (ω : R → (ℝ≥0 → ℝ)) : ℝ :=
  canonicalBM t (ω r)

theorem multiBM_continuous {R : Type*} (r : R) (ω : R → (ℝ≥0 → ℝ)) :
    Continuous (fun t : ℝ≥0 => multiBM r t ω) :=
  canonicalBM_continuous (ω r)

theorem multiBM_zero {R : Type*} (r : R) (ω : R → (ℝ≥0 → ℝ)) :
    multiBM r 0 ω = 0 :=
  canonicalBM_zero (ω r)

theorem measurable_multiBM {R : Type*} (r : R) (t : ℝ≥0) :
    Measurable (multiBM r t) :=
  (measurable_canonicalBM t).comp (measurable_pi_apply r)

/-- Each coordinate `multiBM r` is a genuine continuous standard Brownian motion under
`multiWienerMeasure R`. -/
theorem isBrownianReal_multiBM {R : Type*} [Fintype R] (r : R) :
    IsBrownianReal (multiBM r) (multiWienerMeasure R) := by
  have hmp : MeasurePreserving (fun ω : R → (ℝ≥0 → ℝ) => ω r)
      (multiWienerMeasure R) wienerPreMeasure :=
    measurePreserving_eval (fun _ : R => wienerPreMeasure) r
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ (multiBM_continuous r)⟩
  have h1 := isBrownianReal_canonicalBM.hasLaw I
  have hcomp : (fun ω : R → (ℝ≥0 → ℝ) => I.restrict (multiBM r · ω)) =
      (fun ω₀ : ℝ≥0 → ℝ => I.restrict (canonicalBM · ω₀)) ∘ (fun ω : R → (ℝ≥0 → ℝ) => ω r) := rfl
  rw [hcomp]
  exact h1.comp hmp.hasLaw

/-- The family of coordinate Brownian motions `(multiBM r)_{r : R}` is mutually independent under
`multiWienerMeasure R`. -/
theorem iIndepFun_multiBM (R : Type*) [Fintype R] :
    iIndepFun (fun (r : R) (ω : R → (ℝ≥0 → ℝ)) => fun (t : ℝ≥0) => multiBM r t ω)
      (multiWienerMeasure R) := by
  have hmeas : ∀ r : R, Measurable (fun ω₀ : ℝ≥0 → ℝ => fun t : ℝ≥0 => canonicalBM t ω₀) :=
    fun _ => Measurable.of_eval (fun t => measurable_canonicalBM t)
  exact iIndepFun_pi (μ := fun _ : R => wienerPreMeasure)
    (X := fun (_ : R) (ω₀ : ℝ≥0 → ℝ) => fun t : ℝ≥0 => canonicalBM t ω₀)
    (fun r => (hmeas r).aemeasurable)

end Stochastic
end CRNT
