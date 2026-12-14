import CRNT.Extensions.DelaySemistability
import CRNT.Equilibria.ComplexBalanceGeometry
import CRNT.Equilibria.ComplexBalanceStructure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Full Lipták–Hangos–Pituk–Szederkényi Convergence for Complex-Balanced Delay Systems (Leaf E3)

This module closes the remaining semistability / convergence obligations of
Lipták–Hangos–Pituk–Szederkényi (*Semistability of complex balanced kinetic systems with arbitrary
time delays*, Systems & Control Letters 114, 2018) on top of `CRNT.Extensions.DelaySemistability`:

1. **Quantitative Gibbs lower bound** (`sq_div_two_mul_le_gibbs`): for `0 < a, b ≤ M`,
   `(b - a)² / (2 M) ≤ b - a (log b - log a + 1)`.
2. **Exact complex-balance cancellation of the delay field**
   (`delayField_eq_sum_sub_of_complexBalanced`):
   `delayField κ τ x t s = ∑ r, κ_r (A_r(t - τ_r) - B_r(t)) (y'_r)_s`,
   where `A_r(t - τ_r) = x(t - τ_r)^{y_r}` and `B_r(t) = x*^{y_r} exp(L_{y'_r}(x(t)))`.
   In particular, zero dissipation immediately forces `delayField κ τ x t = 0`.
3. **Barbalat's lemma** (`barbalat_tendsto_zero`): a nonpositive, uniformly continuous derivative
   of a bounded-below function tends to `0` at `+∞`.
4. **Delay Birch uniqueness** (`delay_complexBalanced_unique_of_conserved`): in any delayed
   stoichiometric compatibility class (fixed values of `delayConservedQuantity` for all
   `w ∈ orthSum N.stoichSubspace`), there is at most one positive complex-balanced equilibrium.
5. **Main convergence theorem** (`complexBalanced_delay_tendsto_equilibrium`): every global
   positive solution of a complex-balanced delay mass-action system with arbitrary delays
   `τ_r ≥ 0` that stays in a compact positive box `[m, M]^S` (`0 < m ≤ M`) has
   `V'(t) → 0`, `ẋ(t) → 0`, and converges as `t → ∞` to the unique positive complex-balanced
   equilibrium `z*` in its delayed compatibility class (with no singleton ω-limit assumption).
-/

namespace CRNT

namespace Network

open scoped BigOperators
open Filter Topology Set

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### 1. Quantitative Gibbs inequality -/

/-- For `0 < a, b ≤ M`, `(b - a)² / (2 M) ≤ b - a (log b - log a + 1)`. -/
theorem sq_div_two_mul_le_gibbs {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (haM : a ≤ M) (hbM : b ≤ M) :
    (b - a) ^ 2 / (2 * M) ≤ b - a * (Real.log b - Real.log a + 1) := by
  let f : ℝ → ℝ := fun u => u - a * (Real.log u - Real.log a + 1) - (u - a) ^ 2 / (2 * M)
  have hfa : f a = 0 := by simp [f]
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt f ((u - a) * (M - u) / (u * M)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun u : ℝ => a * (Real.log u - Real.log a + 1)) (a * u⁻¹) u := by
      have hlog := (Real.hasDerivAt_log hu.ne').sub_const (Real.log a) |>.add_const 1
      exact hlog.const_mul a
    have h3 : HasDerivAt (fun u : ℝ => (u - a) ^ 2 / (2 * M)) ((u - a) / M) u := by
      have hsq : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (u - a) ^ (2 - 1) * 1) u :=
        ((hasDerivAt_id u).sub_const a).pow 2
      have hdiv := hsq.div_const (2 * M)
      refine hdiv.congr_deriv ?_
      have hMne : M ≠ 0 := hM.ne'
      field_simp [hMne]
      simp
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hune : u ≠ 0 := hu.ne'
    have hMne : M ≠ 0 := hM.ne'
    field_simp [hune, hMne]
  have hfb : 0 ≤ f b := by
    rcases le_total a b with hab | hba
    · have hmono : MonotoneOn f (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
        · intro u hu
          exact (hderiv u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
        · intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha (interior_subset hu).1
          exact (hderiv u hu_pos).differentiableAt.differentiableWithinAt
        · intro u hu
          have huI : u ∈ Icc a b := interior_subset hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha huI.1
          rw [(hderiv u hu_pos).deriv]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr huI.1) (sub_nonneg.mpr (huI.2.trans hbM)))
            (mul_pos hu_pos hM).le
      rw [← hfa]
      exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · have hanti : AntitoneOn f (Icc b a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc b a) ?_ ?_ ?_
        · intro u hu
          exact (hderiv u (lt_of_lt_of_le hb hu.1)).continuousAt.continuousWithinAt
        · intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hb (interior_subset hu).1
          exact (hderiv u hu_pos).differentiableAt.differentiableWithinAt
        · intro u hu
          have huI : u ∈ Icc b a := interior_subset hu
          have hu_pos : 0 < u := lt_of_lt_of_le hb huI.1
          rw [(hderiv u hu_pos).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huI.2)
              (sub_nonneg.mpr (huI.2.trans haM)))
            (mul_pos hu_pos hM).le
      rw [← hfa]
      exact hanti ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
  dsimp only [f] at hfb
  linarith

/-! ### 2. Barbalat's lemma -/

/-- **Barbalat's lemma for antitone differentiable functions.** If `f` is bounded below on
`[0, ∞)`, `f' ≤ 0` everywhere, and `f'` is uniformly continuous on `[0, ∞)`, then `f'(t) → 0`
as `t → +∞`. -/
theorem barbalat_tendsto_zero {f f' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t, f' t ≤ 0)
    (hbdd : ∃ B, ∀ t ≥ 0, B ≤ f t)
    (hunif : UniformContinuousOn f' (Ici 0)) :
    Tendsto f' atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∀ N : ℝ, ∃ t ≥ N, f' t ≤ -ε := by
    intro N
    obtain ⟨t, htN, hdist⟩ := hnot N
    refine ⟨t, htN, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (hnonpos t)] at hdist
    linarith
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hstep : ∀ t : ℝ, 0 ≤ t → f' t ≤ -ε → f (t + δ') ≤ f t - (ε / 2) * δ' := by
    intro t ht0 hft
    have hmvt := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + δ')
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => hderiv u)
    obtain ⟨c, ⟨htc, hctd⟩, hslope⟩ := hmvt
    have hc0 : 0 ≤ c := le_trans ht0 htc.le
    have hcdist : dist c t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htc)]
      dsimp only [δ'] at hctd
      linarith
    have hfc_dist : dist (f' c) (f' t) < ε / 2 := hδu c hc0 t ht0 hcdist
    rw [Real.dist_eq] at hfc_dist
    have hfc : f' c ≤ -(ε / 2) := by
      have := (abs_lt.mp hfc_dist).2
      linarith
    have hsub : f (t + δ') - f t = f' c * δ' := by
      have hne : (t + δ' - t) ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      linarith
    nlinarith
  -- Construct an increasing sequence of times with `t (k+1) ≥ t k + δ'` and `f' (t k) ≤ -ε`.
  have hnext : ∀ N : ℝ, ∃ t : ℝ, N ≤ t ∧ f' t ≤ -ε := hfreq
  choose next hnext_ge hnext_le using hnext
  let seq : ℕ → ℝ := Nat.rec (next 0) (fun _ prev => next (prev + δ'))
  have hseq_nonneg : ∀ k, 0 ≤ seq k := by
    intro k
    induction k with
    | zero => exact hnext_ge 0
    | succ k ih => exact le_trans (by linarith) (hnext_ge (seq k + δ'))
  have hseq_le : ∀ k, f' (seq k) ≤ -ε := by
    intro k
    cases k with
    | zero => exact hnext_le 0
    | succ k => exact hnext_le (seq k + δ')
  have hanti : Antitone f := antitone_of_hasDerivAt_nonpos hderiv hnonpos
  have hdrop : ∀ k : ℕ, f (seq k + δ') ≤ f 0 - ((k : ℝ) + 1) * ((ε / 2) * δ') := by
    intro k
    induction k with
    | zero =>
      have h1 := hstep (seq 0) (hseq_nonneg 0) (hseq_le 0)
      have h2 : f (seq 0) ≤ f 0 := hanti (hseq_nonneg 0)
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ k ih =>
      have hge : seq k + δ' ≤ seq (k + 1) := hnext_ge (seq k + δ')
      have h1 := hstep (seq (k + 1)) (hseq_nonneg (k + 1)) (hseq_le (k + 1))
      have h2 : f (seq (k + 1)) ≤ f (seq k + δ') := hanti hge
      push_cast
      linarith
  obtain ⟨B, hB⟩ := hbdd
  have hpos_step : 0 < (ε / 2) * δ' := mul_pos (half_pos hε) hδ'
  obtain ⟨k, hk⟩ := exists_nat_gt ((f 0 - B) / ((ε / 2) * δ'))
  have h1 := hdrop k
  have h2 := hB (seq k + δ') (by linarith [hseq_nonneg k])
  have h3 : f 0 - B < (k : ℝ) * ((ε / 2) * δ') := (div_lt_iff₀ hpos_step).mp hk
  nlinarith

/-! ### 3. Complex-balance cancellation of `delayField` and quantitative dissipation -/

/-- **Complex-balance cancellation identity for the delay field.**
At any positive state along a trajectory `x` of a network with a positive complex-balanced
equilibrium `xs`, the delay field equals
`∑ r, κ_r (x(t - τ_r)^{y_r} - x*^{y_r} exp(L_{y'_r}(x(t)))) (y'_r)_s`. -/
theorem delayField_eq_sum_sub_of_complexBalanced (N : Network S) (κ : N.RateConstants)
    (τ : N.R → ℝ) {xs : Concentration S} (hxs : xs.Positive) (hcb : N.IsComplexBalanced κ xs)
    {x : ℝ → Concentration S} (hpos : ∀ t, (x t).Positive) (t : ℝ) (s : S) :
    N.delayField κ τ x t s =
      ∑ r, κ.k r *
        ((N.reaction r).source.massActionMonomial (x (t - τ r)) -
          (N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target (x t))) *
        ((N.reaction r).target s : ℝ) := by
  have hker := (N.isComplexBalanced_iff_kineticMap κ xs).mp hcb
  have hpair := N.sum_kineticMap_mul κ (N.complexMonomialVector xs)
    (fun c => Real.exp (delayLogRatio xs c.val (x t)) * (c.val s : ℝ))
  rw [hker] at hpair
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hpair
  have hzero :
      ∑ r, κ.k r *
        ((N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target (x t)) *
            ((N.reaction r).target s : ℝ) -
          (N.reaction r).source.massActionMonomial (x t) *
            ((N.reaction r).source s : ℝ)) = 0 := by
    rw [hpair]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmt := massActionMonomial_eq_mul_exp_logRatio hxs (hpos t) (N.reaction r).source
    rw [hmt]
    simp only [sourceIdx, targetIdx, complexMonomialVector]
    ring
  unfold delayField
  have hsub :
      (∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) *
          ((N.reaction r).target s : ℝ) -
        (N.reaction r).source.massActionMonomial (x t) * ((N.reaction r).source s : ℝ))) -
      (∑ r, κ.k r * ((N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t)) *
          ((N.reaction r).target s : ℝ) -
        (N.reaction r).source.massActionMonomial (x t) * ((N.reaction r).source s : ℝ))) =
      ∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) -
        (N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t))) *
        ((N.reaction r).target s : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  linarith

/-- **Zero dissipation forces zero velocity.** If the derivative of the Lyapunov–Krasovskii
functional vanishes at time `t`, then `N.delayField κ τ x t = 0`. -/
theorem delayField_eq_zero_of_delayLyapunov_deriv_eq_zero (N : Network S) (κ : N.RateConstants)
    (τ : N.R → ℝ) {xs : Concentration S} (hxs : xs.Positive) (hcb : N.IsComplexBalanced κ xs)
    {x : ℝ → Concentration S} (hpos : ∀ t, (x t).Positive) {t : ℝ}
    (hzero : ∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) *
        (delayLogRatio xs (N.reaction r).target (x t) -
          delayLogRatio xs (N.reaction r).source (x (t - τ r)) + 1) -
      (N.reaction r).source.massActionMonomial (x t)) = 0) :
    N.delayField κ τ x t = 0 := by
  have hratio := (N.delayLyapunov_deriv_eq_zero_iff κ τ hxs hcb hpos t).mp hzero
  funext s
  rw [N.delayField_eq_sum_sub_of_complexBalanced κ τ hxs hcb hpos t s]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr := hratio r
  have hA := massActionMonomial_eq_mul_exp_logRatio hxs (hpos (t - τ r)) (N.reaction r).source
  rw [hA, exp_delayLogRatio_eq_delayRatio hxs _ (hpos (t - τ r)), hr,
    ← exp_delayLogRatio_eq_delayRatio hxs _ (hpos t)]
  ring

/-- **Exact sum-of-Gibbs-defects formula for `-V'(t)`.** -/
theorem neg_delayLyapunov_deriv_eq_sum_gibbs (N : Network S) (κ : N.RateConstants) (τ : N.R → ℝ)
    {xs : Concentration S} (hxs : xs.Positive) (hcb : N.IsComplexBalanced κ xs)
    {x : ℝ → Concentration S} (hpos : ∀ t, (x t).Positive) (t : ℝ) :
    -(∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) *
        (delayLogRatio xs (N.reaction r).target (x t) -
          delayLogRatio xs (N.reaction r).source (x (t - τ r)) + 1) -
      (N.reaction r).source.massActionMonomial (x t))) =
    ∑ r, κ.k r *
      (((N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t))) -
        (N.reaction r).source.massActionMonomial (x (t - τ r)) *
          (Real.log ((N.reaction r).source.massActionMonomial xs *
              Real.exp (delayLogRatio xs (N.reaction r).target (x t))) -
            Real.log ((N.reaction r).source.massActionMonomial (x (t - τ r))) + 1)) := by
  have hker := (N.isComplexBalanced_iff_kineticMap κ xs).mp hcb
  have hpair := N.sum_kineticMap_mul κ (N.complexMonomialVector xs)
    (fun c => Real.exp (delayLogRatio xs c.val (x t)))
  rw [hker] at hpair
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hpair
  have hcb_sum :
      ∑ r, κ.k r * ((N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t)) -
        (N.reaction r).source.massActionMonomial (x t)) = 0 := by
    rw [hpair]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmt := massActionMonomial_eq_mul_exp_logRatio hxs (hpos t) (N.reaction r).source
    rw [hmt]
    simp only [sourceIdx, targetIdx, complexMonomialVector]
    ring
  rw [← Finset.sum_neg_distrib]
  have hadd :
      (∑ r, -(κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) *
          (delayLogRatio xs (N.reaction r).target (x t) -
            delayLogRatio xs (N.reaction r).source (x (t - τ r)) + 1) -
        (N.reaction r).source.massActionMonomial (x t)))) +
      (∑ r, κ.k r * ((N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t)) -
        (N.reaction r).source.massActionMonomial (x t))) =
      ∑ r, κ.k r *
        (((N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target (x t))) -
          (N.reaction r).source.massActionMonomial (x (t - τ r)) *
            (Real.log ((N.reaction r).source.massActionMonomial xs *
                Real.exp (delayLogRatio xs (N.reaction r).target (x t))) -
              Real.log ((N.reaction r).source.massActionMonomial (x (t - τ r))) + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hms0 : 0 < (N.reaction r).source.massActionMonomial xs :=
      Complex.massActionMonomial_pos hxs _
    have hAe : (N.reaction r).source.massActionMonomial (x (t - τ r)) =
        (N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).source (x (t - τ r))) :=
      massActionMonomial_eq_mul_exp_logRatio hxs (hpos (t - τ r)) _
    have hlogA : Real.log ((N.reaction r).source.massActionMonomial (x (t - τ r))) =
        Real.log ((N.reaction r).source.massActionMonomial xs) +
          delayLogRatio xs (N.reaction r).source (x (t - τ r)) := by
      rw [hAe, Real.log_mul hms0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlogB : Real.log ((N.reaction r).source.massActionMonomial xs *
          Real.exp (delayLogRatio xs (N.reaction r).target (x t))) =
        Real.log ((N.reaction r).source.massActionMonomial xs) +
          delayLogRatio xs (N.reaction r).target (x t) := by
      rw [Real.log_mul hms0.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlogA, hlogB]
    ring
  linarith

/-! ### 4. Delay Birch uniqueness -/

/-- The static (equilibrium) value of the delayed conserved functional attached to `w` at a
constant concentration `z`: `∑ s, w s * z s + ∑ r, κ_r τ_r (w · y_r) z^{y_r}`. -/
noncomputable def delayStaticConserved (N : Network S) (κ : N.RateConstants) (τ : N.R → ℝ)
    (w : S → ℝ) (z : Concentration S) : ℝ :=
  ∑ s, w s * z s +
    ∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
      (N.reaction r).source.massActionMonomial z

/-- **Delay Birch uniqueness (Lipták–Hangos–Pituk–Szederkényi 2018, Prop. 4.1).**
For arbitrary nonnegative delays `τ_r ≥ 0`, two positive complex-balanced equilibria having the
same values of `delayStaticConserved` on every conservation law `w ∈ orthSum N.stoichSubspace`
must be equal. -/
theorem delay_complexBalanced_unique_of_conserved (N : Network S) (κ : N.RateConstants)
    (τ : N.R → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    {z₁ z₂ : Concentration S} (hz₁ : z₁.Positive) (hz₂ : z₂.Positive)
    (hcb₁ : N.IsComplexBalanced κ z₁) (hcb₂ : N.IsComplexBalanced κ z₂)
    (hcons : ∀ w ∈ orthSum N.stoichSubspace,
      N.delayStaticConserved κ τ w z₁ = N.delayStaticConserved κ τ w z₂) :
    z₁ = z₂ := by
  have hwr : N.WeaklyReversible := N.weaklyReversible_of_positive_complexBalanced κ hz₁ hcb₁
  let w : S → ℝ := fun s => Real.log (z₁ s) - Real.log (z₂ s)
  have hw : w ∈ orthSum N.stoichSubspace :=
    N.logRatio_orthogonal_of_complexBalanced hwr κ hz₁ hz₂ hcb₁ hcb₂
  have heq := hcons w hw
  unfold delayStaticConserved at heq
  have hdiff :
      (∑ s, w s * (z₁ s - z₂ s)) +
      (∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
        ((N.reaction r).source.massActionMonomial z₁ -
          (N.reaction r).source.massActionMonomial z₂)) = 0 := by
    have e1 : ∑ s, w s * (z₁ s - z₂ s) = (∑ s, w s * z₁ s) - (∑ s, w s * z₂ s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have e2 :
        ∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
          ((N.reaction r).source.massActionMonomial z₁ -
            (N.reaction r).source.massActionMonomial z₂) =
        (∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
            (N.reaction r).source.massActionMonomial z₁) -
        (∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
            (N.reaction r).source.massActionMonomial z₂) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    linarith
  have hlog_mono : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 ≤ (Real.log a - Real.log b) * (a - b) := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.log_le_log ha hab)) (sub_nonpos.mpr hab)
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.log_le_log hb hba)) (sub_nonneg.mpr hba)
  have hspecies_nonneg : ∀ s, 0 ≤ w s * (z₁ s - z₂ s) := fun s =>
    hlog_mono (hz₁ s) (hz₂ s)
  have hrxn_nonneg : ∀ r, 0 ≤ κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
      ((N.reaction r).source.massActionMonomial z₁ -
        (N.reaction r).source.massActionMonomial z₂) := by
    intro r
    have hm1 : 0 < (N.reaction r).source.massActionMonomial z₁ :=
      Complex.massActionMonomial_pos hz₁ _
    have hm2 : 0 < (N.reaction r).source.massActionMonomial z₂ :=
      Complex.massActionMonomial_pos hz₂ _
    have hlogm : ∑ s, w s * ((N.reaction r).source s : ℝ) =
        Real.log ((N.reaction r).source.massActionMonomial z₁) -
          Real.log ((N.reaction r).source.massActionMonomial z₂) := by
      have h1 := massActionMonomial_eq_mul_exp_logRatio hz₂ hz₁ (N.reaction r).source
      have hlog1 : Real.log ((N.reaction r).source.massActionMonomial z₁) =
          Real.log ((N.reaction r).source.massActionMonomial z₂) +
            delayLogRatio z₂ (N.reaction r).source z₁ := by
        rw [h1, Real.log_mul hm2.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog1, add_sub_cancel_left, delayLogRatio]
      exact Finset.sum_congr rfl fun s _ => by simp [w, mul_comm]
    rw [hlogm, mul_assoc]
    exact mul_nonneg (mul_nonneg (κ.positive r).le (hτ r)) (hlog_mono hm1 hm2)
  have hsum_species_zero : ∑ s, w s * (z₁ s - z₂ s) = 0 := by
    have hs1 : 0 ≤ ∑ s, w s * (z₁ s - z₂ s) := Finset.sum_nonneg fun s _ => hspecies_nonneg s
    have hs2 : 0 ≤ ∑ r, κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
        ((N.reaction r).source.massActionMonomial z₁ -
          (N.reaction r).source.massActionMonomial z₂) :=
      Finset.sum_nonneg fun r _ => hrxn_nonneg r
    linarith
  funext s
  have hs0 : w s * (z₁ s - z₂ s) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hspecies_nonneg i)).mp hsum_species_zero s
      (Finset.mem_univ s)
  rcases mul_eq_zero.mp hs0 with hw0 | hz0
  · exact Real.log_injOn_pos (hz₁ s) (hz₂ s) (sub_eq_zero.mp hw0)
  · exact sub_eq_zero.mp hz0

/-! ### 5. Main convergence theorem (LHPS 2018, Theorem 3.1) -/

/-- **Lipták–Hangos–Pituk–Szederkényi Convergence Theorem.**
Let `N` be a chemical reaction network with a positive complex-balanced equilibrium `xs` at
rate constants `κ`, and let `τ : N.R → ℝ` be arbitrary nonnegative delays (`∀ r, 0 ≤ τ r`).
If `x : ℝ → Concentration S` is a global positive delay solution staying in a compact positive
box `[m, M]^S` (`0 < m`) on `[-τ_max, ∞)` (where `∀ r, τ r ≤ τ_max`), then:
1. the Lyapunov–Krasovskii dissipation tends to `0`,
2. the velocity `N.delayField κ τ x t` tends to `0`, and
3. `x(t)` converges as `t → +∞` to the **unique** positive complex-balanced equilibrium `z*`
   matching `x`'s delayed conserved quantities. -/
theorem complexBalanced_delay_tendsto_equilibrium (N : Network S) (κ : N.RateConstants)
    (τ : N.R → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    {xs : Concentration S} (hxs : xs.Positive) (hcb : N.IsComplexBalanced κ xs)
    {x : ℝ → Concentration S} (hx : N.IsDelaySolution κ τ x) (hpos : ∀ t, (x t).Positive)
    {m M τ_max : ℝ} (hm : 0 < m) (hτ_max_nonneg : 0 ≤ τ_max) (hτ_le : ∀ r, τ r ≤ τ_max)
    (hbox : ∀ t, -τ_max ≤ t → ∀ s, m ≤ x t s ∧ x t s ≤ M) :
    ∃! z : Concentration S,
      z.Positive ∧ N.IsComplexBalanced κ z ∧
      (∀ w ∈ orthSum N.stoichSubspace,
        N.delayStaticConserved κ τ w z = N.delayConservedQuantity κ τ w x 0) ∧
      Tendsto x atTop (nhds z) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  -- Step 1: Uniform bound on `delayField κ τ x t` for `t ≥ 0`.
  let box : Set (Concentration S) := Set.pi Set.univ fun _ => Icc m M
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_in_box : ∀ t, -τ_max ≤ t → x t ∈ box := fun t ht s _ => hbox t ht s
  have hfield_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 0, ∀ s, |N.delayField κ τ x t s| ≤ K := by
    let F : Concentration S × (N.R → Concentration S) → ℝ := fun p =>
      ∑ s, |∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (p.2 r) *
          ((N.reaction r).target s : ℝ) -
        (N.reaction r).source.massActionMonomial p.1 * ((N.reaction r).source s : ℝ))|
    have hF_cont : Continuous F := by
      refine continuous_finsetSum _ fun s _ => (continuous_finsetSum _ fun r _ => ?_).abs
      exact continuous_const.mul
        ((((continuous_massActionMonomial _).comp ((continuous_apply r).comp continuous_snd)).mul
            continuous_const).sub
          (((continuous_massActionMonomial _).comp continuous_fst).mul continuous_const))
    let D : Set (Concentration S × (N.R → Concentration S)) :=
      box ×ˢ (Set.pi Set.univ fun _ => box)
    have hD_compact : IsCompact D :=
      hbox_compact.prod (isCompact_univ_pi fun _ => hbox_compact)
    obtain ⟨K, hK⟩ := hD_compact.exists_bound_of_continuousOn hF_cont.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun t ht s => ?_⟩
    have hmem : (x t, fun r => x (t - τ r)) ∈ D := by
      refine ⟨hx_in_box t (by linarith), fun r _ => hx_in_box (t - τ r) ?_⟩
      linarith [hτ_le r]
    have hle : |N.delayField κ τ x t s| ≤ F (x t, fun r => x (t - τ r)) := by
      refine Finset.single_le_sum (f := fun i => |N.delayField κ τ x t i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ s)
    have hF_le : F (x t, fun r => x (t - τ r)) ≤ K := by
      have hnorm := hK (x t, fun r => x (t - τ r)) hmem
      rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans hnorm
    exact (hle.trans hF_le).trans (le_max_left _ _)
  obtain ⟨K, hK0, hK⟩ := hfield_bdd
  -- Step 2: `x` is uniformly continuous on `[-τ_max, ∞)`.
  have hx_lipschitz_nonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ∀ s, |x u s - x v s| ≤ K * |u - v| := by
    intro u v hu hv s
    rcases eq_or_ne u v with rfl | hne
    · simp
    · wlog huv : u < v generalizing u v
      · have hvu : v < u := lt_of_le_of_ne (not_lt.mp huv) hne.symm
        simpa [abs_sub_comm] using this v u hv hu hne.symm hvu
      have hmvt := exists_hasDerivAt_eq_slope (fun t => x t s) (fun t => N.delayField κ τ x t s)
        huv (fun t _ => ((hasDerivAt_pi.mp (hx t)) s).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_pi.mp (hx t)) s)
      obtain ⟨c, ⟨huc, _⟩, hslope⟩ := hmvt
      have hsub : x v s - x u s = N.delayField κ τ x c s * (v - u) := by
        have := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hslope
        linarith
      rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hK c (le_trans hu huc.le) s) (abs_nonneg _)
  have hx_unif : UniformContinuousOn x (Ici (-τ_max)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hcomp_unif : UniformContinuousOn x (Icc (-τ_max) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hxc.continuousOn
    obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.uniformContinuousOn_iff.mp hcomp_unif (ε / 2) (half_pos hε)
    let δ₂ : ℝ := ε / (2 * (K + 1))
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) zero_lt_one, fun u hu v hv huv => ?_⟩
    have hdist_le : ∀ a b : Concentration S, (∀ s, |a s - b s| < ε) → dist a b < ε := by
      intro a b hab
      rw [dist_pi_lt_iff hε]
      exact fun s => by rw [Real.dist_eq]; exact hab s
    have h1 : |u - v| < 1 := by
      rw [Real.dist_eq] at huv
      exact lt_of_lt_of_le huv (min_le_right _ _)
    have hδ1_lt : dist u v < δ₁ :=
      lt_of_lt_of_le huv ((min_le_left _ _).trans (min_le_left _ _))
    have hδ2_lt : |u - v| < δ₂ := by
      rw [Real.dist_eq] at huv
      exact lt_of_lt_of_le huv ((min_le_left _ _).trans (min_le_right _ _))
    by_cases hboth : 0 ≤ u ∧ 0 ≤ v
    · refine hdist_le _ _ fun s => ?_
      calc |x u s - x v s| ≤ K * |u - v| := hx_lipschitz_nonneg u v hboth.1 hboth.2 s
        _ ≤ (K + 1) * |u - v| := by nlinarith [abs_nonneg (u - v)]
        _ < (K + 1) * δ₂ := mul_lt_mul_of_pos_left hδ2_lt (by positivity)
        _ = ε / 2 := by dsimp [δ₂]; field_simp [show (K + 1 : ℝ) ≠ 0 by positivity]
        _ < ε := half_lt_self hε
    · -- At least one of `u, v` is `< 0`, so both lie in `[-τ_max, 1]`!
      have hu1 : u ≤ 1 := by
        rcases not_and_or.mp hboth with hu0 | hv0
        · linarith
        · have := (abs_lt.mp h1).2; linarith
      have hv1 : v ≤ 1 := by
        rcases not_and_or.mp hboth with hu0 | hv0
        · have := (abs_lt.mp h1).1; linarith
        · linarith
      exact lt_trans (hδ₁u u ⟨hu, hu1⟩ v ⟨hv, hv1⟩ hδ1_lt) (half_lt_self hε)
  -- Step 3: `V'(t)` is uniformly continuous on `[0, ∞)` and hence tends to `0` by Barbalat's lemma.
  let V' : ℝ → ℝ := fun t =>
    ∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (x (t - τ r)) *
        (delayLogRatio xs (N.reaction r).target (x t) -
          delayLogRatio xs (N.reaction r).source (x (t - τ r)) + 1) -
      (N.reaction r).source.massActionMonomial (x t))
  have hV'_unif : UniformContinuousOn V' (Ici 0) := by
    let D : Set (Concentration S × (N.R → Concentration S)) :=
      box ×ˢ (Set.pi Set.univ fun _ => box)
    have hD_compact : IsCompact D :=
      hbox_compact.prod (isCompact_univ_pi fun _ => hbox_compact)
    let G : Concentration S × (N.R → Concentration S) → ℝ := fun p =>
      ∑ r, κ.k r * ((N.reaction r).source.massActionMonomial (p.2 r) *
          (delayLogRatio xs (N.reaction r).target p.1 -
            delayLogRatio xs (N.reaction r).source (p.2 r) + 1) -
        (N.reaction r).source.massActionMonomial p.1)
    have hG_cont : ContinuousOn G D := by
      have hlog_cont : ContinuousOn (fun z : Concentration S => fun s => Real.log (z s)) box := by
        refine continuousOn_pi.mpr fun s => ContinuousOn.log ?_ ?_
        · exact (continuous_apply s).continuousOn
        · intro z hz; exact (lt_of_lt_of_le hm (hz s (Set.mem_univ s)).1).ne'
      have hL_cont : ∀ c : Complex S, ContinuousOn (delayLogRatio xs c) box := by
        intro c
        unfold delayLogRatio
        refine continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
        exact ((continuous_apply s).comp_continuousOn hlog_cont).sub continuousOn_const
      refine continuousOn_finsetSum _ fun r _ => continuousOn_const.mul ?_
      have hp1 : MapsTo Prod.fst D box := fun p hp => hp.1
      have hp2 : MapsTo (fun p : Concentration S × (N.R → Concentration S) => p.2 r) D box :=
        fun p hp => hp.2 r (Set.mem_univ r)
      refine (((continuous_massActionMonomial _).continuousOn.comp
            ((continuous_apply r).comp continuous_snd).continuousOn hp2).mul
          ((((hL_cont _).comp continuous_fst.continuousOn hp1).sub
            ((hL_cont _).comp ((continuous_apply r).comp continuous_snd).continuousOn hp2)).add
            continuousOn_const)).sub
        ((continuous_massActionMonomial _).continuousOn.comp continuous_fst.continuousOn hp1)
    have hG_unif : UniformContinuousOn G D := hD_compact.uniformContinuousOn_of_continuous hG_cont
    let φ : ℝ → Concentration S × (N.R → Concentration S) := fun t => (x t, fun r => x (t - τ r))
    have hφ_unif : UniformContinuousOn φ (Ici 0) := by
      rw [Metric.uniformContinuousOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hx_unif ε hε
      refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hδu u (by show -τ_max ≤ u; linarith [Set.mem_Ici.mp hu])
          v (by show -τ_max ≤ v; linarith [Set.mem_Ici.mp hv]) huv, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro r
      have hshift_dist : dist (u - τ r) (v - τ r) < δ := by
        simpa [Real.dist_eq] using huv
      exact hδu (u - τ r) (by show -τ_max ≤ u - τ r; linarith [Set.mem_Ici.mp hu, hτ_le r])
        (v - τ r) (by show -τ_max ≤ v - τ r; linarith [Set.mem_Ici.mp hv, hτ_le r]) hshift_dist
    have hφ_maps : MapsTo φ (Ici 0) D := fun t ht =>
      ⟨hx_in_box t (by linarith [Set.mem_Ici.mp ht]),
        fun r _ => hx_in_box (t - τ r) (by linarith [Set.mem_Ici.mp ht, hτ_le r])⟩
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hGδ⟩ := Metric.uniformContinuousOn_iff.mp hG_unif ε hε
    obtain ⟨δ₂, hδ₂, hφδ⟩ := Metric.uniformContinuousOn_iff.mp hφ_unif δ₁ hδ₁
    exact ⟨δ₂, hδ₂, fun u hu v hv huv =>
      hGδ (φ u) (hφ_maps hu) (φ v) (hφ_maps hv) (hφδ u hu v hv huv)⟩
  have hV'_tendsto : Tendsto V' atTop (nhds 0) :=
    barbalat_tendsto_zero
      (fun t => N.delayLyapunov_hasDerivAt κ τ (xs := xs) hx hpos t)
      (fun t => N.delayLyapunov_deriv_nonpos κ τ hxs hcb hpos t)
      ⟨0, fun t _ => N.delayLyapunov_nonneg κ τ hxs hpos hτ t⟩
      hV'_unif
  -- Step 4: For each reaction `r`, `A_r(t - τ_r) - B_r(t) → 0` as `t → ∞`, hence `x'(t) → 0`.
  let A : N.R → ℝ → ℝ := fun r t => (N.reaction r).source.massActionMonomial (x (t - τ r))
  let B : N.R → ℝ → ℝ := fun r t =>
    (N.reaction r).source.massActionMonomial xs *
      Real.exp (delayLogRatio xs (N.reaction r).target (x t))
  have hAB_tendsto : ∀ r, Tendsto (fun t => A r t - B r t) atTop (nhds 0) := by
    intro r
    -- Upper bound `C > 0` on both `A r t` and `B r t` for `t ≥ 0`.
    have hA_bdd : ∃ C₁ > 0, ∀ t ≥ 0, A r t ≤ C₁ := by
      obtain ⟨C₁, hC₁⟩ := hbox_compact.exists_bound_of_continuousOn
        (continuous_massActionMonomial (N.reaction r).source).continuousOn
      refine ⟨max C₁ 1, by positivity, fun t ht => ?_⟩
      have hmem := hx_in_box (t - τ r) (by linarith [hτ_le r])
      have hnorm := hC₁ (x (t - τ r)) hmem
      rw [Real.norm_eq_abs] at hnorm
      exact ((le_abs_self _).trans hnorm).trans (le_max_left _ _)
    have hB_bdd : ∃ C₂ > 0, ∀ t ≥ 0, B r t ≤ C₂ := by
      have hB_cont : ContinuousOn (fun z : Concentration S =>
          (N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target z)) box := by
        refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
        unfold delayLogRatio
        refine continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
        refine (ContinuousOn.log (continuous_apply s).continuousOn fun z hz =>
          (lt_of_lt_of_le hm (hz s (Set.mem_univ s)).1).ne').sub continuousOn_const
      obtain ⟨C₂, hC₂⟩ := hbox_compact.exists_bound_of_continuousOn hB_cont
      refine ⟨max C₂ 1, by positivity, fun t ht => ?_⟩
      have hnorm := hC₂ (x t) (hx_in_box t (by linarith))
      rw [Real.norm_eq_abs] at hnorm
      exact ((le_abs_self _).trans hnorm).trans (le_max_left _ _)
    obtain ⟨C₁, hC₁, hA_le⟩ := hA_bdd
    obtain ⟨C₂, hC₂, hB_le⟩ := hB_bdd
    set C : ℝ := max C₁ C₂
    have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
    have hsq_le : ∀ t ≥ 0, (B r t - A r t) ^ 2 ≤ (2 * C / κ.k r) * (-V' t) := by
      intro t ht
      have hApos : 0 < A r t := Complex.massActionMonomial_pos (hpos _) _
      have hBpos : 0 < B r t :=
        mul_pos (Complex.massActionMonomial_pos hxs _) (Real.exp_pos _)
      have hgibbs := sq_div_two_mul_le_gibbs hApos hBpos hC
        ((hA_le t ht).trans (le_max_left _ _)) ((hB_le t ht).trans (le_max_right _ _))
      have hnegV := N.neg_delayLyapunov_deriv_eq_sum_gibbs κ τ hxs hcb hpos t
      have hsingle : κ.k r * (B r t - A r t * (Real.log (B r t) - Real.log (A r t) + 1)) ≤
          -V' t := by
        rw [hnegV]
        refine Finset.single_le_sum
          (f := fun r' => κ.k r' * (B r' t - A r' t * (Real.log (B r' t) - Real.log (A r' t) + 1)))
          (fun r' _ => ?_) (Finset.mem_univ r)
        have hA' : 0 < A r' t := Complex.massActionMonomial_pos (hpos _) _
        have hB' : 0 < B r' t :=
          mul_pos (Complex.massActionMonomial_pos hxs _) (Real.exp_pos _)
        exact mul_nonneg (κ.positive r').le
          (sub_nonneg.mpr (mul_log_sub_log_add_one_le hA' hB'))
      have hk := κ.positive r
      have h1 : κ.k r * ((B r t - A r t) ^ 2 / (2 * C)) ≤ -V' t :=
        (mul_le_mul_of_nonneg_left hgibbs hk.le).trans hsingle
      have h2 : (B r t - A r t) ^ 2 / (2 * C) ≤ (-V' t) / κ.k r :=
        (le_div_iff₀ hk).mpr (by linarith)
      have h3 : (B r t - A r t) ^ 2 ≤ ((-V' t) / κ.k r) * (2 * C) :=
        (div_le_iff₀ (by positivity : 0 < 2 * C)).mp h2
      linarith [show ((-V' t) / κ.k r) * (2 * C) = (2 * C / κ.k r) * (-V' t) by ring]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcoeff : 0 < 2 * C / κ.k r := div_pos (by positivity) (κ.positive r)
    have hneg_t : Tendsto (fun t => -V' t) atTop (nhds 0) := by
      simpa using hV'_tendsto.neg
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hneg_t) (ε ^ 2 / (2 * C / κ.k r))
      (div_pos (sq_pos_of_pos hε) hcoeff)
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    have htT : T ≤ t := le_trans (le_max_left _ _) ht
    have hV_small := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (neg_nonneg.mpr
      (N.delayLyapunov_deriv_nonpos κ τ hxs hcb hpos t))] at hV_small
    have hsq := hsq_le t ht0
    have hsq_lt : (B r t - A r t) ^ 2 < ε ^ 2 := by
      calc (B r t - A r t) ^ 2 ≤ (2 * C / κ.k r) * (-V' t) := hsq
        _ < (2 * C / κ.k r) * (ε ^ 2 / (2 * C / κ.k r)) :=
          mul_lt_mul_of_pos_left hV_small hcoeff
        _ = ε ^ 2 := mul_div_cancel₀ _ hcoeff.ne'
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    nlinarith [sq_abs (B r t - A r t), abs_nonneg (B r t - A r t)]
  have hfield_tendsto : ∀ s, Tendsto (fun t => N.delayField κ τ x t s) atTop (nhds 0) := by
    intro s
    have hfn : (fun t => N.delayField κ τ x t s) =
        fun t => ∑ r, κ.k r * (A r t - B r t) * ((N.reaction r).target s : ℝ) := by
      funext t
      exact N.delayField_eq_sum_sub_of_complexBalanced κ τ hxs hcb hpos t s
    rw [hfn]
    have hsum : Tendsto (fun t => ∑ r, κ.k r * (A r t - B r t) * ((N.reaction r).target s : ℝ))
        atTop (nhds (∑ _r : N.R, (0 : ℝ))) :=
      tendsto_finsetSum _ fun r _ => by
        simpa using ((hAB_tendsto r).const_mul (κ.k r)).mul_const ((N.reaction r).target s : ℝ)
    simpa using hsum
  -- Step 5: `x(t - s) - x(t) → 0` uniformly for `s ∈ [0, τ_max]`.
  have hshift_tendsto : ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ_max → ∀ s,
      Tendsto (fun t => x (t - δ) s - x t s) atTop (nhds 0) := by
    intro δ hδ0 hδmax s
    rcases eq_or_lt_of_le hδ0 with rfl | hδpos
    · simp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (hfield_tendsto s)) (ε / δ) (div_pos hε hδpos)
    refine ⟨T + δ, fun t ht => ?_⟩
    have hmvt := exists_hasDerivAt_eq_slope (fun u => x u s) (fun u => N.delayField κ τ x u s)
      (by linarith : t - δ < t)
      (fun u _ => ((hasDerivAt_pi.mp (hx u)) s).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_pi.mp (hx u)) s)
    obtain ⟨c, ⟨htc, _⟩, hslope⟩ := hmvt
    have hcT : T ≤ c := by linarith
    have hfc := hT c hcT
    rw [Real.dist_eq, sub_zero] at hfc ⊢
    have hsub : x t s - x (t - δ) s = N.delayField κ τ x c s * δ := by
      have := (eq_div_iff (show t - (t - δ) ≠ 0 by linarith)).mp hslope
      linarith
    rw [abs_sub_comm, hsub, abs_mul, abs_of_pos hδpos]
    exact (mul_lt_mul_of_pos_right hfc hδpos).trans_eq (div_mul_cancel₀ ε hδpos.ne')
  -- Step 6: Any cluster point `z` of `x` at `+∞` is a positive complex-balanced equilibrium
  -- matching `x`'s delayed conserved quantities.
  have hcluster_prop : ∀ z : Concentration S, MapClusterPt z atTop x →
      z.Positive ∧ N.IsComplexBalanced κ z ∧
      (∀ w ∈ orthSum N.stoichSubspace,
        N.delayStaticConserved κ τ w z = N.delayConservedQuantity κ τ w x 0) := by
    intro z hz
    -- Extract a sequence `u n → ∞` with `x (u n) → z`.
    have hseq_exists : ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun n => x (u n)) atTop (nhds z) := by
      have hfreq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ dist (x t) z < 1 / ((n : ℝ) + 1) := by
        intro n
        have h1 : Metric.ball z (1 / ((n : ℝ) + 1)) ∈ nhds z :=
          Metric.ball_mem_nhds z (by positivity)
        have h2 : Set.Ici (n : ℝ) ∈ (atTop : Filter ℝ) := Filter.Ici_mem_atTop (n : ℝ)
        have hne : (x ⁻¹' Metric.ball z (1 / ((n : ℝ) + 1)) ∩ Set.Ici (n : ℝ)).Nonempty := by
          have hcl : ClusterPt z (Filter.map x atTop) := hz
          rw [clusterPt_iff_nonempty] at hcl
          obtain ⟨y, hy1, ⟨t, ht2, rfl⟩⟩ := hcl h1 (Filter.image_mem_map h2)
          exact ⟨t, hy1, ht2⟩
        obtain ⟨t, ht1, ht2⟩ := hne
        exact ⟨t, ht2, ht1⟩
      choose u hu_ge hu_dist using hfreq
      refine ⟨u, tendsto_atTop_atTop.mpr fun b => ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
      · obtain ⟨N, hN⟩ := exists_nat_ge b
        exact ⟨N, fun n hn => hN.trans ((Nat.cast_le.mpr hn).trans (hu_ge n))⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => lt_trans (hu_dist n) ?_⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hn1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1e : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
    obtain ⟨u, hu_top, hu_lim⟩ := hseq_exists
    have hz_in_box : z ∈ box := by
      have hev : ∀ᶠ n in atTop, x (u n) ∈ box :=
        (hu_top.eventually (Filter.eventually_ge_atTop (-τ_max))).mono
          fun n hn => hx_in_box (u n) hn
      exact hbox_compact.isClosed.mem_of_tendsto hu_lim hev
    have hz_pos : z.Positive := fun s => lt_of_lt_of_le hm (hz_in_box s (Set.mem_univ s)).1
    -- For every reaction `r`, `x (u n - τ r) → z`.
    have hu_del : ∀ r, Tendsto (fun n => x (u n - τ r)) atTop (nhds z) := by
      intro r
      rw [tendsto_pi_nhds]
      intro s
      have hdiff : Tendsto (fun n => x (u n - τ r) s - x (u n) s) atTop (nhds 0) :=
        (hshift_tendsto (τ r) (hτ r) (hτ_le r) s).comp hu_top
      have hcur : Tendsto (fun n => x (u n) s) atTop (nhds (z s)) :=
        (tendsto_pi_nhds.mp hu_lim) s
      simpa using hdiff.add hcur
    -- Pass to the limit in `A r (u n) - B r (u n) → 0` to get complex balance at `z`.
    have hratio_eq : ∀ r, delayRatio xs (N.reaction r).source z =
        delayRatio xs (N.reaction r).target z := by
      intro r
      have hA_lim : Tendsto (fun n => A r (u n)) atTop
          (nhds ((N.reaction r).source.massActionMonomial z)) :=
        ((continuous_massActionMonomial _).tendsto z).comp (hu_del r)
      have hL_cont : ContinuousAt (delayLogRatio xs (N.reaction r).target) z := by
        unfold delayLogRatio
        exact tendsto_finsetSum _ fun s _ =>
          ((((continuous_apply s).continuousAt (x := z)).log (hz_pos s).ne').sub
            continuousAt_const).const_mul _
      have hB_lim : Tendsto (fun n => B r (u n)) atTop
          (nhds ((N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target z))) :=
        ((Real.continuous_exp.tendsto _).comp (hL_cont.tendsto.comp hu_lim)).const_mul
          ((N.reaction r).source.massActionMonomial xs)
      have hdiff_lim : Tendsto (fun n => A r (u n) - B r (u n)) atTop (nhds 0) :=
        (hAB_tendsto r).comp hu_top
      have heq0 := tendsto_nhds_unique (hA_lim.sub hB_lim) hdiff_lim
      have heq : (N.reaction r).source.massActionMonomial z =
          (N.reaction r).source.massActionMonomial xs *
            Real.exp (delayLogRatio xs (N.reaction r).target z) := sub_eq_zero.mp heq0
      rw [exp_delayLogRatio_eq_delayRatio hxs _ hz_pos] at heq
      unfold delayRatio
      rw [heq, mul_div_cancel_left₀ _ (Complex.massActionMonomial_pos hxs _).ne']
      rfl
    have hz_cb : N.IsComplexBalanced κ z :=
      N.complexBalanced_of_ratio_const κ hxs hcb hz_pos hratio_eq
    -- Pass to the limit in `delayConservedQuantity_const`.
    have hz_cons : ∀ w ∈ orthSum N.stoichSubspace,
        N.delayStaticConserved κ τ w z = N.delayConservedQuantity κ τ w x 0 := by
      intro w hw
      have hconst : ∀ n, N.delayConservedQuantity κ τ w x (u n) =
          N.delayConservedQuantity κ τ w x 0 :=
        fun n => N.delayConservedQuantity_const κ τ hw hx (u n) 0
      -- Show `delayConservedQuantity κ τ w x (u n) → delayStaticConserved κ τ w z`.
      have h1 : Tendsto (fun n => ∑ s, w s * x (u n) s) atTop (nhds (∑ s, w s * z s)) :=
        tendsto_finsetSum _ fun s _ => ((tendsto_pi_nhds.mp hu_lim) s).const_mul (w s)
      have h2 : ∀ r, Tendsto (fun n => ∫ v in (u n - τ r)..(u n),
            (N.reaction r).source.massActionMonomial (x v)) atTop
          (nhds (τ r * (N.reaction r).source.massActionMonomial z)) := by
        intro r
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases eq_or_lt_of_le (hτ r) with hτ0 | hτpos
        · refine ⟨0, fun n _ => ?_⟩
          simp [← hτ0, hε]
        have hm_cont : ContinuousAt ((N.reaction r).source.massActionMonomial) z :=
          (continuous_massActionMonomial _).continuousAt
        obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hm_cont (ε / (2 * τ r))
          (div_pos hε (by positivity))
        -- Choose `N₀` so that for `n ≥ N₀`:
        -- (a) `dist (x (u n)) z < η / 2`
        -- (b) for all `t ≥ u n - τ r`, `‖x'(t)‖ < η / (2 * τ r)`
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_lim) (η / 2) (half_pos hη)
        have hfield_all : ∃ T₀, ∀ t ≥ T₀, ∀ s, |N.delayField κ τ x t s| < η / (2 * τ r) := by
          have hT : ∀ s, ∃ T_s, ∀ t ≥ T_s, |N.delayField κ τ x t s| < η / (2 * τ r) := by
            intro s
            obtain ⟨T_s, hTs⟩ := (Metric.tendsto_atTop.mp (hfield_tendsto s))
              (η / (2 * τ r)) (div_pos hη (by positivity))
            exact ⟨T_s, fun t ht => by simpa [Real.dist_eq] using hTs t ht⟩
          choose T_s hTs using hT
          refine ⟨∑ s : S, max (T_s s) 0, fun t ht s => hTs s t ?_⟩
          have hle : max (T_s s) 0 ≤ ∑ i : S, max (T_s i) 0 :=
            Finset.single_le_sum (f := fun i => max (T_s i) 0)
              (fun i _ => le_max_right _ _) (Finset.mem_univ s)
          exact (le_max_left _ _).trans (hle.trans ht)
        obtain ⟨T₀, hT₀⟩ := hfield_all
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hu_top) (T₀ + τ r))
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have hdist_u : dist (x (u n)) z < η / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
        have hu_ge : T₀ + τ r ≤ u n := hN₂ n (le_trans (le_max_right _ _) hn)
        have hbound_int : ∀ v ∈ Set.uIoc (u n - τ r) (u n),
            |(N.reaction r).source.massActionMonomial (x v) -
              (N.reaction r).source.massActionMonomial z| ≤ ε / (2 * τ r) := by
          intro v hv
          rw [Set.uIoc_of_le (by linarith : u n - τ r ≤ u n)] at hv
          have hv_dist : dist (x v) (x (u n)) < η / 2 := by
            rw [dist_pi_lt_iff (half_pos hη)]
            intro s
            rw [Real.dist_eq]
            rcases eq_or_lt_of_le hv.2 with rfl | hvu
            · simp [half_pos hη]
            · have hmvt := exists_hasDerivAt_eq_slope (fun t => x t s)
                (fun t => N.delayField κ τ x t s) hvu
                (fun t _ => ((hasDerivAt_pi.mp (hx t)) s).continuousAt.continuousWithinAt)
                (fun t _ => (hasDerivAt_pi.mp (hx t)) s)
              obtain ⟨c, ⟨hvc, _⟩, hslope⟩ := hmvt
              have hcT : T₀ ≤ c := by linarith [hv.1]
              have hfc := hT₀ c hcT s
              have hsub : x (u n) s - x v s = N.delayField κ τ x c s * (u n - v) := by
                have := (eq_div_iff (sub_ne_zero.mpr hvu.ne')).mp hslope
                linarith
              rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (sub_pos.mpr hvu)]
              have hlen : u n - v ≤ τ r := by linarith [hv.1]
              calc |N.delayField κ τ x c s| * (u n - v)
                  ≤ |N.delayField κ τ x c s| * τ r :=
                    mul_le_mul_of_nonneg_left hlen (abs_nonneg _)
                _ < (η / (2 * τ r)) * τ r := mul_lt_mul_of_pos_right hfc hτpos
                _ = η / 2 := by field_simp [hτpos.ne']
          have hvz : dist (x v) z < η := lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
          exact le_of_lt (by simpa [Real.dist_eq] using hη_ball hvz)
        have hconst_int : ∫ _v in (u n - τ r)..(u n),
            (N.reaction r).source.massActionMonomial z =
            τ r * (N.reaction r).source.massActionMonomial z := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        have hsub_int : (∫ v in (u n - τ r)..(u n), (N.reaction r).source.massActionMonomial (x v)) -
            (∫ _v in (u n - τ r)..(u n), (N.reaction r).source.massActionMonomial z) =
            ∫ v in (u n - τ r)..(u n),
              ((N.reaction r).source.massActionMonomial (x v) -
                (N.reaction r).source.massActionMonomial z) :=
          (intervalIntegral.integral_sub
            (((continuous_massActionMonomial _).comp hxc).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)).symm
        rw [Real.dist_eq, ← hconst_int, hsub_int]
        have hint_le : |∫ v in (u n - τ r)..(u n),
            ((N.reaction r).source.massActionMonomial (x v) -
              (N.reaction r).source.massActionMonomial z)| ≤
            (ε / (2 * τ r)) * |u n - (u n - τ r)| := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun v => (N.reaction r).source.massActionMonomial (x v) -
              (N.reaction r).source.massActionMonomial z)
            (a := u n - τ r) (b := u n) (C := ε / (2 * τ r))
            (fun v hv => by rw [Real.norm_eq_abs]; exact hbound_int v hv)
          rwa [Real.norm_eq_abs] at h
        have hcalc : (ε / (2 * τ r)) * |u n - (u n - τ r)| = ε / 2 := by
          rw [show u n - (u n - τ r) = τ r by ring, abs_of_pos hτpos]
          field_simp [hτpos.ne']
        linarith
      have htot : Tendsto (fun n => N.delayConservedQuantity κ τ w x (u n)) atTop
          (nhds (N.delayStaticConserved κ τ w z)) := by
        unfold delayConservedQuantity delayStaticConserved
        refine h1.add (tendsto_finsetSum _ fun r _ => ?_)
        have hlim := (h2 r).const_mul (κ.k r * ∑ s, w s * ((N.reaction r).source s : ℝ))
        have heq_rhs : (κ.k r * ∑ s, w s * ((N.reaction r).source s : ℝ)) *
            (τ r * (N.reaction r).source.massActionMonomial z) =
            κ.k r * τ r * (∑ s, w s * ((N.reaction r).source s : ℝ)) *
              (N.reaction r).source.massActionMonomial z := by ring
        rwa [heq_rhs] at hlim
      have hconst_lim : Tendsto (fun n => N.delayConservedQuantity κ τ w x (u n)) atTop
          (nhds (N.delayConservedQuantity κ τ w x 0)) := by
        simp_rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique htot hconst_lim
    exact ⟨hz_pos, hz_cb, hz_cons⟩
  -- Step 7: Existence of a cluster point, uniqueness via Delay Birch, and convergence `x(t) → z*`.
  have hev_box : ∀ᶠ t in atTop, x t ∈ box :=
    (Filter.eventually_ge_atTop (-τ_max)).mono fun t ht => hx_in_box t ht
  obtain ⟨z, _, hz_cluster⟩ := hbox_compact (f := Filter.map x atTop) (Filter.le_principal_iff.mpr hev_box)
  obtain ⟨hz_pos, hz_cb, hz_cons⟩ := hcluster_prop z hz_cluster
  have hz_tendsto : Tendsto x atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    -- Construct a sequence `t_n → ∞` with `x (t_n) ∈ box` and `dist (x (t_n)) z ≥ ε`.
    have hfreq : ∀ n : ℕ, ∃ t : ℝ, max (n : ℝ) (-τ_max) ≤ t ∧ ε ≤ dist (x t) z :=
      fun n => hnot (max (n : ℝ) (-τ_max))
    choose t ht_ge ht_far using hfreq
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => by
        obtain ⟨N, hN⟩ := exists_nat_ge b
        exact ⟨N, fun n hn => hN.trans ((Nat.cast_le.mpr hn).trans ((le_max_left _ _).trans (ht_ge n)))⟩
    have ht_box : ∀ n, x (t n) ∈ box := fun n => hx_in_box (t n) ((le_max_right _ _).trans (ht_ge n))
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hbox_compact.tendsto_subseq ht_box
    have hy_cluster : MapClusterPt y atTop x := by
      have hsub_top : Tendsto (t ∘ φ) atTop atTop := ht_top.comp hφ_mono.tendsto_atTop
      have hcl : ClusterPt y (Filter.map (x ∘ (t ∘ φ)) atTop) :=
        ClusterPt.of_le_nhds hφ_lim
      exact hcl.mono (by rw [← Filter.map_map]; exact Filter.map_mono hsub_top)
    obtain ⟨hy_pos, hy_cb, hy_cons⟩ := hcluster_prop y hy_cluster
    have hyz : y = z := N.delay_complexBalanced_unique_of_conserved κ τ hτ hy_pos hz_pos hy_cb hz_cb
      fun w hw => (hy_cons w hw).trans (hz_cons w hw).symm
    subst hyz
    have hlim_dist : Tendsto (fun n => dist (x (t (φ n))) y) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hφ_lim
    have hge_zero : ε ≤ 0 :=
      ge_of_tendsto hlim_dist (Filter.Eventually.of_forall fun n => ht_far (φ n))
    linarith
  refine ⟨z, ⟨hz_pos, hz_cb, hz_cons, hz_tendsto⟩, ?_⟩
  rintro y ⟨hy_pos, hy_cb, hy_cons, _⟩
  exact N.delay_complexBalanced_unique_of_conserved κ τ hτ hy_pos hz_pos hy_cb hz_cb
    fun w hw => (hy_cons w hw).trans (hz_cons w hw).symm

end Network

end CRNT
