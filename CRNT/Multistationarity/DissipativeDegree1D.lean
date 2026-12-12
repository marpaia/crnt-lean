import CRNT.Multistationarity.RankOneParameterRegion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Unconditional 1D dissipative Brouwer degree and rank-one CRN odd parity

This module proves the exact one-dimensional Brouwer degree formula for regular functions on a
compact interval `[a, b]` directly from the intermediate value theorem and local derivative signs,
with no supplied total-degree hypothesis and no singular-slice restriction:

* `CRNT.Degree1D.regular_zeros_finite`: any differentiable function `f : ℝ → ℝ` on `[a, b]` whose
  derivative does not vanish at any zero has finitely many zeros in `[a, b]`.
* `CRNT.Degree1D.signedCount_eq_of_endpoints`: the signed count of zeros in `[a, b]` equals
  `(if 0 < f b then 1 else 0) - (if 0 < f a then 1 else 0)`.
* `CRNT.Degree1D.dissipative_signedCount_eq_neg_one`: under the dissipative (inward-pointing)
  boundary condition `0 < f a` and `f b < 0`, the total signed degree is unconditionally `-1`.
* `CRNT.Degree1D.dissipative_card_zeros_odd`: the number of zeros is unconditionally odd.
* `CRNT.Degree1D.dissipative_three_zeros_of_pos_deriv`: if any zero has positive derivative,
  there are at least three distinct zeros in `(a, b)`.
* `CRNT.Degree1D.dissipative_degree_homotopy_invariant`: any two regular dissipative functions
  on `[a, b]` have the same signed zero count `-1`, regardless of singular intermediate slices.
* `CRNT.Network.rankOne_dissipative_degree_eq_neg_one`,
  `CRNT.Network.rankOne_dissipative_card_odd`,
  `CRNT.Network.rankOne_dissipative_three_steadyStates_of_pos_deriv`: direct instantiations on
  any rank-one CRN with compact positive compatibility classes and no boundary steady states.
-/

open Filter Set Topology
open scoped BigOperators

namespace CRNT

namespace Degree1D

/-- Near a regular zero `t₀` (`f t₀ = 0`, `f' t₀ ≠ 0`), `f t` has the same strict sign as
`(t - t₀) * f' t₀` on a punctured neighborhood `(t₀ - δ, t₀ + δ) \ {t₀}`. -/
theorem sign_near_regular_zero {f : ℝ → ℝ} {t₀ d : ℝ}
    (hderiv : HasDerivAt f d t₀) (hf0 : f t₀ = 0) (hd : d ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ → t ≠ t₀ → 0 < (t - t₀) * d * f t := by
  have hlim : Tendsto (slope f t₀) (𝓝[≠] t₀) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hball : Set.Ioo (d - |d| / 2) (d + |d| / 2) ∈ 𝓝 d :=
    Ioo_mem_nhds (by linarith [abs_pos.mpr hd]) (by linarith [abs_pos.mpr hd])
  have hev : (slope f t₀) ⁻¹' Set.Ioo (d - |d| / 2) (d + |d| / 2) ∈ 𝓝[≠] t₀ := hlim hball
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev
  refine ⟨δ, hδ, fun t htdist htne => ?_⟩
  have hmem : t ∈ Metric.ball t₀ δ ∩ ({t₀}ᶜ : Set ℝ) := by
    refine ⟨?_, htne⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact htdist
  have hval := hsub hmem
  simp only [Set.mem_preimage, Set.mem_Ioo, slope_def_field, hf0, sub_zero] at hval
  have hsign : 0 < d * (f t / (t - t₀)) := by
    rcases lt_or_gt_of_ne hd with hdneg | hdpos
    · have habs : |d| = -d := abs_of_neg hdneg
      have hlt : f t / (t - t₀) < 0 := by linarith [hval.2]
      exact mul_pos_of_neg_of_neg hdneg hlt
    · have habs : |d| = d := abs_of_pos hdpos
      have hgt : 0 < f t / (t - t₀) := by linarith [hval.1]
      exact mul_pos hdpos hgt
  have hsq : 0 < (t - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htne)
  have heq : (t - t₀) * d * f t = (t - t₀) ^ 2 * (d * (f t / (t - t₀))) := by
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr htne
    field_simp
  rw [heq]
  exact mul_pos hsq hsign

/-- Any differentiable function `f : ℝ → ℝ` on `[a, b]` whose derivative does not vanish at any
zero has only finitely many zeros in `[a, b]`. -/
theorem regular_zeros_finite {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hreg : ∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0) :
    {t ∈ Set.Icc a b | f t = 0}.Finite := by
  by_contra hinf
  have hinf' : {t ∈ Set.Icc a b | f t = 0}.Infinite := hinf
  let emb := hinf'.natEmbedding
  let u : ℕ → ℝ := fun n => (emb n).1
  have hu_mem : ∀ n, u n ∈ Set.Icc a b := fun n => (emb n).2.1
  have hu_zero : ∀ n, f (u n) = 0 := fun n => (emb n).2.2
  have hu_inj : Function.Injective u := fun m n h => emb.injective (Subtype.ext h)
  obtain ⟨t₀, ht₀, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hcont : ContinuousAt f t₀ := (hderiv t₀ ht₀).continuousAt
  have hf0 : f t₀ = 0 := by
    have hflim : Tendsto (fun k => f (u (φ k))) atTop (𝓝 (f t₀)) := hcont.tendsto.comp hφ_lim
    have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (f t₀)) := by
      simpa [hu_zero] using hflim
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  obtain ⟨δ, hδ, hsign⟩ := sign_near_regular_zero (hderiv t₀ ht₀) hf0 (hreg t₀ ht₀ hf0)
  have hev := (Metric.tendsto_atTop.mp hφ_lim) δ hδ
  obtain ⟨N, hN⟩ := hev
  -- Among `N` and `N + 1`, at least one has `u (φ k) ≠ t₀` by injectivity
  have hne_pair : u (φ N) ≠ t₀ ∨ u (φ (N + 1)) ≠ t₀ := by
    by_contra hboth
    push Not at hboth
    have heq : φ N = φ (N + 1) := hu_inj (hboth.1.trans hboth.2.symm)
    have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
    omega
  rcases hne_pair with hne | hne
  · have hdist : |u (φ N) - t₀| < δ := by simpa [Real.dist_eq] using hN N le_rfl
    have hp := hsign (u (φ N)) hdist hne
    rw [hu_zero, mul_zero] at hp
    exact lt_irrefl 0 hp
  · have hdist : |u (φ (N + 1)) - t₀| < δ := by
      simpa [Real.dist_eq] using hN (N + 1) (Nat.le_succ N)
    have hp := hsign (u (φ (N + 1))) hdist hne
    rw [hu_zero, mul_zero] at hp
    exact lt_irrefl 0 hp

/-- On a closed interval `[u, v]` containing no zeros of a continuous function `f`, `f u` and `f v`
have the same strict sign (`0 < f u ↔ 0 < f v`). -/
private theorem same_sign_of_no_zero {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hno : ∀ t ∈ Set.Icc u v, f t ≠ 0) :
    0 < f u ↔ 0 < f v := by
  constructor
  · intro hu
    by_contra hv
    push Not at hv
    have hv' : f v < 0 := lt_of_le_of_ne hv (hno v ⟨huv, le_rfl⟩)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' huv hcont ⟨hv'.le, hu.le⟩
    exact hno t ht hft
  · intro hv
    by_contra hu
    push Not at hu
    have hu' : f u < 0 := lt_of_le_of_ne hu (hno u ⟨le_rfl, huv⟩)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc huv hcont ⟨hu'.le, hv.le⟩
    exact hno t ht hft

/-- **Exact 1D regular-value Brouwer degree formula.**
For any differentiable function `f : ℝ → ℝ` on `[a, b]` (`a < b`) with `f a ≠ 0`, `f b ≠ 0`, and
nonzero derivative at every zero in `[a, b]`, the signed count of zeros equals
`(if 0 < f b then 1 else 0) - (if 0 < f a then 1 else 0)`. -/
theorem signedCount_eq_of_endpoints {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (ha : f a ≠ 0) (hb : f b ≠ 0)
    (hreg : ∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ t, t ∈ Z ↔ t ∈ Set.Icc a b ∧ f t = 0) :
    (∑ t ∈ Z, (if 0 < f' t then (1 : ℤ) else -1)) =
      (if 0 < f b then (1 : ℤ) else 0) - (if 0 < f a then (1 : ℤ) else 0) := by
  -- Strong induction on `n = Z.card`
  suffices ∀ n : ℕ, ∀ (a b : ℝ), a < b →
      (∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) →
      f a ≠ 0 → f b ≠ 0 →
      (∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0) →
      ∀ Z : Finset ℝ, Z.card = n → (∀ t, t ∈ Z ↔ t ∈ Set.Icc a b ∧ f t = 0) →
      (∑ t ∈ Z, (if 0 < f' t then (1 : ℤ) else -1)) =
        (if 0 < f b then (1 : ℤ) else 0) - (if 0 < f a then (1 : ℤ) else 0) by
    exact this Z.card a b hab hderiv ha hb hreg Z rfl hZ
  intro n
  induction n with
  | zero =>
      intro a b hab hderiv ha hb hreg Z hcard hZ
      have hZempty : Z = ∅ := Finset.card_eq_zero.mp hcard
      subst hZempty
      have hno : ∀ t ∈ Set.Icc a b, f t ≠ 0 := by
        intro t ht hft
        have := (hZ t).mpr ⟨ht, hft⟩
        simp at this
      have hcont : ContinuousOn f (Set.Icc a b) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      have hsame := same_sign_of_no_zero hab.le hcont hno
      simp only [Finset.sum_empty]
      by_cases hfa : 0 < f a
      · simp [hfa, hsame.mp hfa]
      · simp [hfa, mt hsame.mpr hfa]
  | succ k ih =>
      intro a b hab hderiv ha hb hreg Z hcard hZ
      have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
      set t₀ := Z.min' hZne
      have ht₀_mem : t₀ ∈ Z := Finset.min'_mem Z hZne
      obtain ⟨ht₀_Icc, hft₀⟩ := (hZ t₀).mp ht₀_mem
      have ha_lt : a < t₀ := lt_of_le_of_ne ht₀_Icc.1 (by rintro rfl; exact ha hft₀)
      have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_Icc.2 (by rintro rfl; exact hb hft₀)
      have hd_ne : f' t₀ ≠ 0 := hreg t₀ ht₀_Icc hft₀
      obtain ⟨δ, hδ, hsign⟩ := sign_near_regular_zero (hderiv t₀ ht₀_Icc) hft₀ hd_ne
      -- Pick a point `l ∈ (a, t₀)` within `δ` of `t₀` to compare `f a` with `f' t₀`
      set l : ℝ := max ((a + t₀) / 2) (t₀ - δ / 2)
      have ha_lt_l : a < l := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hl_lt_t₀ : l < t₀ := max_lt (by linarith) (by linarith)
      have hl_dist : |l - t₀| < δ := by
        rw [abs_lt]
        constructor
        · have : t₀ - δ / 2 ≤ l := le_max_right _ _
          linarith
        · linarith
      have hno_al : ∀ t ∈ Set.Icc a l, f t ≠ 0 := by
        intro t ht hft
        have ht_in_Z : t ∈ Z := (hZ t).mpr ⟨⟨ht.1, ht.2.trans (hl_lt_t₀.le.trans ht₀_Icc.2)⟩, hft⟩
        have hle : t₀ ≤ t := Finset.min'_le Z t ht_in_Z
        linarith [ht.2]
      have hcont_al : ContinuousOn f (Set.Icc a l) := fun t ht =>
        (hderiv t ⟨ht.1, ht.2.trans (hl_lt_t₀.le.trans ht₀_Icc.2)⟩).continuousAt.continuousWithinAt
      have hsame_al : 0 < f a ↔ 0 < f l := same_sign_of_no_zero ha_lt_l.le hcont_al hno_al
      have hsign_l : 0 < (l - t₀) * f' t₀ * f l := hsign l hl_dist hl_lt_t₀.ne
      -- Pick a point `c ∈ (t₀, b)` within `δ` of `t₀` so `(t₀, c]` has no zeros
      set c : ℝ := min ((t₀ + b) / 2) (t₀ + δ / 2)
      have ht₀_lt_c : t₀ < c := lt_min (by linarith) (by linarith)
      have hc_lt_b : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hc_dist : |c - t₀| < δ := by
        rw [abs_lt]
        constructor
        · linarith
        · have : c ≤ t₀ + δ / 2 := min_le_right _ _
          linarith
      have hsign_c : 0 < (c - t₀) * f' t₀ * f c := hsign c hc_dist ht₀_lt_c.ne'
      have hfc_ne : f c ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsign_c; exact lt_irrefl 0 hsign_c
      -- No zeros in `(t₀, c]`
      have hno_t₀c : ∀ t, t₀ < t → t ≤ c → f t ≠ 0 := by
        intro t ht1 ht2 hft
        have hdist : |t - t₀| < δ := by
          rw [abs_lt]
          have : c ≤ t₀ + δ / 2 := min_le_right _ _
          constructor <;> linarith
        have hp := hsign t hdist ht1.ne'
        rw [hft, mul_zero] at hp
        exact lt_irrefl 0 hp
      -- The zeros in `[c, b]` are exactly `Z.erase t₀`
      have hZ_cb : ∀ t, t ∈ Z.erase t₀ ↔ t ∈ Set.Icc c b ∧ f t = 0 := by
        intro t
        rw [Finset.mem_erase, hZ t]
        constructor
        · rintro ⟨htne, ⟨ht1, ht2⟩, hft⟩
          have ht_gt : t₀ < t :=
            lt_of_le_of_ne (Finset.min'_le Z t ((hZ t).mpr ⟨⟨ht1, ht2⟩, hft⟩)) htne.symm
          have hc_le : c ≤ t := by
            by_contra hlt
            push Not at hlt
            exact hno_t₀c t ht_gt hlt.le hft
          exact ⟨⟨hc_le, ht2⟩, hft⟩
        · rintro ⟨⟨ht1, ht2⟩, hft⟩
          refine ⟨by linarith, ⟨ht₀_Icc.1.trans (ht₀_lt_c.le.trans ht1), ht2⟩, hft⟩
      have hcard_cb : (Z.erase t₀).card = k := by
        rw [Finset.card_erase_of_mem ht₀_mem, hcard]; omega
      have hderiv_cb : ∀ t ∈ Set.Icc c b, HasDerivAt f (f' t) t :=
        fun t ht => hderiv t ⟨ht₀_Icc.1.trans (ht₀_lt_c.le.trans ht.1), ht.2⟩
      have hreg_cb : ∀ t ∈ Set.Icc c b, f t = 0 → f' t ≠ 0 :=
        fun t ht => hreg t ⟨ht₀_Icc.1.trans (ht₀_lt_c.le.trans ht.1), ht.2⟩
      have hih := ih c b hc_lt_b hderiv_cb hfc_ne hb hreg_cb (Z.erase t₀) hcard_cb hZ_cb
      rw [← Finset.add_sum_erase _ _ ht₀_mem, hih]
      -- Match signs: `f' t₀ > 0 ↔ f c > 0` and `f' t₀ > 0 ↔ ¬(f a > 0)`
      rcases lt_or_gt_of_ne hd_ne with hdneg | hdpos
      · have hfl_pos : 0 < f l := by nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hl_lt_t₀) hdneg]
        have hfa_pos : 0 < f a := hsame_al.mpr hfl_pos
        have hfc_neg : f c < 0 := by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht₀_lt_c) hdneg]
        have hnot_d : ¬ 0 < f' t₀ := not_lt.mpr hdneg.le
        have hnot_c : ¬ 0 < f c := not_lt.mpr hfc_neg.le
        simp only [hnot_d, hnot_c, hfa_pos, ↓reduceIte]
        ring
      · have hfl_neg : f l < 0 := by nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hl_lt_t₀) hdpos]
        have hfa_not : ¬ 0 < f a := fun h => not_lt.mpr hfl_neg.le (hsame_al.mp h)
        have hfc_pos : 0 < f c := by nlinarith [mul_pos (sub_pos.mpr ht₀_lt_c) hdpos]
        simp only [hdpos, hfc_pos, hfa_not, ↓reduceIte]
        ring

/-- **Unconditional 1D dissipative Brouwer degree = `-1`.**
If `f` is differentiable on `[a, b]` (`a < b`), satisfies the dissipative boundary condition
`0 < f a` and `f b < 0`, and has nonzero derivative at every zero in `[a, b]`, then the signed
count of zeros in `[a, b]` is `-1`. -/
theorem dissipative_signedCount_eq_neg_one {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (ha : 0 < f a) (hb : f b < 0)
    (hreg : ∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ t, t ∈ Z ↔ t ∈ Set.Icc a b ∧ f t = 0) :
    (∑ t ∈ Z, (if 0 < f' t then (1 : ℤ) else -1)) = -1 := by
  rw [signedCount_eq_of_endpoints hab hderiv ha.ne' hb.ne hreg Z hZ]
  have hnb : ¬ 0 < f b := not_lt.mpr hb.le
  simp [ha, hnb]

/-- **Unconditional 1D dissipative odd parity.**
Under the dissipative boundary condition `0 < f a` and `f b < 0` and regularity at zeros, the
number of zeros of `f` in `[a, b]` is unconditionally odd (and hence at least `1`). -/
theorem dissipative_card_zeros_odd {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (ha : 0 < f a) (hb : f b < 0)
    (hreg : ∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ t, t ∈ Z ↔ t ∈ Set.Icc a b ∧ f t = 0) :
    Odd Z.card := by
  have hdeg := dissipative_signedCount_eq_neg_one hab hderiv ha hb hreg Z hZ
  -- Split `Z` into positive-derivative and negative-derivative zeros
  set P := Z.filter (fun t => 0 < f' t)
  set N := Z.filter (fun t => ¬ 0 < f' t)
  have hsum : (∑ t ∈ Z, (if 0 < f' t then (1 : ℤ) else -1)) = (P.card : ℤ) - (N.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun t => 0 < f' t)]
    have hP : (∑ t ∈ P, (if 0 < f' t then (1 : ℤ) else -1)) = (P.card : ℤ) := by
      have : (∑ t ∈ P, (if 0 < f' t then (1 : ℤ) else -1)) = ∑ _t ∈ P, (1 : ℤ) :=
        Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN : (∑ t ∈ N, (if 0 < f' t then (1 : ℤ) else -1)) = -(N.card : ℤ) := by
      have : (∑ t ∈ N, (if 0 < f' t then (1 : ℤ) else -1)) = ∑ _t ∈ N, (-1 : ℤ) :=
        Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    dsimp [P, N] at hP hN ⊢
    linarith [hP, hN]
  have hcard : Z.card = P.card + N.card := (Finset.card_filter_add_card_filter_not _).symm
  have hdiff : (P.card : ℤ) - (N.card : ℤ) = -1 := by linarith
  refine ⟨P.card, ?_⟩
  omega

/-- **Unconditional 1D dissipative multistationarity from a single positive-derivative zero.**
If `f` is dissipative and regular on `[a, b]` and has at least one zero with `f' t₀ > 0`, then
`f` has at least **3** distinct zeros in `[a, b]`. -/
theorem dissipative_three_zeros_of_pos_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (ha : 0 < f a) (hb : f b < 0)
    (hreg : ∀ t ∈ Set.Icc a b, f t = 0 → f' t ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ t, t ∈ Z ↔ t ∈ Set.Icc a b ∧ f t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Z) (hpos : 0 < f' t₀) :
    3 ≤ Z.card := by
  have hdeg := dissipative_signedCount_eq_neg_one hab hderiv ha hb hreg Z hZ
  set P := Z.filter (fun t => 0 < f' t)
  set N := Z.filter (fun t => ¬ 0 < f' t)
  have hP_pos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hpos⟩⟩
  have hsum : (∑ t ∈ Z, (if 0 < f' t then (1 : ℤ) else -1)) = (P.card : ℤ) - (N.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun t => 0 < f' t)]
    have hP : (∑ t ∈ P, (if 0 < f' t then (1 : ℤ) else -1)) = (P.card : ℤ) := by
      have : (∑ t ∈ P, (if 0 < f' t then (1 : ℤ) else -1)) = ∑ _t ∈ P, (1 : ℤ) :=
        Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN : (∑ t ∈ N, (if 0 < f' t then (1 : ℤ) else -1)) = -(N.card : ℤ) := by
      have : (∑ t ∈ N, (if 0 < f' t then (1 : ℤ) else -1)) = ∑ _t ∈ N, (-1 : ℤ) :=
        Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    dsimp [P, N] at hP hN ⊢
    linarith [hP, hN]
  have hcard : Z.card = P.card + N.card := (Finset.card_filter_add_card_filter_not _).symm
  omega

/-- **Homotopy invariance of 1D dissipative degree (even across singular slices).**
Any two regular dissipative functions `f₀, f₁` on `[a, b]` have the same signed zero count `-1`,
with no assumption that intermediate slices along a homotopy are regular. -/
theorem dissipative_degree_homotopy_invariant {f₀ f₀' f₁ f₁' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv₀ : ∀ t ∈ Set.Icc a b, HasDerivAt f₀ (f₀' t) t)
    (ha₀ : 0 < f₀ a) (hb₀ : f₀ b < 0)
    (hreg₀ : ∀ t ∈ Set.Icc a b, f₀ t = 0 → f₀' t ≠ 0)
    (Z₀ : Finset ℝ) (hZ₀ : ∀ t, t ∈ Z₀ ↔ t ∈ Set.Icc a b ∧ f₀ t = 0)
    (hderiv₁ : ∀ t ∈ Set.Icc a b, HasDerivAt f₁ (f₁' t) t)
    (ha₁ : 0 < f₁ a) (hb₁ : f₁ b < 0)
    (hreg₁ : ∀ t ∈ Set.Icc a b, f₁ t = 0 → f₁' t ≠ 0)
    (Z₁ : Finset ℝ) (hZ₁ : ∀ t, t ∈ Z₁ ↔ t ∈ Set.Icc a b ∧ f₁ t = 0) :
    (∑ t ∈ Z₀, (if 0 < f₀' t then (1 : ℤ) else -1)) =
      (∑ t ∈ Z₁, (if 0 < f₁' t then (1 : ℤ) else -1)) := by
  rw [dissipative_signedCount_eq_neg_one hab hderiv₀ ha₀ hb₀ hreg₀ Z₀ hZ₀,
    dissipative_signedCount_eq_neg_one hab hderiv₁ ha₁ hb₁ hreg₁ Z₁ hZ₁]

end Degree1D

/-! ## Application to rank-one chemical reaction networks -/

namespace Network

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **Unconditional total degree = `-1` for compact boundary-free rank-one CRNs.**
For a rank-one network `N` with compact positive compatibility class (`hP`, `hQ`) and no boundary
steady states (`hbd`), if every steady state on the class is nondegenerate (`deriv ≠ 0`), then the
set of positive steady states on the class is finite and its signed degree is unconditionally `-1`
(no `classDegree` hypothesis needed). -/
theorem rankOne_dissipative_degree_eq_neg_one
    (N : Network S) (κ : RateConstants N) {x₀ v : Concentration S}
    (hspan : N.stoichSubspace = Submodule.span ℝ {v})
    (hP : (Finset.univ.filter fun s => 0 < v s).Nonempty)
    (hQ : (Finset.univ.filter fun s => v s < 0).Nonempty)
    (hx : x₀.Positive)
    (hbd : ∀ x, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState κ x)
    {i₀ : S} (hi₀ : v i₀ ≠ 0)
    (hreg : ∀ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ),
      N.lineField κ x₀ v i₀ t = 0 → deriv (N.lineField κ x₀ v i₀) t ≠ 0) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ) ∧
        N.lineField κ x₀ v i₀ t = 0) ∧
      (∑ t ∈ Z, (if 0 < deriv (N.lineField κ x₀ v i₀) t then (1 : ℤ) else -1)) = -1 ∧
      Odd Z.card := by
  have hab : lineLeft x₀ v hP < lineRight x₀ v hQ :=
    (lineLeft_neg hP hx).trans (lineRight_pos hQ hx)
  have hl : 0 < N.lineField κ x₀ v i₀ (lineLeft x₀ v hP) :=
    N.rankOne_lineField_left_pos κ hspan hP hx hbd hi₀
  have hr : N.lineField κ x₀ v i₀ (lineRight x₀ v hQ) < 0 :=
    N.rankOne_lineField_right_neg κ hspan hQ hx hbd hi₀
  have hderiv : ∀ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ),
      HasDerivAt (N.lineField κ x₀ v i₀) (deriv (N.lineField κ x₀ v i₀) t) t := by
    intro t _
    exact (N.lineField_differentiable κ x₀ v i₀ t).hasDerivAt
  have hfin := Degree1D.regular_zeros_finite hderiv hreg
  refine ⟨hfin.toFinset, fun t => by simp, ?_, ?_⟩
  · exact Degree1D.dissipative_signedCount_eq_neg_one hab hderiv hl hr hreg
      hfin.toFinset (fun t => by simp)
  · exact Degree1D.dissipative_card_zeros_odd hab hderiv hl hr hreg
      hfin.toFinset (fun t => by simp)

/-- **Unconditional odd parity for compact boundary-free rank-one CRNs.** -/
theorem rankOne_dissipative_card_odd
    (N : Network S) (κ : RateConstants N) {x₀ v : Concentration S}
    (hspan : N.stoichSubspace = Submodule.span ℝ {v})
    (hP : (Finset.univ.filter fun s => 0 < v s).Nonempty)
    (hQ : (Finset.univ.filter fun s => v s < 0).Nonempty)
    (hx : x₀.Positive)
    (hbd : ∀ x, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState κ x)
    {i₀ : S} (hi₀ : v i₀ ≠ 0)
    (hreg : ∀ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ),
      N.lineField κ x₀ v i₀ t = 0 → deriv (N.lineField κ x₀ v i₀) t ≠ 0) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ) ∧
        N.lineField κ x₀ v i₀ t = 0) ∧
      Odd Z.card := by
  obtain ⟨Z, hZ, _, hodd⟩ :=
    N.rankOne_dissipative_degree_eq_neg_one κ hspan hP hQ hx hbd hi₀ hreg
  exact ⟨Z, hZ, hodd⟩

/-- **Unconditional three-steady-state multistationarity for compact boundary-free rank-one CRNs.**
If a nondegenerate compact boundary-free rank-one CRN has at least one steady state `t₀` on the
compatibility class with positive reduced derivative `deriv (lineField ...) t₀ > 0`, then the
class has at least three distinct steady states. -/
theorem rankOne_dissipative_three_steadyStates_of_pos_deriv
    (N : Network S) (κ : RateConstants N) {x₀ v : Concentration S}
    (hspan : N.stoichSubspace = Submodule.span ℝ {v})
    (hP : (Finset.univ.filter fun s => 0 < v s).Nonempty)
    (hQ : (Finset.univ.filter fun s => v s < 0).Nonempty)
    (hx : x₀.Positive)
    (hbd : ∀ x, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState κ x)
    {i₀ : S} (hi₀ : v i₀ ≠ 0)
    (hreg : ∀ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ),
      N.lineField κ x₀ v i₀ t = 0 → deriv (N.lineField κ x₀ v i₀) t ≠ 0)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ))
    (ht₀_zero : N.lineField κ x₀ v i₀ t₀ = 0)
    (ht₀_pos : 0 < deriv (N.lineField κ x₀ v i₀) t₀) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ) ∧
        N.lineField κ x₀ v i₀ t = 0) ∧
      3 ≤ Z.card := by
  have hab : lineLeft x₀ v hP < lineRight x₀ v hQ :=
    (lineLeft_neg hP hx).trans (lineRight_pos hQ hx)
  have hl : 0 < N.lineField κ x₀ v i₀ (lineLeft x₀ v hP) :=
    N.rankOne_lineField_left_pos κ hspan hP hx hbd hi₀
  have hr : N.lineField κ x₀ v i₀ (lineRight x₀ v hQ) < 0 :=
    N.rankOne_lineField_right_neg κ hspan hQ hx hbd hi₀
  have hderiv : ∀ t ∈ Set.Icc (lineLeft x₀ v hP) (lineRight x₀ v hQ),
      HasDerivAt (N.lineField κ x₀ v i₀) (deriv (N.lineField κ x₀ v i₀) t) t := by
    intro t _
    exact (N.lineField_differentiable κ x₀ v i₀ t).hasDerivAt
  have hfin := Degree1D.regular_zeros_finite hderiv hreg
  have ht₀_in : t₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨ht₀_mem, ht₀_zero⟩
  refine ⟨hfin.toFinset, fun t => by simp, ?_⟩
  exact Degree1D.dissipative_three_zeros_of_pos_deriv hab hderiv hl hr hreg
    hfin.toFinset (fun t => by simp) ht₀_in ht₀_pos

end Network

end CRNT
