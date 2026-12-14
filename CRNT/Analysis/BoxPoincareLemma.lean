import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Box Poincaré Lemma (Zero-Integral Smooth Functions Are Divergences)

This module proves the elementary inductive Poincaré lemma on open cubes `(-r, r)^n` used in
Heinz's (1959) analytic proof of Brouwer degree bump-independence:

* `CRNT.AnalyticDegree.box_poincare_lemma`: for every `n : ℕ`, `r > 0`, and smooth function
  `ψ : (Fin n → ℝ) → ℝ` vanishing outside `Metric.ball 0 r` (equivalently `‖x‖ ≥ r → ψ x = 0`)
  with `∫ x, ψ x = 0`, there exists a smooth vector field `v : (Fin n → ℝ) → (Fin n → ℝ)`
  vanishing outside `Metric.ball 0 r` (`‖x‖ ≥ r → v x = 0`) such that
  `∑ i : Fin n, fderiv ℝ (fun y => v y i) x (Pi.single i 1) = ψ x` for every `x`.

The proof proceeds by elementary induction on `n` using a 1D normalized smooth bump function,
`ContDiff.parametric_integral`, and the Fundamental Theorem of Calculus. No cohomology or
differential-form machinery is needed, and there are no `sorry`s or custom axioms.
-/

open scoped BigOperators ContDiff Topology Interval
open Set Filter MeasureTheory

namespace CRNT
namespace AnalyticDegree

section Helpers

/-- Non-dependent `Fin.cons` on real vectors. -/
def finCons {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) t x'

@[simp] lemma finCons_zero {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) : finCons t x' 0 = t := rfl
@[simp] lemma finCons_succ {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) (j : Fin n) :
    finCons t x' j.succ = x' j := rfl
@[simp] lemma finCons_self_tail {n : ℕ} (x : Fin (n + 1) → ℝ) :
    finCons (x 0) (Fin.tail x) = x :=
  Fin.cons_self_tail x

/-- On `Fin (n + 1) → ℝ`, `‖x‖ = max ‖x 0‖ ‖Fin.tail x‖`. -/
lemma pi_norm_cons_ge_head {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) :
    |t| ≤ ‖finCons t x'‖ := by
  have h := norm_le_pi_norm (finCons t x') (0 : Fin (n + 1))
  simpa [Real.norm_eq_abs] using h

lemma pi_norm_cons_ge_tail {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) :
    ‖x'‖ ≤ ‖finCons t x'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h := norm_le_pi_norm (finCons t x') i.succ
  simpa using h

lemma pi_norm_cons_le_max {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) :
    ‖finCons t x'‖ ≤ max |t| ‖x'‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg t) (le_max_left _ _))]
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [Real.norm_eq_abs]
  · intro j
    simpa using (norm_le_pi_norm x' j).trans (le_max_right |t| ‖x'‖)

lemma pi_norm_ge_iff_head_or_tail {n : ℕ} {r : ℝ} (x : Fin (n + 1) → ℝ) :
    r ≤ ‖x‖ ↔ r ≤ |x 0| ∨ r ≤ ‖Fin.tail x‖ := by
  constructor
  · intro hr
    have hle : ‖x‖ ≤ max |x 0| ‖Fin.tail x‖ := by
      simpa [finCons_self_tail] using pi_norm_cons_le_max (x 0) (Fin.tail x)
    exact le_max_iff.mp (hr.trans hle)
  · rintro (h0 | ht)
    · exact h0.trans (by simpa [finCons_self_tail] using pi_norm_cons_ge_head (x 0) (Fin.tail x))
    · exact ht.trans (by simpa [finCons_self_tail] using pi_norm_cons_ge_tail (x 0) (Fin.tail x))

/-- The continuous linear equivalence `(t, x') ↦ finCons t x'`. -/
noncomputable def consCLE (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => finCons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      map_add' := fun p q => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c p => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      left_inv := fun p => by
        ext <;> simp [Fin.tail]
      right_inv := fun x => finCons_self_tail x }

lemma consCLE_apply {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) :
    consCLE n (t, x') = finCons t x' := rfl

lemma consCLE_symm_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (consCLE n).symm x = (x 0, Fin.tail x) := rfl

/-- Fubini's theorem splitting `Fin (n + 1) → ℝ` into `ℝ × (Fin n → ℝ)` via `finCons`. -/
lemma integral_fin_succ_eq_iterated {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f volume) :
    (∫ x : Fin (n + 1) → ℝ, f x) = ∫ x' : Fin n → ℝ, ∫ t : ℝ, f (finCons t x') := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = finCons p.1 p.2 := by
    intro p
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [e]
  have h1 : (∫ x : Fin (n + 1) → ℝ, f x) =
      ∫ p : ℝ × (Fin n → ℝ), f (finCons p.1 p.2) ∂(volume.prod volume) := by
    rw [← hmp_symm.integral_comp']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [he_symm p]
  rw [h1]
  have hf_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => f (finCons p.1 p.2))
      (volume.prod volume) := by
    have hcomp : Integrable (f ∘ e.symm) (volume.prod volume) :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [he_symm p]
  rw [MeasureTheory.integral_prod_symm _ hf_prod]

/-- Existence of a smooth compactly supported 1D bump function `η : ℝ → ℝ` with `∫ η = 1`
and `|t| ≥ r → η t = 0`. -/
lemma exists_smooth_unit_bump_1d {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t : ℝ, r ≤ |t| → η t = 0) ∧ (∫ t : ℝ, η t = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, b.integral_normed⟩
  intro t ht
  by_contra hne
  have hmem : t ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  exact (not_lt.mpr ht) hmem

/-- Integral of a function supported in `(-r, r)` over `ℝ` equals the interval integral over `-r..r`. -/
lemma integral_eq_intervalIntegral_of_support {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, r ≤ |t| → g t = 0) :
    (∫ t : ℝ, g t) = ∫ t in (-r)..r, g t := by
  rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro t ht
  apply hsupp
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h1 | h2
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- Change-of-variables identity for an antiderivative:
`∫ t in a..b, g t = (b - a) * ∫ s in (0:ℝ)..1, g (a + s * (b - a))`. -/
lemma intervalIntegral_eq_mul_unit_integral (g : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, g t) = (b - a) * ∫ s in (0 : ℝ)..1, g (a + s * (b - a)) := by
  by_cases hba : b - a = 0
  · have hab : a = b := by linarith
    rw [hab, intervalIntegral.integral_same, sub_self, zero_mul]
  · have h := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
      (c := b - a) hba a
    simp only [mul_zero, mul_one, zero_add] at h
    have hfun : (fun s : ℝ => g ((b - a) * s + a)) = fun s : ℝ => g (a + s * (b - a)) := by
      funext s; ring_nf
    rw [hfun] at h
    have heq : b - a + a = b := by ring
    rw [heq] at h
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hba, one_mul]

/-- Smoothness of the parametric antiderivative `(x₀, x') ↦ ∫ t in a..x₀, g t x'`
for a smooth function `g : ℝ → E → ℝ`. -/
lemma contDiff_parametric_antideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => ∫ t in a..p.1, g t p.2) := by
  have hrewrite : (fun p : ℝ × E => ∫ t in a..p.1, g t p.2) =
      fun p : ℝ × E => (p.1 - a) * ∫ s in Set.Ioc (0 : ℝ) 1, g (a + s * (p.1 - a)) p.2 := by
    funext p
    rw [intervalIntegral_eq_mul_unit_integral, intervalIntegral.integral_of_le zero_le_one]
  rw [hrewrite]
  refine (contDiff_fst.sub contDiff_const).mul ?_
  have hinner : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × E) (s : ℝ) =>
      g (a + s * (p.1 - a)) p.2) := by
    have hmap : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ => (a + q.2 * (q.1.1 - a), q.1.2)) :=
      (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_fst)
    exact hg.comp hmap
  exact hinner.parametric_integral (k := Set.Icc (0 : ℝ) 1) isCompact_Icc Set.Ioc_subset_Icc_self
    (by simp)

end Helpers

/-- **Box Poincaré Lemma**: every smooth function `ψ : (Fin n → ℝ) → ℝ` vanishing for `‖x‖ ≥ r`
(`r > 0`) with `∫ x, ψ x = 0` is the divergence of a smooth vector field `v : (Fin n → ℝ) → (Fin n → ℝ)`
vanishing for `‖x‖ ≥ r`. -/
theorem box_poincare_lemma : ∀ (n : ℕ) {r : ℝ} (_hr : 0 < r)
    {ψ : (Fin n → ℝ) → ℝ} (_hψ : ContDiff ℝ ∞ ψ)
    (_hsupp : ∀ x : Fin n → ℝ, r ≤ ‖x‖ → ψ x = 0)
    (_hint : ∫ x : Fin n → ℝ, ψ x = 0),
    ∃ v : (Fin n → ℝ) → (Fin n → ℝ),
      ContDiff ℝ ∞ v ∧
      (∀ x : Fin n → ℝ, r ≤ ‖x‖ → v x = 0) ∧
      ∀ x : Fin n → ℝ, ∑ i : Fin n, fderiv ℝ (fun y => v y i) x (Pi.single i 1) = ψ x := by
  intro n
  induction n with
  | zero =>
    intro r _ ψ _ _ hint
    refine ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun x => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac x := by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) x
    have hval : (∫ y : Fin 0 → ℝ, ψ y) = ψ x := by
      rw [hvol, integral_dirac]
    linarith
  | succ n ih =>
    intro r hr ψ hψ hsupp hint
    -- Step 1: 1D unit smooth bump supported in `(-r, r)`
    obtain ⟨η, hη_smooth, hη_supp, hη_int⟩ := exists_smooth_unit_bump_1d hr
    -- Step 2: integrated slice `ψ̄(x') = ∫ t, ψ (finCons t x')`
    let ψbar : (Fin n → ℝ) → ℝ := fun x' => ∫ t : ℝ, ψ (finCons t x')
    have hψbar_eq_Ioc : ψbar = fun x' => ∫ t in Set.Ioc (-r) r, ψ (finCons t x') := by
      funext x'
      change (∫ t : ℝ, ψ (finCons t x')) = _
      rw [integral_eq_intervalIntegral_of_support hr, intervalIntegral.integral_of_le (by linarith)]
      intro t ht
      exact hsupp (finCons t x') (ht.trans (pi_norm_cons_ge_head t x'))
    have hψ_cons_smooth : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => ψ (finCons p.2 p.1)) := by
      have hswap : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (consCLE n) (p.2, p.1)) :=
        (consCLE n).contDiff.comp (contDiff_snd.prodMk contDiff_fst)
      have hfun : (fun p : (Fin n → ℝ) × ℝ => ψ (finCons p.2 p.1)) =
          fun p => ψ ((consCLE n) (p.2, p.1)) := by
        funext p; rw [consCLE_apply]
      rw [hfun]
      exact hψ.comp hswap
    have hψbar_smooth : ContDiff ℝ ∞ ψbar := by
      rw [hψbar_eq_Ioc]
      exact hψ_cons_smooth.parametric_integral (k := Set.Icc (-r) r) isCompact_Icc
        Set.Ioc_subset_Icc_self (by simp)
    have hψbar_supp : ∀ x' : Fin n → ℝ, r ≤ ‖x'‖ → ψbar x' = 0 := by
      intro x' hx'
      change (∫ t : ℝ, ψ (finCons t x')) = 0
      have h0 : ∀ t : ℝ, ψ (finCons t x') = 0 := fun t =>
        hsupp (finCons t x') (hx'.trans (pi_norm_cons_ge_tail t x'))
      simp [h0]
    have hψ_int : Integrable ψ volume := by
      refine hψ.continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin (n + 1) → ℝ) r) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hx (hsupp x (le_of_not_ge hgt))
    have hψbar_int : ∫ x' : Fin n → ℝ, ψbar x' = 0 := by
      change (∫ x' : Fin n → ℝ, ∫ t : ℝ, ψ (finCons t x')) = 0
      rw [← integral_fin_succ_eq_iterated hψ_int, hint]
    -- Step 3: apply IH to `ψbar`
    obtain ⟨w, hw_smooth, hw_supp, hw_div⟩ := ih hr hψbar_smooth hψbar_supp hψbar_int
    -- Step 4: construct `v : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ)`
    let g : ℝ → (Fin n → ℝ) → ℝ := fun t x' => ψ (finCons t x') - η t * ψbar x'
    let v0 : (Fin (n + 1) → ℝ) → ℝ := fun x => ∫ t in (-r)..(x 0), g t (Fin.tail x)
    let v : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x =>
      finCons (v0 x) (fun j : Fin n => η (x 0) * w (Fin.tail x) j)
    -- Step 5: verify `v` is `C^∞`
    have hg_smooth : ContDiff ℝ ∞ (Function.uncurry g) := by
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => ψ (finCons p.1 p.2)) := by
        have hfun : (fun p : ℝ × (Fin n → ℝ) => ψ (finCons p.1 p.2)) =
            fun p => ψ ((consCLE n) p) := by
          funext p; rw [consCLE_apply]
        rw [hfun]
        exact hψ.comp (consCLE n).contDiff
      exact h1.sub ((hη_smooth.comp contDiff_fst).mul (hψbar_smooth.comp contDiff_snd))
    have hv0_smooth : ContDiff ℝ ∞ v0 := by
      have hpa := contDiff_parametric_antideriv hg_smooth (-r)
      have hfun : v0 = fun x => (fun p : ℝ × (Fin n → ℝ) => ∫ t in (-r)..p.1, g t p.2)
          ((consCLE n).symm x) := by
        funext x; simp [v0, consCLE_symm_apply]
      rw [hfun]
      exact hpa.comp (consCLE n).symm.contDiff
    have htail_smooth : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ => Fin.tail x) := by
      change ContDiff ℝ ∞ (Prod.snd ∘ (consCLE n).symm)
      exact contDiff_snd.comp (consCLE n).symm.contDiff
    have hv_smooth : ContDiff ℝ ∞ v := by
      rw [contDiff_pi]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [v] using hv0_smooth
      · intro j
        have hhead : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ => x 0) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).contDiff
        have hwj : ContDiff ℝ ∞ (fun x' : Fin n → ℝ => w x' j) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp hw_smooth
        simpa [v] using (hη_smooth.comp hhead).mul (hwj.comp htail_smooth)
    -- Step 6: verify support of `v`
    have hv_supp : ∀ x : Fin (n + 1) → ℝ, r ≤ ‖x‖ → v x = 0 := by
      intro x hx
      ext i
      rw [pi_norm_ge_iff_head_or_tail] at hx
      refine Fin.cases ?_ ?_ i
      · simp only [v, finCons_zero, Pi.zero_apply, v0]
        rcases hx with h0 | ht
        · -- Either `x 0 ≤ -r` or `r ≤ x 0`
          rcases le_total (x 0) 0 with hneg | hpos
          · have hx0_le : x 0 ≤ -r := by rw [abs_of_nonpos hneg] at h0; linarith
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
              intervalIntegral.integral_zero]
            have ht_le : t ≤ -r := by
              rw [Set.uIcc_of_ge hx0_le] at ht
              exact ht.2
            have habs : r ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
            simp only [g, hsupp (finCons t (Fin.tail x)) (habs.trans (pi_norm_cons_ge_head _ _)),
              hη_supp t habs, zero_mul, sub_zero]
          · have hx0_ge : r ≤ x 0 := by rw [abs_of_nonneg hpos] at h0; linarith
            have hg_cont : Continuous (fun t : ℝ => g t (Fin.tail x)) := by
              change Continuous (Function.uncurry g ∘ fun t : ℝ => (t, Fin.tail x))
              exact hg_smooth.continuous.comp (continuous_id.prodMk continuous_const)
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable (-r) r) (hg_cont.intervalIntegrable r (x 0))]
            have hpart2 : (∫ t in r..(x 0), g t (Fin.tail x)) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
                intervalIntegral.integral_zero]
              rw [Set.uIcc_of_le hx0_ge] at ht
              have habs : r ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
              simp only [g, hsupp (finCons t (Fin.tail x)) (habs.trans (pi_norm_cons_ge_head _ _)),
                hη_supp t habs, zero_mul, sub_zero]
            have hpart1 : (∫ t in (-r)..r, g t (Fin.tail x)) = 0 := by
              have h1 : IntervalIntegrable (fun t => ψ (finCons t (Fin.tail x))) volume (-r) r :=
                (hψ.continuous.comp ((consCLE n).continuous.comp
                  (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
              have h2 : IntervalIntegrable (fun t => η t * ψbar (Fin.tail x)) volume (-r) r :=
                (hη_smooth.continuous.mul continuous_const).intervalIntegrable _ _
              rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const]
              rw [← integral_eq_intervalIntegral_of_support hr (fun t ht =>
                hsupp (finCons t (Fin.tail x)) (ht.trans (pi_norm_cons_ge_head _ _)))]
              rw [← integral_eq_intervalIntegral_of_support hr hη_supp, hη_int, one_mul]
              exact sub_self _
            rw [hpart1, hpart2, add_zero]
        · -- `‖Fin.tail x‖ ≥ r`: integrand is identically zero
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t _ => ?_),
            intervalIntegral.integral_zero]
          simp only [g, hsupp (finCons t (Fin.tail x)) (ht.trans (pi_norm_cons_ge_tail _ _)),
            hψbar_supp (Fin.tail x) ht, mul_zero, sub_self]
      · intro j
        simp only [v, finCons_succ, Pi.zero_apply]
        rcases hx with h0 | ht
        · rw [hη_supp (x 0) h0, zero_mul]
        · rw [hw_supp (Fin.tail x) ht, Pi.zero_apply, mul_zero]
    -- Step 7: compute `div v = ψ`
    refine ⟨v, hv_smooth, hv_supp, fun x => ?_⟩
    rw [Fin.sum_univ_succ]
    -- First term `i = 0`: `∂_0 v_0 = g (x 0) (Fin.tail x)` by FTC
    have hd0 : fderiv ℝ (fun y => v y 0) x (Pi.single (0 : Fin (n + 1)) 1) =
        g (x 0) (Fin.tail x) := by
      have hdiff0 : DifferentiableAt ℝ (fun y => v y 0) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).contDiff.comp hv_smooth).differentiable (by simp) x
      have hcurve : HasDerivAt (fun s : ℝ => x + s • Pi.single (0 : Fin (n + 1)) (1 : ℝ))
          (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin (n + 1)) (1 : ℝ))
          |>.const_add x
      have hzero : x + (0 : ℝ) • Pi.single (0 : Fin (n + 1)) (1 : ℝ) = x := by simp
      have hcomp := (hzero.symm ▸ hdiff0.hasFDerivAt).comp_hasDerivAt 0 hcurve
      have hpath : ∀ s : ℝ, v (x + s • Pi.single (0 : Fin (n + 1)) (1 : ℝ)) 0 =
          ∫ t in (-r)..(x 0 + s), g t (Fin.tail x) := by
        intro s
        simp only [v, finCons_zero, v0]
        have htail_eq : Fin.tail (x + s • (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ)) =
            Fin.tail x := by
          ext j; simp [Fin.tail]
        have hhead_eq : (x + s • (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ)) 0 =
            x 0 + s := by
          simp
        rw [htail_eq, hhead_eq]
      have hftc : HasDerivAt (fun s : ℝ => ∫ t in (-r)..(x 0 + s), g t (Fin.tail x))
          (g (x 0) (Fin.tail x)) 0 := by
        have hg_cont : Continuous (fun t : ℝ => g t (Fin.tail x)) := by
          change Continuous (Function.uncurry g ∘ fun t : ℝ => (t, Fin.tail x))
          exact hg_smooth.continuous.comp (continuous_id.prodMk continuous_const)
        have hbase : HasDerivAt (fun u : ℝ => ∫ t in (-r)..u, g t (Fin.tail x))
            (g (x 0) (Fin.tail x)) (x 0) :=
          intervalIntegral.integral_hasDerivAt_right
            (hg_cont.intervalIntegrable (-r) (x 0))
            (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (x 0)))
            hg_cont.continuousAt
        have hadd : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hx0 : x 0 + (0 : ℝ) = x 0 := add_zero _
        have hcomp_ftc := (hx0.symm ▸ hbase).comp (0 : ℝ) hadd
        simpa [Function.comp_def] using hcomp_ftc
      have hcomp' : HasDerivAt (fun s : ℝ => ∫ t in (-r)..(x 0 + s), g t (Fin.tail x))
          (fderiv ℝ (fun y => v y 0) x (Pi.single (0 : Fin (n + 1)) 1)) 0 := by
        have hcomp_eq := hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => (hpath s).symm)
        rwa [hzero] at hcomp_eq
      exact hcomp'.unique hftc
    -- Remaining terms `i = j.succ`: `∂_{j.succ} (η (x 0) * w (Fin.tail x) j) = η (x 0) * ∂_j w_j`
    have hdsucc : ∀ j : Fin n,
        fderiv ℝ (fun y => v y j.succ) x (Pi.single j.succ 1) =
          η (x 0) * fderiv ℝ (fun y' => w y' j) (Fin.tail x) (Pi.single j 1) := by
      intro j
      have hdiff_v : DifferentiableAt ℝ (fun y => v y j.succ) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j.succ).contDiff.comp hv_smooth).differentiable (by simp) x
      have hdiff_w : DifferentiableAt ℝ (fun y' => w y' j) (Fin.tail x) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp hw_smooth).differentiable (by simp) (Fin.tail x)
      have hcurve1 : HasDerivAt (fun s : ℝ => x + s • Pi.single j.succ (1 : ℝ))
          (Pi.single j.succ (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j.succ (1 : ℝ)) |>.const_add x
      have hcurve2 : HasDerivAt (fun s : ℝ => Fin.tail x + s • Pi.single j (1 : ℝ))
          (Pi.single j (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))
          |>.const_add (Fin.tail x)
      have hzero1 : x + (0 : ℝ) • Pi.single j.succ (1 : ℝ) = x := by simp
      have hzero2 : Fin.tail x + (0 : ℝ) • Pi.single j (1 : ℝ) = Fin.tail x := by simp
      have hcomp1 := (hzero1.symm ▸ hdiff_v.hasFDerivAt).comp_hasDerivAt 0 hcurve1
      have hcomp2 := ((hzero2.symm ▸ hdiff_w.hasFDerivAt).comp_hasDerivAt 0 hcurve2).const_mul (η (x 0))
      have hpath : ∀ s : ℝ, v (x + s • Pi.single j.succ (1 : ℝ)) j.succ =
          η (x 0) * w (Fin.tail x + s • Pi.single j (1 : ℝ)) j := by
        intro s
        simp only [v, finCons_succ]
        congr 1
        · congr 1
          simp
        · congr 1
          ext k
          simp [Fin.tail, Pi.single_apply, Fin.succ_inj]
      have hcomp1' : HasDerivAt (fun s : ℝ => η (x 0) * w (Fin.tail x + s • Pi.single j (1 : ℝ)) j)
          (fderiv ℝ (fun y => v y j.succ) x (Pi.single j.succ 1)) 0 := by
        have h := hcomp1.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => (hpath s).symm)
        rwa [hzero1] at h
      have hcomp2' : HasDerivAt (fun s : ℝ => η (x 0) * w (Fin.tail x + s • Pi.single j (1 : ℝ)) j)
          (η (x 0) * fderiv ℝ (fun y' => w y' j) (Fin.tail x) (Pi.single j 1)) 0 := by
        rwa [hzero2] at hcomp2
      exact hcomp1'.unique hcomp2'
    rw [hd0]
    simp_rw [hdsucc, ← Finset.mul_sum, hw_div (Fin.tail x)]
    simp only [g, finCons_self_tail]
    ring

end AnalyticDegree
end CRNT
