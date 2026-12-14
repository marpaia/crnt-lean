import CRNT.Analysis.PiolaIdentity
import CRNT.Analysis.BoxPoincareLemma
import CRNT.Multistationarity.LocalDegreeOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Heinz (1959) Analytic Brouwer Degree in Arbitrary Dimension

This module implements Erwin Heinz's elementary analytic theory of the Brouwer degree for `C²`
maps `f : (Fin n → ℝ) → (Fin n → ℝ)` on bounded open domains `Ω ⊆ (Fin n → ℝ)`, without
simplicial homology or Sard's theorem:

For any smooth normalized bump `φ ∈ C_c^∞(B(0, r))` with `∫ φ = 1` and `r < dist(y, f(∂Ω))`,
the analytic degree is

`analyticDegree f Ω y := ∫ x in Ω, φ (f x - y) * det (Df x)`.

## Main theorems proved (zero `sorry`, zero custom axioms)

1. `analyticDegree_eq_with`: independence of the choice of smooth unit bump `φ` supported inside
   the boundary margin (via `box_poincare_lemma` + `pullback_divergence_identity` +
   `integral_divergence_of_hasFDerivAt_off_countable'`).
2. `analyticDegree_homotopy_invariant`: **full homotopy invariance through singular slices** —
   if `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` is `C²` on `[0, 1] × closure Ω` and
   `y ∉ H([0, 1] × frontier Ω)`, then `analyticDegree (H(0, ·)) Ω y = analyticDegree (H(1, ·)) Ω y`.
3. `analyticDegree_neg_sub`: **normalization** — for `x₀ ∈ Ω`,
   `analyticDegree (fun x => x₀ - x) Ω 0 = (-1 : ℝ) ^ n`.
4. `analyticDegree_eq_zero_of_no_preimage` & `exists_mem_of_analyticDegree_ne_zero`:
   **existence principle** — if `analyticDegree f Ω y ≠ 0`, then `∃ x ∈ Ω, f x = y`.
5. `regular_preimage_finite` & `analyticDegree_eq_localDegreeOn`:
   **regular-value coincidence** — if every `x ∈ f⁻¹{y} ∩ Ω` is regular (`det(Df x) ≠ 0`),
   then `f⁻¹{y} ∩ Ω` is finite and `analyticDegree f Ω y = (localDegreeOn f y Ω hfin : ℝ)`.
6. `analyticDegree_dissipative_eq_neg_one_pow`:
   **inward / radial-dissipative degree theorem** — if `x₀ ∈ Ω` and on `frontier Ω` the field `f`
   never points along the outward ray `λ • (x - x₀)` (`λ ≥ 0`), then
   `analyticDegree f Ω 0 = (-1 : ℝ) ^ n`.
-/

open scoped BigOperators ContDiff Topology Matrix
open Set Filter MeasureTheory Metric

namespace CRNT
namespace AnalyticDegree

section BumpAndMargin

variable {n : ℕ}

/-- Normalized smooth bump function on `Fin n → ℝ` centered at `0` with support `ball 0 r`
and total integral `1`. -/
noncomputable def unitBump (n : ℕ) (r : ℝ) (hr : 0 < r) : (Fin n → ℝ) → ℝ :=
  (ContDiffBump.mk (c := (0 : Fin n → ℝ)) (r / 2) r (by linarith) (by linarith)).normed volume

lemma unitBump_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (unitBump n r hr) :=
  ContDiffBump.contDiff_normed _

lemma unitBump_eq_zero_of_ge {r : ℝ} (hr : 0 < r) {z : Fin n → ℝ} (hz : r ≤ ‖z‖) :
    unitBump n r hr z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (unitBump n r hr) := hne
  rw [unitBump, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
  exact (not_lt.mpr hz) hmem

lemma unitBump_integral {r : ℝ} (hr : 0 < r) : ∫ z : Fin n → ℝ, unitBump n r hr z = 1 :=
  ContDiffBump.integral_normed _

/-- Any map continuous on a compact set `K` and never hitting `y` stays a positive distance away. -/
lemma exists_pos_margin_on_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → (Fin n → ℝ)} (hg : ContinuousOn g K) {y : Fin n → ℝ} (hy : ∀ x ∈ K, g x ≠ y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r < ‖g x - y‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ hx => hx.elim⟩
  have hcont : ContinuousOn (fun x => ‖g x - y‖) K :=
    (hg.sub continuousOn_const).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hcont
  have hpos : 0 < ‖g x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy x₀ hx₀))
  refine ⟨‖g x₀ - y‖ / 2, by linarith, fun x hx => ?_⟩
  have hle : ‖g x₀ - y‖ ≤ ‖g x - y‖ := hmin hx
  linarith

/-- Any bounded subset of `Fin n → ℝ` has its closure contained inside an open cube `(-R, R)^n`. -/
lemma exists_open_cube_superset_closure {Ω : Set (Fin n → ℝ)} (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ Set.pi Set.univ (fun _ => Set.Ioo (-R) R) := by
  obtain ⟨C, hC⟩ := hΩ_bdd.subset_closedBall (0 : Fin n → ℝ)
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun x hx i _ => ?_⟩
  have hx_cl : x ∈ Metric.closedBall (0 : Fin n → ℝ) C :=
    (closure_minimal hC isClosed_closedBall) hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx_cl
  have hi : |x i| ≤ C := by
    have := (norm_le_pi_norm x i).trans hx_cl
    simpa [Real.norm_eq_abs] using this
  have hR : C < max C 0 + 1 := by linarith [le_max_left C 0]
  rw [Set.mem_Ioo]
  have habs := abs_le.mp hi
  exact ⟨by linarith, by linarith⟩

/-- Analytic degree integral evaluated with a specified bump function `φ`. -/
noncomputable def analyticDegreeWith (f : (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (Fin n → ℝ))
    (y : Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in Ω, φ (f x - y) * (jacMatrix f x).det

/-- **Heinz's Analytic Brouwer Degree**: defined for any map `f`, domain `Ω`, and value `y`
using an arbitrary unit bump supported strictly inside the boundary margin of `f` on `frontier Ω`.
By `analyticDegree_eq_with`, the value is completely independent of the choice of bump and radius. -/
noncomputable def analyticDegree (f : (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (Fin n → ℝ))
    (y : Fin n → ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ frontier Ω, r < ‖f x - y‖ then
    analyticDegreeWith f Ω y (unitBump n h.choose h.choose_spec.1)
  else
    0

/-- Continuity of `x ↦ (jacMatrix f x).det` on `closure Ω` when `f` is `C²` on `closure Ω`. -/
lemma continuousOn_jacMatrix_entry {f : (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) (r c : Fin n) :
    ContinuousOn (fun x => jacMatrix f x r c) K := fun x hx =>
  (hasFDerivAt_jacMatrix_entry (hf x hx) r c).continuousAt.continuousWithinAt

lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} {K : Set X} (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ContinuousOn (fun x => ∑ i ∈ s, g i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_prod_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} {K : Set X} (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ContinuousOn (fun x => ∏ i ∈ s, g i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, g i x) = fun x => g a x * ∏ i ∈ s, g i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma continuousOn_jacMatrix_det {f : (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ContinuousOn (fun x => (jacMatrix f x).det) K := by
  have hdet : (fun x => (jacMatrix f x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, jacMatrix f x (σ r) r := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine continuousOn_finset_sum_aux Finset.univ fun σ _ => continuousOn_const.mul ?_
  exact continuousOn_finset_prod_aux Finset.univ fun r _ => continuousOn_jacMatrix_entry hf (σ r) r

lemma continuousOn_jacMatrix_adjugate {f : (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) (i j : Fin n) :
    ContinuousOn (fun x => (jacMatrix f x).adjugate i j) K := fun x hx =>
  (hasFDerivAt_matrix_adjugate
    (fun r c => hasFDerivAt_jacMatrix_entry (hf x hx) r c) i j).continuousAt.continuousWithinAt

lemma continuousOn_of_forall_contDiffAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {K : Set X}
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x) : ContinuousOn g K :=
  fun x hx => (hg x hx).continuousAt.continuousWithinAt

end BumpAndMargin

section DivergenceVanishing

/-- **Zero-extension divergence vanishing**: if a vector field `W` on a bounded open set
`Ω ⊆ Fin (m + 1) → ℝ` is continuous on `closure Ω`, differentiable on `Ω`, vanishes on an open
neighborhood of `frontier Ω`, and has continuous divergence on `closure Ω`, then
`∫ x in Ω, div W x = 0`. -/
lemma integral_div_eq_zero_of_vanishes_near_frontier {m : ℕ}
    {Ω : Set (Fin (m + 1) → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {W : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (_hW_cont : ∀ i, ContinuousOn (W i) (closure Ω))
    (hW_diff : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (W i) x)
    {U : Set (Fin (m + 1) → ℝ)} (hU_open : IsOpen U) (hU_sub : frontier Ω ⊆ U)
    (hW_zero : ∀ x ∈ U ∩ Ω, ∀ i, W i x = 0)
    (_hdiv_cont : ContinuousOn (fun x => ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) Ω)
    (hdiv_int : IntegrableOn (fun x => ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) Ω) :
    (∫ x in Ω, ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) = 0 := by
  classical
  let Wext : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x => if x ∈ Ω then W i x else 0
  let Wext' : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x => if x ∈ Ω then fderiv ℝ (W i) x else 0
  -- `Wext i` has `HasFDerivAt` everywhere on `Fin (m + 1) → ℝ`
  have hWext_diff : ∀ x i, HasFDerivAt (Wext i) (Wext' i x) x := by
    intro x i
    by_cases hx : x ∈ Ω
    · have heq : Wext i =ᶠ[𝓝 x] W i :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ω, hΩ_open.mem_nhds hx, fun z hz => by simp [Wext, hz]⟩
      have hd := (hW_diff x hx i).hasFDerivAt.congr_of_eventuallyEq heq
      simpa [Wext', hx] using hd
    · by_cases hx_cl : x ∈ closure Ω
      · have hx_fr : x ∈ frontier Ω := ⟨hx_cl, by rwa [hΩ_open.interior_eq]⟩
        have heq : Wext i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨U, hU_open.mem_nhds (hU_sub hx_fr), fun z hz => by
              simp only [Wext]
              split_ifs with hzΩ
              · exact hW_zero z ⟨hz, hzΩ⟩ i
              · rfl⟩
        have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq heq
        simpa [Wext', hx] using hd
      · have heq : Wext i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx_cl, fun z hz => by
              have hzΩ : z ∉ Ω := fun h => hz (subset_closure h)
              simp [Wext, hzΩ]⟩
        have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq heq
        simpa [Wext', hx] using hd
  have hWext_cont : ∀ i, Continuous (Wext i) :=
    fun i => continuous_iff_continuousAt.mpr fun x => (hWext_diff x i).continuousAt
  -- Choose enclosing box `[-R, R]^{m+1}`
  obtain ⟨R, hR_pos, hR_sub⟩ := exists_open_cube_superset_closure hΩ_bdd
  let a : Fin (m + 1) → ℝ := fun _ => -R
  let b : Fin (m + 1) → ℝ := fun _ => R
  have hab : a ≤ b := fun _ => by simp [a, b]; linarith
  have hΩ_sub_Icc : Ω ⊆ Set.Icc a b := by
    intro x hx
    have hmem := hR_sub (subset_closure hx)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact le_of_lt (hmem i (Set.mem_univ i)).1
    · exact le_of_lt (hmem i (Set.mem_univ i)).2
  -- Integrability of `div Wext` on `Icc a b`
  have hdiv_ext_eq : (fun x => ∑ i : Fin (m + 1), Wext' i x (Pi.single i 1)) =
      Set.indicator Ω (fun x => ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [Wext', Set.indicator, hx]
  have hdiv_ext_int' : IntegrableOn (fun x => ∑ i : Fin (m + 1), Wext' i x (Pi.single i 1))
      (Set.Icc a b) := by
    rw [hdiv_ext_eq]
    have h1 : Integrable (Set.indicator Ω (fun x => ∑ i : Fin (m + 1),
        fderiv ℝ (W i) x (Pi.single i 1))) volume :=
      (integrable_indicator_iff hΩ_open.measurableSet).mpr hdiv_int
    exact h1.integrableOn
  -- Apply Mathlib's divergence theorem on `[a, b]`
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab Wext Wext' ∅ Set.countable_empty
    (fun i => (hWext_cont i).continuousOn)
    (fun x _ i => hWext_diff x i)
    hdiv_ext_int'
  -- Every boundary face of `[a, b]` lies outside `Ω`, so `Wext = 0` on every face
  have hfaces_zero : ∀ i : Fin (m + 1),
      ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), Wext i (i.insertNth (b i) x)) -
        ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), Wext i (i.insertNth (a i) x)) = 0 := by
    intro i
    have hfront : ∀ x : Fin m → ℝ, Wext i (i.insertNth (b i) x) = 0 := by
      intro x
      have hnot : i.insertNth (b i) x ∉ Ω := by
        intro hmem
        have hlt := (hR_sub (subset_closure hmem) i (Set.mem_univ i)).2
        simp [b] at hlt
      simp [Wext, hnot]
    have hback : ∀ x : Fin m → ℝ, Wext i (i.insertNth (a i) x) = 0 := by
      intro x
      have hnot : i.insertNth (a i) x ∉ Ω := by
        intro hmem
        have hlt := (hR_sub (subset_closure hmem) i (Set.mem_univ i)).1
        simp [a] at hlt
      simp [Wext, hnot]
    simp [hfront, hback]
  have hrhs_zero : (∫ x in Set.Icc a b, ∑ i : Fin (m + 1), Wext' i x (Pi.single i 1)) = 0 := by
    rw [hdiv_thm]
    exact Finset.sum_eq_zero fun i _ => hfaces_zero i
  -- Identify `∫_{Icc a b} div Wext` with `∫_Ω div W`
  rw [hdiv_ext_eq, MeasureTheory.setIntegral_indicator hΩ_open.measurableSet,
    Set.inter_eq_right.mpr hΩ_sub_Icc] at hrhs_zero
  exact hrhs_zero

end DivergenceVanishing

section BumpIndependence

variable {n : ℕ}

/-- **Bump Independence (Heinz 1959)**: for any two smooth bumps `φ₁, φ₂` supported in
`Metric.ball 0 r` (where `r < ‖f x - y‖` on `frontier Ω`) with `∫ φ₁ = ∫ φ₂`,
`analyticDegreeWith f Ω y φ₁ = analyticDegreeWith f Ω y φ₂`. -/
theorem analyticDegreeWith_eq_of_integral_eq
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hmargin : ∀ x ∈ frontier Ω, r < ‖f x - y‖)
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (hsupp₁ : ∀ z, r ≤ ‖z‖ → φ₁ z = 0) (hsupp₂ : ∀ z, r ≤ ‖z‖ → φ₂ z = 0)
    (hint : ∫ z, φ₁ z = ∫ z, φ₂ z) :
    analyticDegreeWith f Ω y φ₁ = analyticDegreeWith f Ω y φ₂ := by
  cases n with
  | zero =>
    unfold analyticDegreeWith
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_of_empty _ 0
    have hφeq : φ₁ 0 = φ₂ 0 := by
      rw [hvol, integral_dirac, integral_dirac] at hint
      exact hint
    refine MeasureTheory.setIntegral_congr_fun hΩ_open.measurableSet fun x _ => ?_
    have hz : f x - y = 0 := Subsingleton.elim _ _
    rw [hz, hφeq]
  | succ m =>
    let ψ : (Fin (m + 1) → ℝ) → ℝ := fun z => φ₁ z - φ₂ z
    have hψ_smooth : ContDiff ℝ ∞ ψ := hφ₁.sub hφ₂
    have hψ_supp : ∀ z, r ≤ ‖z‖ → ψ z = 0 := fun z hz => by
      simp [ψ, hsupp₁ z hz, hsupp₂ z hz]
    have hφ_int : ∀ {φ : (Fin (m + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ φ →
        (∀ z, r ≤ ‖z‖ → φ z = 0) → Integrable φ volume := by
      intro φ hφ hsp
      refine hφ.continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hz (hsp z (le_of_not_ge hgt))
    have hψ_int : ∫ z, ψ z = 0 := by
      change (∫ z, φ₁ z - φ₂ z) = 0
      rw [integral_sub (hφ_int hφ₁ hsupp₁) (hφ_int hφ₂ hsupp₂), hint, sub_self]
    -- Solve `div v = ψ` on `ball 0 r` via `box_poincare_lemma`
    obtain ⟨v, hv_smooth, hv_supp, hv_div⟩ :=
      box_poincare_lemma (m + 1) hr hψ_smooth hψ_supp hψ_int
    -- Pullback vector field `W i x = ∑ j, adj(Df x) i j * v (f x - y) j`
    let g : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => f x - y
    have hg_c2 : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 g x :=
      fun x hx => (hf x hx).sub contDiffAt_const
    have hjac_eq : ∀ x, jacMatrix g x = jacMatrix f x := by
      intro x
      ext r' c'
      simp only [jacMatrix, g]
      have hfd : fderiv ℝ (fun z => f z - y) x = fderiv ℝ f x := by
        simpa using fderiv_sub_const (f := f) (x := x) y
      rw [hfd]
    let W : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
      fun i x => ∑ j : Fin (m + 1), (jacMatrix g x).adjugate i j * v (g x) j
    have hW_cont : ∀ i, ContinuousOn (W i) (closure Ω) := by
      intro i
      refine continuousOn_finset_sum_aux Finset.univ fun j _ => ?_
      refine (continuousOn_jacMatrix_adjugate hg_c2 i j).mul ?_
      have hvj : Continuous (fun z => v z j) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).continuous.comp
          hv_smooth.continuous
      exact hvj.comp_continuousOn (continuousOn_of_forall_contDiffAt hg_c2)
    have hW_pullback : ∀ x ∈ Ω,
        (∀ i, DifferentiableAt ℝ (W i) x) ∧
        (∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) =
          ψ (g x) * (jacMatrix f x).det := by
      intro x hx
      have hpb := pullback_divergence_identity (hg_c2 x (subset_closure hx))
        (hv_smooth.differentiable (by simp) (g x))
      refine ⟨hpb.1, ?_⟩
      rw [hpb.2, hv_div (g x), hjac_eq x]
    -- Open neighborhood `U` of `frontier Ω` where `r < ‖g x‖`
    have hnear : ∀ x ∈ frontier Ω, ∃ δ > 0, ∀ z ∈ Metric.ball x δ, r < ‖g z‖ := by
      intro x hx
      have hcont_at : ContinuousAt (fun z => ‖g z‖) x :=
        ((hg_c2 x hx.1).continuousAt).norm
      have hmem : {z | r < ‖g z‖} ∈ 𝓝 x :=
        hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hmargin x hx))
      exact Metric.mem_nhds_iff.mp hmem
    let U : Set (Fin (m + 1) → ℝ) :=
      ⋃ (x : Fin (m + 1) → ℝ) (hx : x ∈ frontier Ω), Metric.ball x (hnear x hx).choose
    have hU_open : IsOpen U :=
      isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hU_sub : frontier Ω ⊆ U := fun x hx =>
      Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Metric.mem_ball_self (hnear x hx).choose_spec.1⟩⟩
    have hW_zero : ∀ x ∈ U ∩ Ω, ∀ i, W i x = 0 := by
      intro x ⟨hxU, _⟩ i
      rcases Set.mem_iUnion.mp hxU with ⟨x₀, hx₀⟩
      rcases Set.mem_iUnion.mp hx₀ with ⟨hx₀_fr, hx_ball⟩
      have hgt : r < ‖g x‖ := (hnear x₀ hx₀_fr).choose_spec.2 x hx_ball
      have hv0 : v (g x) = 0 := hv_supp (g x) (le_of_lt hgt)
      simp [W, hv0]
    -- Continuity and integrability of `ψ(f x - y) * det(Df x)` on `closure Ω`
    have hprod_cont : ContinuousOn (fun x => ψ (g x) * (jacMatrix f x).det) (closure Ω) :=
      (hψ_smooth.continuous.comp_continuousOn (continuousOn_of_forall_contDiffAt hg_c2)).mul
        (continuousOn_jacMatrix_det hf)
    have hprod_int : IntegrableOn (fun x => ψ (g x) * (jacMatrix f x).det) Ω :=
      (hprod_cont.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
    have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) Ω :=
      (hprod_cont.mono subset_closure).congr fun x hx => (hW_pullback x hx).2
    have hdiv_int : IntegrableOn (fun x => ∑ i : Fin (m + 1), fderiv ℝ (W i) x (Pi.single i 1)) Ω :=
      hprod_int.congr_fun (fun x hx => (hW_pullback x hx).2.symm) hΩ_open.measurableSet
    have hzero := integral_div_eq_zero_of_vanishes_near_frontier hΩ_open hΩ_bdd
      hW_cont (fun x hx => (hW_pullback x hx).1) hU_open hU_sub hW_zero hdiv_cont hdiv_int
    have hzero' : (∫ x in Ω, ψ (g x) * (jacMatrix f x).det) = 0 := by
      rw [← hzero]
      exact MeasureTheory.setIntegral_congr_fun hΩ_open.measurableSet fun x hx =>
        (hW_pullback x hx).2.symm
    have h1_int : IntegrableOn (fun x => φ₁ (g x) * (jacMatrix f x).det) Ω :=
      (((hφ₁.continuous.comp_continuousOn (continuousOn_of_forall_contDiffAt hg_c2)).mul
        (continuousOn_jacMatrix_det hf)).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
        subset_closure
    have h2_int : IntegrableOn (fun x => φ₂ (g x) * (jacMatrix f x).det) Ω :=
      (((hφ₂.continuous.comp_continuousOn (continuousOn_of_forall_contDiffAt hg_c2)).mul
        (continuousOn_jacMatrix_det hf)).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
        subset_closure
    have hsub : (∫ x in Ω, (φ₁ (g x) * (jacMatrix f x).det - φ₂ (g x) * (jacMatrix f x).det)) = 0 := by
      rw [← hzero']
      refine MeasureTheory.setIntegral_congr_fun hΩ_open.measurableSet fun x _ => ?_
      simp [ψ, sub_mul]
    rw [integral_sub h1_int h2_int] at hsub
    exact sub_eq_zero.mp hsub

/-- **Canonical Evaluation Theorem**: for any smooth bump `φ` with `∫ φ = 1` supported inside
`Metric.ball 0 r` where `r < ‖f x - y‖` on `frontier Ω`, `analyticDegree f Ω y = analyticDegreeWith f Ω y φ`. -/
theorem analyticDegree_eq_with
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hmargin : ∀ x ∈ frontier Ω, r < ‖f x - y‖)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ z, r ≤ ‖z‖ → φ z = 0) (hint : ∫ z, φ z = 1) :
    analyticDegree f Ω y = analyticDegreeWith f Ω y φ := by
  have hex : ∃ r' : ℝ, 0 < r' ∧ ∀ x ∈ frontier Ω, r' < ‖f x - y‖ := ⟨r, hr, hmargin⟩
  have hdef : analyticDegree f Ω y =
      analyticDegreeWith f Ω y (unitBump n hex.choose hex.choose_spec.1) := by
    unfold analyticDegree
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  set r₁ := hex.choose
  have hr₁ : 0 < r₁ := hex.choose_spec.1
  have hm₁ : ∀ x ∈ frontier Ω, r₁ < ‖f x - y‖ := hex.choose_spec.2
  -- Compare both against a common smaller radius `r₀ = min r₁ r`
  set r₀ := min r₁ r
  have hr₀ : 0 < r₀ := lt_min hr₁ hr
  have h1 : analyticDegreeWith f Ω y (unitBump n r₁ hr₁) =
      analyticDegreeWith f Ω y (unitBump n r₀ hr₀) :=
    analyticDegreeWith_eq_of_integral_eq hΩ_open hΩ_bdd hf hr₁ hm₁
      (unitBump_contDiff hr₁) (unitBump_contDiff hr₀)
      (fun z hz => unitBump_eq_zero_of_ge hr₁ hz)
      (fun z hz => unitBump_eq_zero_of_ge hr₀ ((min_le_left r₁ r).trans hz))
      (by rw [unitBump_integral hr₁, unitBump_integral hr₀])
  have h2 : analyticDegreeWith f Ω y (unitBump n r₀ hr₀) = analyticDegreeWith f Ω y φ :=
    analyticDegreeWith_eq_of_integral_eq hΩ_open hΩ_bdd hf hr hmargin
      (unitBump_contDiff hr₀) hφ
      (fun z hz => unitBump_eq_zero_of_ge hr₀ ((min_le_right r₁ r).trans hz))
      hsupp
      (by rw [unitBump_integral hr₀, hint])
  exact h1.trans h2

end BumpIndependence

section HomotopyInvariance

variable {n : ℕ}

/-- **Full Homotopy Invariance (Heinz 1959)**: if `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` is `C²`
at every point of `[0, 1] × closure Ω` and never attains `y` on `[0, 1] × frontier Ω`, then
`analyticDegree (fun x => H (0, x)) Ω y = analyticDegree (fun x => H (1, x)) Ω y`.
No regularity assumption on intermediate slices is required. -/
theorem analyticDegree_homotopy_invariant
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 H (t, x))
    {y : Fin n → ℝ}
    (hH_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ y) :
    analyticDegree (fun x => H (0, x)) Ω y = analyticDegree (fun x => H (1, x)) Ω y := by
  classical
  -- Step 1: Uniform boundary margin `r > 0` across `[0, 1] × frontier Ω`
  have hK_fr : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    isCompact_Icc.prod (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hH_cont_fr : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    fun p hp => (hH p.1 hp.1 p.2 hp.2.1).continuousAt.continuousWithinAt
  obtain ⟨r, hr_pos, hr_margin⟩ := exists_pos_margin_on_compact hK_fr hH_cont_fr
    (fun p hp => hH_bd p.1 hp.1 p.2 hp.2)
  let φ : (Fin n → ℝ) → ℝ := unitBump n r hr_pos
  have hφ_smooth : ContDiff ℝ ∞ φ := unitBump_contDiff hr_pos
  -- Step 2: Express both endpoints using the SAME bump `φ`
  have hslice_c2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure Ω,
      ContDiffAt ℝ 2 (fun z => H (t, z)) x := by
    intro t ht x hx
    exact (hH t ht x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hdeg0 : analyticDegree (fun x => H (0, x)) Ω y =
      analyticDegreeWith (fun x => H (0, x)) Ω y φ :=
    analyticDegree_eq_with hΩ_open hΩ_bdd (hslice_c2 0 (Set.left_mem_Icc.mpr zero_le_one))
      hr_pos (fun x hx => hr_margin (0, x) ⟨Set.left_mem_Icc.mpr zero_le_one, hx⟩)
      hφ_smooth (fun z hz => unitBump_eq_zero_of_ge hr_pos hz) (unitBump_integral hr_pos)
  have hdeg1 : analyticDegree (fun x => H (1, x)) Ω y =
      analyticDegreeWith (fun x => H (1, x)) Ω y φ :=
    analyticDegree_eq_with hΩ_open hΩ_bdd (hslice_c2 1 (Set.right_mem_Icc.mpr zero_le_one))
      hr_pos (fun x hx => hr_margin (1, x) ⟨Set.right_mem_Icc.mpr zero_le_one, hx⟩)
      hφ_smooth (fun z hz => unitBump_eq_zero_of_ge hr_pos hz) (unitBump_integral hr_pos)
  rw [hdeg0, hdeg1]
  -- Step 3: Shift `H` by `-y` and build the `(n + 1)`-dimensional divergence-free current `V`
  let H' : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p => H p - y
  have hH'_c2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 H' (t, x) :=
    fun t ht x hx => (hH t ht x hx).sub contDiffAt_const
  have hH'_jac : ∀ p, homotopySpatialJac H' p = homotopySpatialJac H p := by
    intro p; ext r' c'
    simp only [homotopySpatialJac, H']
    have : fderiv ℝ (fun q => H q - y) p = fderiv ℝ H p := by
      simpa using fderiv_sub_const (f := H) (x := p) y
    rw [this]
  let Vprod : Fin (n + 1) → (ℝ × (Fin n → ℝ)) → ℝ := fun k =>
    Fin.cases
      (fun p => if p.2 ∈ Ω then φ (H' p) * (homotopySpatialJac H' p).det else 0)
      (fun i p => if p.2 ∈ Ω then
        -(φ (H' p) * ∑ j : Fin n,
          (homotopySpatialJac H' p).adjugate i j * homotopyTimeDeriv H' p j) else 0) k
  let V : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k z => Vprod k ((consCLE n).symm z)
  -- Open neighborhood of `[0, 1] × frontier Ω` where `r < ‖H' p‖`
  have hnear : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω,
      ∃ δ > 0, ∀ q ∈ Metric.ball p δ, r < ‖H' q‖ := by
    intro p hp
    have hcont_at : ContinuousAt (fun q => ‖H' q‖) p :=
      ((hH'_c2 p.1 hp.1 p.2 hp.2.1).continuousAt).norm
    have hmem : {q | r < ‖H' q‖} ∈ 𝓝 p :=
      hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hr_margin p hp))
    exact Metric.mem_nhds_iff.mp hmem
  let U : Set (ℝ × (Fin n → ℝ)) :=
    ⋃ (p : ℝ × (Fin n → ℝ)) (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω),
      Metric.ball p (hnear p hp).choose
  have hU_open : IsOpen U :=
    isOpen_iUnion fun p => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU_sub : Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω ⊆ U := fun p hp =>
    Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, Metric.mem_ball_self (hnear p hp).choose_spec.1⟩⟩
  have hVprod_zero_on_U : ∀ q ∈ U, ∀ k : Fin (n + 1), Vprod k q = 0 := by
    intro q hq k
    rcases Set.mem_iUnion.mp hq with ⟨p₀, hp₀⟩
    rcases Set.mem_iUnion.mp hp₀ with ⟨hp₀_mem, hq_ball⟩
    have hgt : r < ‖H' q‖ := (hnear p₀ hp₀_mem).choose_spec.2 q hq_ball
    have hφ0 : φ (H' q) = 0 := unitBump_eq_zero_of_ge hr_pos (le_of_lt hgt)
    refine Fin.cases ?_ ?_ k <;> simp [Vprod, hφ0]
  -- Differentiability & zero divergence of `Vprod` at every `(t, x)` with `t ∈ [0, 1]`
  have hVprod_diff : ∀ p : ℝ × (Fin n → ℝ), p.1 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : Fin (n + 1), DifferentiableAt ℝ (Vprod k) p) ∧
      (fderiv ℝ (Vprod 0) p (1, 0) +
        ∑ i : Fin n, fderiv ℝ (Vprod i.succ) p (0, Pi.single i 1)) = 0 := by
    intro p hp1
    by_cases hxΩ : p.2 ∈ Ω
    · have hpiola := homotopy_piola_div_zero (hH'_c2 p.1 hp1 p.2 (subset_closure hxΩ))
        (hφ_smooth.differentiable (by simp) (H' p))
      have hnhd : (Set.univ ×ˢ Ω) ∈ 𝓝 p :=
        (isOpen_univ.prod hΩ_open).mem_nhds ⟨Set.mem_univ _, hxΩ⟩
      have heq0 : Vprod 0 =ᶠ[𝓝 p] (fun q => φ (H' q) * (homotopySpatialJac H' q).det) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.univ ×ˢ Ω, hnhd, fun q hq => by
          simp [Vprod, hq.2]⟩
      have heqi : ∀ i : Fin n, Vprod i.succ =ᶠ[𝓝 p]
          (fun q => -(φ (H' q) * ∑ j : Fin n,
            (homotopySpatialJac H' q).adjugate i j * homotopyTimeDeriv H' q j)) := fun i =>
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.univ ×ˢ Ω, hnhd, fun q hq => by
          simp [Vprod, hq.2]⟩
      refine ⟨fun k => Fin.cases (hpiola.1.congr_of_eventuallyEq heq0)
          (fun i => (hpiola.2.1 i).congr_of_eventuallyEq (heqi i)) k, ?_⟩
      rw [heq0.fderiv_eq]
      have hsucc_eq : ∀ i : Fin n,
          fderiv ℝ (Vprod i.succ) p (0, Pi.single i 1) =
            fderiv ℝ (fun q => -(φ (H' q) * ∑ j : Fin n,
              (homotopySpatialJac H' q).adjugate i j * homotopyTimeDeriv H' q j)) p
              (0, Pi.single i 1) := fun i => by rw [(heqi i).fderiv_eq]
      simp_rw [hsucc_eq]
      exact hpiola.2.2
    · by_cases hxcl : p.2 ∈ closure Ω
      · have hxfr : p.2 ∈ frontier Ω := ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
        have hnhd : U ∈ 𝓝 p := hU_open.mem_nhds (hU_sub ⟨hp1, hxfr⟩)
        have heq : ∀ k, Vprod k =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := fun k =>
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hnhd, fun q hq => hVprod_zero_on_U q hq k⟩
        refine ⟨fun k => (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (heq k), ?_⟩
        rw [(heq 0).fderiv_eq, fderiv_fun_const]
        have h0s : ∀ i : Fin n, fderiv ℝ (Vprod i.succ) p (0, Pi.single i 1) = 0 := fun i => by
          rw [(heq i.succ).fderiv_eq, fderiv_fun_const]; simp
        simp [h0s]
      · have hnhd : (Set.univ ×ˢ (closure Ω)ᶜ) ∈ 𝓝 p :=
          (isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds ⟨Set.mem_univ _, hxcl⟩
        have heq : ∀ k, Vprod k =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := fun k =>
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.univ ×ˢ (closure Ω)ᶜ, hnhd, fun q hq => by
            have hqΩ : q.2 ∉ Ω := fun h => hq.2 (subset_closure h)
            refine Fin.cases ?_ ?_ k <;> simp [Vprod, hqΩ]⟩
        refine ⟨fun k => (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (heq k), ?_⟩
        rw [(heq 0).fderiv_eq, fderiv_fun_const]
        have h0s : ∀ i : Fin n, fderiv ℝ (Vprod i.succ) p (0, Pi.single i 1) = 0 := fun i => by
          rw [(heq i.succ).fderiv_eq, fderiv_fun_const]; simp
        simp [h0s]
  -- Translate to `V k z = Vprod k ((consCLE n).symm z)` on `[0, 1] × [-R, R]^n`
  obtain ⟨R, hR_pos, hR_sub⟩ := exists_open_cube_superset_closure hΩ_bdd
  let a : Fin (n + 1) → ℝ := finCons (0 : ℝ) (fun _ => -R)
  let b : Fin (n + 1) → ℝ := finCons (1 : ℝ) (fun _ => R)
  have hab : a ≤ b := fun k => Fin.cases (by simp [a, b]) (fun j => by simp [a, b]; linarith) k
  let eL : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) := (consCLE n).symm.toContinuousLinearMap
  have hV_diff : ∀ z ∈ Set.Icc a b, ∀ k : Fin (n + 1),
      HasFDerivAt (V k) ((fderiv ℝ (Vprod k) ((consCLE n).symm z)).comp eL) z := by
    intro z hz k
    have hz0 : ((consCLE n).symm z).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1 0, hz.2 0⟩
    exact ((hVprod_diff _ hz0).1 k).hasFDerivAt.comp z (consCLE n).symm.hasFDerivAt
  have hV_div_zero : ∀ z ∈ Set.Icc a b,
      (∑ k : Fin (n + 1),
        ((fderiv ℝ (Vprod k) ((consCLE n).symm z)).comp eL)
          (Pi.single k 1)) = 0 := by
    intro z hz
    have hz0 : ((consCLE n).symm z).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1 0, hz.2 0⟩
    rw [Fin.sum_univ_succ]
    have h0 : eL (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) = ((1 : ℝ), (0 : Fin n → ℝ)) := by
      ext
      · simp [eL, consCLE_symm_apply]
      · simp [eL, consCLE_symm_apply, Fin.tail]
    have hsucc : ∀ i : Fin n,
        eL (Pi.single i.succ (1 : ℝ)) = ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      intro i
      ext
      · simp [eL, consCLE_symm_apply]
      · simp [eL, consCLE_symm_apply, Fin.tail, Pi.single_apply, Fin.succ_inj]
    simp only [ContinuousLinearMap.comp_apply, h0, hsucc]
    exact (hVprod_diff _ hz0).2
  have hV_cont : ∀ k, ContinuousOn (V k) (Set.Icc a b) :=
    fun k z hz => (hV_diff z hz k).continuousAt.continuousWithinAt
  have hV_int : IntegrableOn (fun z => ∑ k : Fin (n + 1),
      ((fderiv ℝ (Vprod k) ((consCLE n).symm z)).comp eL)
        (Pi.single k 1)) (Set.Icc a b) := by
    refine (integrableOn_const (C := (0 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).congr_fun
      ?_ measurableSet_Icc
    intro z hz; exact (hV_div_zero z hz).symm
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab V
    (fun k z => (fderiv ℝ (Vprod k) ((consCLE n).symm z)).comp eL)
    ∅ Set.countable_empty hV_cont
    (fun z hz k => by
      have hz_icc : z ∈ Set.Icc a b := ⟨fun i => le_of_lt (hz.1 i (Set.mem_univ i)).1,
        fun i => le_of_lt (hz.1 i (Set.mem_univ i)).2⟩
      exact hV_diff z hz_icc k)
    hV_int
  have hlhs_zero : (∫ z in Set.Icc a b, ∑ k : Fin (n + 1),
      ((fderiv ℝ (Vprod k) ((consCLE n).symm z)).comp eL)
        (Pi.single k 1)) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hV_div_zero]
    simp
  rw [hlhs_zero, Fin.sum_univ_succ] at hdiv_thm
  -- All spatial faces `k = i.succ` vanish because coordinate `i` equals `±R` (outside `Ω`)
  have hspatial_zero : ∀ i : Fin n,
      ((∫ x in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
          V i.succ (i.succ.insertNth (b i.succ) x)) -
        ∫ x in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
          V i.succ (i.succ.insertNth (a i.succ) x)) = 0 := by
    intro i
    have hfront : ∀ x : Fin n → ℝ, V i.succ (i.succ.insertNth (b i.succ) x) = 0 := by
      intro x
      have hnot : ((consCLE n).symm (i.succ.insertNth (b i.succ) x)).2 ∉ Ω := by
        intro hmem
        have hlt := (hR_sub (subset_closure hmem) i (Set.mem_univ i)).2
        have heq : ((consCLE n).symm (i.succ.insertNth (b i.succ) x)).2 i = R := by
          simp [consCLE_symm_apply, Fin.tail, b]
        rw [heq] at hlt
        exact lt_irrefl R hlt
      simp [V, Vprod, hnot]
    have hback : ∀ x : Fin n → ℝ, V i.succ (i.succ.insertNth (a i.succ) x) = 0 := by
      intro x
      have hnot : ((consCLE n).symm (i.succ.insertNth (a i.succ) x)).2 ∉ Ω := by
        intro hmem
        have hlt := (hR_sub (subset_closure hmem) i (Set.mem_univ i)).1
        have heq : ((consCLE n).symm (i.succ.insertNth (a i.succ) x)).2 i = -R := by
          simp [consCLE_symm_apply, Fin.tail, a]
        rw [heq] at hlt
        exact lt_irrefl (-R) hlt
      simp [V, Vprod, hnot]
    simp [hfront, hback]
  rw [Finset.sum_eq_zero fun i _ => hspatial_zero i, add_zero] at hdiv_thm
  -- Identify the `t = 1` and `t = 0` face integrals with `analyticDegreeWith`
  have hface_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      (∫ x in Set.Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove),
          V 0 ((0 : Fin (n + 1)).insertNth t x)) =
        analyticDegreeWith (fun x => H (t, x)) Ω y φ := by
    intro t ht
    have hbox_eq : Set.Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove) =
        Set.Icc (fun _ : Fin n => -R) (fun _ : Fin n => R) := by
      ext x; simp [a, b, Function.comp_def]
    rw [hbox_eq]
    have hΩ_sub_box : Ω ⊆ Set.Icc (fun _ : Fin n => -R) (fun _ : Fin n => R) := by
      intro x hx
      have hmem := hR_sub (subset_closure hx)
      exact ⟨fun i => le_of_lt (hmem i (Set.mem_univ i)).1,
        fun i => le_of_lt (hmem i (Set.mem_univ i)).2⟩
    have hfun : (fun x : Fin n → ℝ => V 0 ((0 : Fin (n + 1)).insertNth t x)) =
        Set.indicator Ω (fun x => φ (H (t, x) - y) * (jacMatrix (fun z => H (t, z)) x).det) := by
      funext x
      have hins : (consCLE n).symm ((0 : Fin (n + 1)).insertNth t x) = (t, x) := by
        ext
        · simp [consCLE_symm_apply]
        · simp [consCLE_symm_apply]
      by_cases hx : x ∈ Ω
      · simp only [V, hins, Vprod, Fin.cases_zero, hx, ↓reduceIte, Set.indicator_of_mem]
        rw [hH'_jac (t, x), homotopySpatialJac_eq_jacMatrix
          ((hH t ht x (subset_closure hx)).differentiableAt (by norm_num))]
      · simp only [V, hins, Vprod, Fin.cases_zero, hx, ↓reduceIte, Set.indicator_of_notMem,
          not_false_eq_true]
    rw [hfun, MeasureTheory.setIntegral_indicator hΩ_open.measurableSet,
      Set.inter_eq_right.mpr hΩ_sub_box]
    rfl
  have hb0 : b 0 = 1 := rfl
  have ha0 : a 0 = 0 := rfl
  rw [hb0, ha0, hface_eq 1 (Set.right_mem_Icc.mpr zero_le_one),
    hface_eq 0 (Set.left_mem_Icc.mpr zero_le_one)] at hdiv_thm
  linarith

end HomotopyInvariance

section NormalizationAndExistence

variable {n : ℕ}

/-- **Existence Principle (zero preimage implies zero degree)**: if `f` is `C²` on `closure Ω`
and never attains `y` anywhere on `closure Ω`, then `analyticDegree f Ω y = 0`. -/
theorem analyticDegree_eq_zero_of_no_preimage
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} (hno : ∀ x ∈ closure Ω, f x ≠ y) :
    analyticDegree f Ω y = 0 := by
  obtain ⟨r, hr_pos, hr_margin⟩ := exists_pos_margin_on_compact hΩ_bdd.isCompact_closure
    (continuousOn_of_forall_contDiffAt hf) hno
  rw [analyticDegree_eq_with hΩ_open hΩ_bdd hf hr_pos (fun x hx => hr_margin x hx.1)
    (unitBump_contDiff hr_pos) (fun z hz => unitBump_eq_zero_of_ge hr_pos hz)
    (unitBump_integral hr_pos)]
  unfold analyticDegreeWith
  have hzero : ∀ x ∈ Ω, unitBump n r hr_pos (f x - y) * (jacMatrix f x).det = 0 := by
    intro x hx
    rw [unitBump_eq_zero_of_ge hr_pos (le_of_lt (hr_margin x (subset_closure hx))), zero_mul]
  rw [MeasureTheory.setIntegral_congr_fun hΩ_open.measurableSet hzero]
  simp

/-- **Nonzero Analytic Degree Forces a Preimage**: if `analyticDegree f Ω y ≠ 0`, then
there exists `x ∈ Ω` with `f x = y`. -/
theorem exists_mem_of_analyticDegree_ne_zero
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} (hy_bd : ∀ x ∈ frontier Ω, f x ≠ y)
    (hdeg : analyticDegree f Ω y ≠ 0) :
    ∃ x ∈ Ω, f x = y := by
  by_contra hno
  push Not at hno
  apply hdeg
  refine analyticDegree_eq_zero_of_no_preimage hΩ_open hΩ_bdd hf fun x hx => ?_
  by_cases hxΩ : x ∈ Ω
  · exact hno x hxΩ
  · exact hy_bd x ⟨hx, by rwa [hΩ_open.interior_eq]⟩

/-- **Normalization**: for any bounded open domain `Ω` and interior point `x₀ ∈ Ω`,
the inward linear field `x ↦ x₀ - x` has `analyticDegree (fun x => x₀ - x) Ω 0 = (-1 : ℝ) ^ n`. -/
theorem analyticDegree_neg_sub
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) :
    analyticDegree (fun x => x₀ - x) Ω 0 = (-1 : ℝ) ^ n := by
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  have hr_pos : 0 < ε / 2 := by linarith
  have hmargin : ∀ x ∈ frontier Ω, ε / 2 < ‖(x₀ - x) - 0‖ := by
    intro x hx
    have hxΩ : x ∉ Ω := by
      have := hx.2
      rwa [hΩ_open.interior_eq] at this
    have hge : ε ≤ dist x x₀ := by
      by_contra hlt
      exact hxΩ (hε_sub (lt_of_not_ge hlt))
    rw [sub_zero, norm_sub_rev, ← dist_eq_norm]
    linarith
  have hf_c2 : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 (fun z => x₀ - z) x :=
    fun x _ => contDiffAt_const.sub contDiffAt_id
  rw [analyticDegree_eq_with hΩ_open hΩ_bdd hf_c2 hr_pos hmargin
    (unitBump_contDiff hr_pos) (fun z hz => unitBump_eq_zero_of_ge hr_pos hz)
    (unitBump_integral hr_pos)]
  unfold analyticDegreeWith
  have hjac : ∀ x : Fin n → ℝ, (jacMatrix (fun z => x₀ - z) x).det = (-1 : ℝ) ^ n := by
    intro x
    have hM : jacMatrix (fun z => x₀ - z) x = (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext r c
      have hfd : HasFDerivAt (fun z => x₀ - z) (-(ContinuousLinearMap.id ℝ (Fin n → ℝ))) x :=
        (hasFDerivAt_const x₀ x).sub (hasFDerivAt_id x) |>.congr_fderiv (by ext v; simp)
      rw [jacMatrix, hfd.fderiv]
      by_cases hrc : r = c <;> simp [hrc]
    rw [hM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  simp_rw [sub_zero, hjac]
  rw [MeasureTheory.integral_mul_const]
  -- Support of `x ↦ unitBump n (ε / 2) _ (x₀ - x)` lies inside `ball x₀ ε ⊆ Ω`
  have hcompl : ∀ x ∉ Ω, unitBump n (ε / 2) hr_pos (x₀ - x) = 0 := by
    intro x hxΩ
    apply unitBump_eq_zero_of_ge hr_pos
    have hge : ε ≤ dist x x₀ := by
      by_contra hlt
      exact hxΩ (hε_sub (lt_of_not_ge hlt))
    rw [norm_sub_rev, ← dist_eq_norm]
    linarith
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    MeasureTheory.integral_sub_left_eq_self (unitBump n (ε / 2) hr_pos) volume x₀,
    unitBump_integral hr_pos, one_mul]

/-- **Dissipative / Radial Inward-Pointing Degree Theorem**:
if `Ω` is bounded and open, `x₀ ∈ Ω`, `f` is `C²` on `closure Ω`, and on `frontier Ω` the field
`f(x)` never points in the same ray as `x - x₀` (i.e., `∀ x ∈ frontier Ω, ∀ t ∈ [0, 1],
(1 - t) • (x₀ - x) + t • f x ≠ 0`, which holds in particular whenever `⟨f x, x - x₀⟩ < 0` or
`f x` points inward on every face of a convex box containing `x₀`), then
`analyticDegree f Ω 0 = (-1 : ℝ) ^ n`. -/
theorem analyticDegree_eq_neg_one_pow_of_homotopy_to_inward
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • (x₀ - x) + t • f x ≠ 0) :
    analyticDegree f Ω 0 = (-1 : ℝ) ^ n := by
  let H : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p => (1 - p.1) • (x₀ - p.2) + p.1 • f p.2
  have hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 H (t, x) := by
    intro t _ x hx
    have h1 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) => (1 - p.1) • (x₀ - p.2)) (t, x) :=
      (contDiffAt_const.sub contDiffAt_fst).smul (contDiffAt_const.sub contDiffAt_snd)
    have h2 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) => p.1 • f p.2) (t, x) :=
      contDiffAt_fst.smul ((hf x hx).comp (t, x) contDiffAt_snd)
    exact h1.add h2
  have hinv := analyticDegree_homotopy_invariant hΩ_open hΩ_bdd hH hray
  have hH0 : (fun x => H (0, x)) = fun x => x₀ - x := by funext x; simp [H]
  have hH1 : (fun x => H (1, x)) = f := by funext x; simp [H]
  rw [hH0, hH1, analyticDegree_neg_sub hΩ_open hΩ_bdd hx₀] at hinv
  exact hinv.symm

end NormalizationAndExistence

section RegularValueCoincidence

variable {n : ℕ}

/-- Promote an invertible continuous linear map on `Fin n → ℝ` (with nonzero determinant) to a
continuous linear equivalence. -/
noncomputable def continuousLinearEquivOfDetNeZero
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hMdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, LinearMap.det_toMatrix']
    exact hdet
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := L.toLinearMap
      invFun := M⁻¹.mulVec
      left_inv := fun v => by
        change M⁻¹.mulVec (L.toLinearMap v) = v
        rw [← LinearMap.toMatrix'_mulVec L.toLinearMap v, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec]
      right_inv := fun v => by
        change L.toLinearMap (M⁻¹.mulVec v) = v
        rw [← LinearMap.toMatrix'_mulVec L.toLinearMap, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec] }
  eLin.toContinuousLinearEquiv

lemma continuousLinearEquivOfDetNeZero_coe
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    (continuousLinearEquivOfDetNeZero L hdet : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = L := by
  ext v i
  rfl

/-- At a regular point `x` of a `C²` map `f`, there exists an open neighborhood `B ⊆ Ω` of `x`
on which `f` is injective, `f '' B` is open (containing `f x`), and `det (Df z)` maintains the
same strict sign as `det (Df x)` everywhere on `B`. -/
lemma exists_regular_local_diffeo {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ Ω)
    (hf : ContDiffAt ℝ 2 f x) (hdet : (jacMatrix f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      x ∈ e.source ∧ e.source ⊆ Ω ∧ (∀ z ∈ e.source, e z = f z) ∧
      (∀ z ∈ e.source, ContDiffAt ℝ 2 f z) ∧
      (∀ z ∈ e.source, 0 < (jacMatrix f x).det * (jacMatrix f z).det) := by
  have hdet_lm : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 := by
    rwa [← jacMatrix_det_eq_fderiv_det]
  let f' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    continuousLinearEquivOfDetNeZero (fderiv ℝ f x) hdet_lm
  have hstrict : HasStrictFDerivAt f (f' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := by
    rw [continuousLinearEquivOfDetNeZero_coe]
    exact hf.hasStrictFDerivAt (hf.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let e0 := hstrict.toOpenPartialHomeomorph f
  have hx_src : x ∈ e0.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- Shrink `e0.source` to an open neighborhood `W` inside `Ω` where `f` is `C²` and `det` keeps sign
  have hcont_c2 : {z | ContDiffAt ℝ 2 f z} ∈ 𝓝 x :=
    hf.eventually (by simp)
  obtain ⟨U_c2, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hcont_c2
  have hdet_cont : ContinuousAt (fun z => (jacMatrix f x).det * (jacMatrix f z).det) x := by
    have h1 : ContinuousOn (fun z => (jacMatrix f z).det) U_c2 :=
      continuousOn_jacMatrix_det (fun z hz => hU_sub hz)
    exact continuousAt_const.mul (h1.continuousAt (hU_open.mem_nhds hxU))
  have hpos_x : (0 : ℝ) < (jacMatrix f x).det * (jacMatrix f x).det := mul_self_pos.mpr hdet
  have hsign_nhds : {z | (0 : ℝ) < (jacMatrix f x).det * (jacMatrix f z).det} ∈ 𝓝 x :=
    hdet_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos_x))
  obtain ⟨U_sign, hUsign_sub, hUsign_open, hxUsign⟩ := _root_.mem_nhds_iff.mp hsign_nhds
  let W : Set (Fin n → ℝ) := e0.source ∩ Ω ∩ U_c2 ∩ U_sign
  have hW_open : IsOpen W := ((e0.open_source.inter hΩ_open).inter hU_open).inter hUsign_open
  have hxW : x ∈ W := ⟨⟨⟨hx_src, hx⟩, hxU⟩, hxUsign⟩
  let e := e0.restrOpen W hW_open
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hx_src, hxW⟩
  · intro z hz; exact hz.2.1.1.2
  · intro z _; rfl
  · intro z hz; exact hU_sub hz.2.1.2
  · intro z hz; exact hUsign_sub hz.2.2

/-- **Finiteness of Regular Preimages**: if `f` is `C²` on `closure Ω`, `y ∉ f(frontier Ω)`,
and every `x ∈ f⁻¹{y} ∩ Ω` is regular (`det(Df x) ≠ 0`), then `f⁻¹{y} ∩ Ω` is finite. -/
theorem regular_preimage_finite
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} (hy_bd : ∀ x ∈ frontier Ω, f x ≠ y)
    (hreg : ∀ x ∈ Ω, f x = y → (jacMatrix f x).det ≠ 0) :
    (f ⁻¹' {y} ∩ Ω).Finite := by
  let Z : Set (Fin n → ℝ) := f ⁻¹' {y} ∩ Ω
  -- `Z = f⁻¹{y} ∩ closure Ω`, hence `Z` is compact
  have hZ_eq_cl : Z = f ⁻¹' {y} ∩ closure Ω := by
    ext x; constructor
    · rintro ⟨hfx, hxΩ⟩; exact ⟨hfx, subset_closure hxΩ⟩
    · rintro ⟨hfx, hxcl⟩
      by_cases hxΩ : x ∈ Ω
      · exact ⟨hfx, hxΩ⟩
      · exact (hy_bd x ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩ hfx).elim
  have hZ_compact : IsCompact Z := by
    rw [hZ_eq_cl]
    have hcont : ContinuousOn f (closure Ω) := continuousOn_of_forall_contDiffAt hf
    have hcl_sub : IsClosed {x ∈ closure Ω | f x ∈ ({y} : Set (Fin n → ℝ))} :=
      hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    have heq : f ⁻¹' {y} ∩ closure Ω = {x ∈ closure Ω | f x ∈ ({y} : Set (Fin n → ℝ))} := by
      ext x; simp [and_comm]
    rw [heq]
    exact hΩ_bdd.isCompact_closure.of_isClosed_subset hcl_sub (fun _ hx => hx.1)
  -- Each `x ∈ Z` has an open neighborhood `U x` meeting `Z` only at `x`
  have hisol : ∀ x ∈ Z, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ U ∩ Z ⊆ {x} := by
    intro x ⟨hfx, hxΩ⟩
    obtain ⟨e, hxe, _, hefun, _, _⟩ := exists_regular_local_diffeo hΩ_open hxΩ
      (hf x (subset_closure hxΩ)) (hreg x hxΩ hfx)
    refine ⟨e.source, e.open_source, hxe, fun z ⟨hz_src, hfz, _⟩ => ?_⟩
    have heq : e z = e x := by rw [hefun z hz_src, hefun x hxe, hfz, hfx]
    exact e.injOn hz_src hxe heq
  choose U hU_open hU_mem hU_sub using hisol
  -- Extract a finite subcover of `Z`
  have hcov : Z ⊆ ⋃ x : Z, U x x.2 := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem x hx⟩
  obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover (fun x : Z => U x x.2)
    (fun x => hU_open x x.2) hcov
  have hZ_sub : Z ⊆ (t.image Subtype.val : Set (Fin n → ℝ)) := by
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
    have hzx_eq : z = x.1 := hU_sub x.1 x.2 ⟨hzx, hz⟩
    rw [hzx_eq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hxt)
  exact (t.image Subtype.val).finite_toSet.subset hZ_sub

/-- **Regular-Value Coincidence Theorem (Heinz 1959)**:
if `y` is a regular value of `f` on `Ω` (`∀ x ∈ Ω, f x = y → det (Df x) ≠ 0`) and
`y ∉ f(frontier Ω)`, then `analyticDegree f Ω y` equals the exact integer signed preimage sum
`(localDegreeOn f y Ω hfin : ℝ)`. -/
theorem analyticDegree_eq_localDegreeOn
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    {y : Fin n → ℝ} (hy_bd : ∀ x ∈ frontier Ω, f x ≠ y)
    (hreg : ∀ x ∈ Ω, f x = y → (jacMatrix f x).det ≠ 0) :
    let hfin := regular_preimage_finite hΩ_open hΩ_bdd hf hy_bd hreg
    analyticDegree f Ω y = (localDegreeOn f y Ω hfin : ℝ) := by
  classical
  intro hfin
  let Zfin : Finset (Fin n → ℝ) := hfin.toFinset
  have hZmem : ∀ x, x ∈ Zfin ↔ f x = y ∧ x ∈ Ω := fun x => by
    simp [Zfin, Set.Finite.mem_toFinset]
  -- If `Zfin` is empty, both sides are `0`
  rcases Zfin.eq_empty_or_nonempty with hZempty | hZne
  · have hno : ∀ x ∈ closure Ω, f x ≠ y := by
      intro x hx hfx
      by_cases hxΩ : x ∈ Ω
      · have : x ∈ Zfin := (hZmem x).mpr ⟨hfx, hxΩ⟩
        rw [hZempty] at this
        exact Finset.notMem_empty x this
      · exact hy_bd x ⟨hx, by rwa [hΩ_open.interior_eq]⟩ hfx
    rw [analyticDegree_eq_zero_of_no_preimage hΩ_open hΩ_bdd hf hno]
    unfold localDegreeOn
    have : hfin.toFinset = ∅ := hZempty
    rw [this, Finset.sum_empty, Int.cast_zero]
  -- Step 1: For each `x ∈ Zfin`, choose a local diffeomorphism `e x`
  have hdiffeo : ∀ x ∈ Zfin, ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      x ∈ e.source ∧ e.source ⊆ Ω ∧ (∀ z ∈ e.source, e z = f z) ∧
      (∀ z ∈ e.source, ContDiffAt ℝ 2 f z) ∧
      (∀ z ∈ e.source, 0 < (jacMatrix f x).det * (jacMatrix f z).det) := by
    intro x hx
    obtain ⟨hfx, hxΩ⟩ := (hZmem x).mp hx
    exact exists_regular_local_diffeo hΩ_open hxΩ (hf x (subset_closure hxΩ)) (hreg x hxΩ hfx)
  choose e he_mem he_sub he_fun he_c2 he_sign using hdiffeo
  -- Step 2: Shrink each `e x` to a pairwise-disjoint open ball `B x ⊆ (e x).source`
  have hrad : ∀ x (hx : x ∈ Zfin), ∃ δ > 0,
      Metric.ball x δ ⊆ (e x hx).source ∧
      ∀ x' ∈ Zfin, x' ≠ x → δ ≤ dist x x' / 2 := by
    intro x hx
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp (e x hx).open_source x (he_mem x hx)
    by_cases hother : (Zfin.erase x).Nonempty
    · let dmin := (Zfin.erase x).inf' hother (fun x' => dist x x' / 2)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro x' hx'
        have hne : x' ≠ x := (Finset.mem_erase.mp hx').1
        exact half_pos (dist_pos.mpr hne.symm)
      refine ⟨min δ₁ dmin, lt_min hδ₁_pos hdmin_pos,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_sub, fun x' hx' hne => ?_⟩
      have hx'_er : x' ∈ Zfin.erase x := Finset.mem_erase.mpr ⟨hne, hx'⟩
      exact (min_le_right _ _).trans (Finset.inf'_le (fun z => dist x z / 2) hx'_er)
    · refine ⟨δ₁, hδ₁_pos, hδ₁_sub, fun x' hx' hne => ?_⟩
      exact (hother ⟨x', Finset.mem_erase.mpr ⟨hne, hx'⟩⟩).elim
  choose δ hδ_pos hδ_sub hδ_sep using hrad
  let B : ∀ x ∈ Zfin, Set (Fin n → ℝ) := fun x hx => Metric.ball x (δ x hx)
  let eB : ∀ x ∈ Zfin, OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    fun x hx => (e x hx).restrOpen (B x hx) Metric.isOpen_ball
  have heB_src : ∀ x (hx : x ∈ Zfin), (eB x hx).source = B x hx := fun x hx =>
    Set.inter_eq_right.mpr (hδ_sub x hx)
  have hB_disj : ∀ x₁ (hx₁ : x₁ ∈ Zfin) x₂ (hx₂ : x₂ ∈ Zfin), x₁ ≠ x₂ →
      Disjoint (B x₁ hx₁) (B x₂ hx₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 : dist z x₁ < δ x₁ hx₁ := hz₁
    have h2 : dist z x₂ < δ x₂ hx₂ := hz₂
    have hd1 : δ x₁ hx₁ ≤ dist x₁ x₂ / 2 := hδ_sep x₁ hx₁ x₂ hx₂ hne.symm
    have hd2 : δ x₂ hx₂ ≤ dist x₂ x₁ / 2 := hδ_sep x₂ hx₂ x₁ hx₁ hne
    have htri : dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle x₁ z x₂
    rw [dist_comm x₁ z] at htri
    rw [dist_comm x₂ x₁] at hd2
    linarith
  -- Step 3: Compact complement `K := closure Ω \ ⋃ x ∈ Zfin, B x` never hits `y`
  let Uballs : Set (Fin n → ℝ) := ⋃ x : Zfin, B x.1 x.2
  have hUballs_open : IsOpen Uballs := isOpen_iUnion fun x => Metric.isOpen_ball
  let K : Set (Fin n → ℝ) := closure Ω \ Uballs
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure.diff hUballs_open
  have hK_no_y : ∀ z ∈ K, f z ≠ y := by
    intro z ⟨hz_cl, hz_notU⟩ hfz
    by_cases hzΩ : z ∈ Ω
    · have hzZ : z ∈ Zfin := (hZmem z).mpr ⟨hfz, hzΩ⟩
      exact hz_notU (Set.mem_iUnion.mpr ⟨⟨z, hzZ⟩, Metric.mem_ball_self (hδ_pos z hzZ)⟩)
    · exact hy_bd z ⟨hz_cl, by rwa [hΩ_open.interior_eq]⟩ hfz
  obtain ⟨r₁, hr₁_pos, hr₁_margin⟩ := exists_pos_margin_on_compact hK_compact
    ((continuousOn_of_forall_contDiffAt hf).mono Set.sdiff_subset) hK_no_y
  -- Step 4: Every `(eB x hx).target = f '' B x` is an open neighborhood of `y`
  have htarget_nhds : ∀ x (hx : x ∈ Zfin), ∃ r₂ > 0, Metric.ball y r₂ ⊆ (eB x hx).target := by
    intro x hx
    have hfx : f x = y := ((hZmem x).mp hx).1
    have hx_src : x ∈ (eB x hx).source := by rw [heB_src]; exact Metric.mem_ball_self (hδ_pos x hx)
    have hy_tgt : y ∈ (eB x hx).target := by
      have hm := (eB x hx).map_source hx_src
      have heval : (eB x hx) x = y := by
        change (e x hx) x = y
        rw [he_fun x hx x (he_mem x hx), hfx]
      rwa [heval] at hm
    exact Metric.isOpen_iff.mp (eB x hx).open_target y hy_tgt
  choose r₂ hr₂_pos hr₂_sub using htarget_nhds
  -- Common radius `r > 0` below `r₁`, below all `r₂ x`, and below the boundary margin
  let r_tgt : ℝ := Zfin.inf' hZne (fun x => if hx : x ∈ Zfin then r₂ x hx else 1)
  have hr_tgt_pos : 0 < r_tgt := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    simp only [hx, ↓reduceDIte]
    exact hr₂_pos x hx
  have hfr_margin_ex : ∃ r_fr > 0, ∀ z ∈ frontier Ω, r_fr < ‖f z - y‖ :=
    exists_pos_margin_on_compact
      (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
      ((continuousOn_of_forall_contDiffAt hf).mono frontier_subset_closure) hy_bd
  obtain ⟨r_fr, hr_fr_pos, hr_fr_margin⟩ := hfr_margin_ex
  let r : ℝ := min (min r₁ r_tgt) r_fr
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr_tgt_pos) hr_fr_pos
  have hr_le_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_rtgt : r ≤ r_tgt := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_rfr : r ≤ r_fr := min_le_right _ _
  let φ : (Fin n → ℝ) → ℝ := unitBump n r hr_pos
  -- Step 5: Evaluate `analyticDegree f Ω y` with bump `φ`
  rw [analyticDegree_eq_with hΩ_open hΩ_bdd hf hr_pos
    (fun z hz => lt_of_le_of_lt hr_le_rfr (hr_fr_margin z hz))
    (unitBump_contDiff hr_pos) (fun z hz => unitBump_eq_zero_of_ge hr_pos hz)
    (unitBump_integral hr_pos)]
  unfold analyticDegreeWith
  let F : (Fin n → ℝ) → ℝ := fun z => φ (f z - y) * (jacMatrix f z).det
  have hF_int : IntegrableOn F Ω :=
    ((((unitBump_contDiff hr_pos).continuous.comp_continuousOn
      ((continuousOn_of_forall_contDiffAt hf).sub continuousOn_const)).mul
        (continuousOn_jacMatrix_det hf)).integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  -- `F` vanishes outside `Uballs` inside `Ω`, so `∫_Ω F = ∫_{Uballs} F`
  have hUballs_sub_Ω : Uballs ⊆ Ω := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨⟨x, hx⟩, hzx⟩
    exact he_sub x hx (hδ_sub x hx hzx)
  have hF_zero_off : ∀ z ∈ Ω \ Uballs, F z = 0 := by
    intro z ⟨hzΩ, hznotU⟩
    have hzK : z ∈ K := ⟨subset_closure hzΩ, hznotU⟩
    have hgt : r < ‖f z - y‖ := lt_of_le_of_lt hr_le_r₁ (hr₁_margin z hzK)
    simp [F, φ, unitBump_eq_zero_of_ge hr_pos (le_of_lt hgt)]
  have hint_eq_U : (∫ z in Ω, F z) = ∫ z in Uballs, F z := by
    have hsplit : Ω = Uballs ∪ (Ω \ Uballs) := (Set.union_sdiff_cancel hUballs_sub_Ω).symm
    rw [hsplit, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (hΩ_open.measurableSet.diff hUballs_open.measurableSet)
      (hF_int.mono_set hUballs_sub_Ω) (hF_int.mono_set Set.sdiff_subset)]
    have h0 : (∫ z in Ω \ Uballs, F z) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun
        (hΩ_open.measurableSet.diff hUballs_open.measurableSet) hF_zero_off]
      simp
    rw [h0, add_zero]
  rw [hint_eq_U]
  -- Split `∫_{Uballs} F` into `∑ x ∈ Zfin, ∫_{B x} F`
  have hint_sum : (∫ z in Uballs, F z) =
      ∑ x ∈ Zfin.attach, ∫ z in B x.1 x.2, F z := by
    have hUeq : Uballs = ⋃ x ∈ Zfin.attach, B x.1 x.2 := by
      ext z; simp [Uballs]
    rw [hUeq, MeasureTheory.integral_biUnion_finset Zfin.attach]
    · intro x _; exact Metric.isOpen_ball.measurableSet
    · intro x _ y' _ hne
      exact hB_disj x.1 x.2 y'.1 y'.2 (fun h => hne (Subtype.ext h))
    · intro x _; exact hF_int.mono_set ((hδ_sub x.1 x.2).trans (he_sub x.1 x.2))
  rw [hint_sum]
  -- Step 6: Evaluate each local ball integral via change of variables!
  have hball_eval : ∀ x : Zfin,
      (∫ z in B x.1 x.2, F z) =
        ((SignType.sign (LinearMap.det (fderiv ℝ f x.1).toLinearMap) : SignType) : ℝ) := by
    intro ⟨x, hx⟩
    have hfx : f x = y := ((hZmem x).mp hx).1
    have hxΩ : x ∈ Ω := ((hZmem x).mp hx).2
    have hdet_ne : (jacMatrix f x).det ≠ 0 := hreg x hxΩ hfx
    -- On `B x hx`, `(jacMatrix f z).det = sign(det Df x) * |(jacMatrix f z).det|`
    let sgn : ℝ := ((SignType.sign (jacMatrix f x).det : SignType) : ℝ)
    have hsgn_eq : ∀ z ∈ B x hx, (jacMatrix f z).det = sgn * |(jacMatrix f z).det| := by
      intro z hz
      have hmul_pos : 0 < (jacMatrix f x).det * (jacMatrix f z).det :=
        he_sign x hx z (hδ_sub x hx hz)
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · have hz_neg : (jacMatrix f z).det < 0 := by nlinarith
        have hs : sgn = -1 := by simp [sgn, sign_neg hneg]
        rw [hs, abs_of_neg hz_neg]; ring
      · have hz_pos : 0 < (jacMatrix f z).det := by nlinarith
        have hs : sgn = 1 := by simp [sgn, sign_pos hpos]
        rw [hs, abs_of_pos hz_pos]; ring
    have hball_rewrite : (∫ z in B x hx, F z) =
        sgn * ∫ z in B x hx, |(fderiv ℝ f z).det| • φ (f z - y) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
      simp only [F, smul_eq_mul]
      have hdet_eq : (fderiv ℝ f z).det = (jacMatrix f z).det :=
        (jacMatrix_det_eq_fderiv_det f z).symm
      rw [hdet_eq]
      calc φ (f z - y) * (jacMatrix f z).det
          = φ (f z - y) * (sgn * |(jacMatrix f z).det|) := by
              conv_lhs => rw [hsgn_eq z hz]
        _ = sgn * (|(jacMatrix f z).det| * φ (f z - y)) := by ring
    rw [hball_rewrite]
    -- Apply `integral_target_eq_integral_abs_det_fderiv_smul` to `eB x hx`
    have hcov := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      (μ := volume) (f := eB x hx) (f' := fun z => fderiv ℝ f z)
      (fun z hz => by
        have hzB : z ∈ B x hx := by rwa [← heB_src x hx]
        have hz_src : z ∈ (e x hx).source := hδ_sub x hx hzB
        have hdiff_f : HasFDerivAt f (fderiv ℝ f z) z :=
          ((he_c2 x hx z hz_src).differentiableAt (by norm_num)).hasFDerivAt
        have heq_loc : (eB x hx : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 z] f :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(e x hx).source, (e x hx).open_source.mem_nhds hz_src,
              fun w hw => he_fun x hx w hw⟩
        exact hdiff_f.congr_of_eventuallyEq heq_loc)
      (fun w => φ (w - y))
    have hsrc_eq : (∫ z in B x hx, |(fderiv ℝ f z).det| • φ (f z - y)) =
        ∫ z in (eB x hx).source, |(fderiv ℝ f z).det| • φ ((eB x hx) z - y) := by
      rw [heB_src x hx]
      refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
      have heval : (eB x hx) z = f z := he_fun x hx z (hδ_sub x hx hz)
      rw [heval]
    rw [hsrc_eq, ← hcov]
    -- Since `ball y r ⊆ (eB x hx).target`, the target integral equals `∫ w, φ (w - y) = 1`
    have hr_le_r2 : r ≤ r₂ x hx := by
      have h1 : r_tgt ≤ r₂ x hx := by
        have := Finset.inf'_le (f := fun z => if hz : z ∈ Zfin then r₂ z hz else 1) hx
        simpa [hx] using this
      exact hr_le_rtgt.trans h1
    have hcompl_tgt : ∀ w ∉ (eB x hx).target, φ (w - y) = 0 := by
      intro w hw
      apply unitBump_eq_zero_of_ge hr_pos
      by_contra hlt
      have hball : w ∈ Metric.ball y (r₂ x hx) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le (lt_of_not_ge hlt) hr_le_r2
      exact hw (hr₂_sub x hx hball)
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_tgt,
      MeasureTheory.integral_sub_right_eq_self (μ := volume) φ y, unitBump_integral hr_pos, mul_one]
    simp [sgn, jacMatrix_det_eq_fderiv_det]
  simp_rw [hball_eval]
  -- Convert `Finset.attach` sum back to `localDegreeOn`
  unfold localDegreeOn
  rw [Int.cast_sum, Finset.sum_attach (s := Zfin)
    (f := fun x => ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℝ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) <;> simp

end RegularValueCoincidence

end AnalyticDegree
end CRNT
