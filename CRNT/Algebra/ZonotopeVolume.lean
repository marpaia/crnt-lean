import CRNT.Algebra.ConvexVolume
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.Sublists

/-!
# Shephard's Zonotope Volume Formula in All Dimensions (Leaf A3)

This module closes the general Lebesgue-volume identification gap of leaf **A3** by proving
**Shephard's formula** for the `n`-dimensional Lebesgue volume of a zonotope in **every
dimension `n`**:

```
vol_n(Z(v₁, …, v_m)) = ∑_{|S| = n} |det(v_{j₁}, …, v_{jₙ})|
```

and, for nonnegative scaling parameters `t : Fin m → ℝ`,

```
vol_n(Z(t₁ v₁, …, t_m v_m)) = zonotopeVolumePolynomial z t.
```

## Proof architecture

1. **General degenerate subspaces** (`volumeI_zonotopeBody_of_subset_properSubmodule`):
   if all generators lie in any proper linear subspace `W < ⊤` of `ℝⁿ`, then the zonotope has
   Lebesgue volume `0` (via `MeasureTheory.Measure.addHaar_submodule`), removing the
   coordinate-hyperplane restriction of `CRNT.Algebra.ConvexVolume`.
2. **Coordinate Cavalieri identity** (`volumeI_add_segmentBody_single`):
   for any convex body `K ⊆ ℝ^{n+1}` and coordinate direction `e_k`, Fubini's theorem
   (`MeasureTheory.volume_preserving_piFinSuccAbove`) and the 1D interval identity
   `vol₁([a, b] + [0, 1]) = vol₁([a, b]) + 1` yield
   `vol_{n+1}(K + [0, e_k]) = vol_{n+1}(K) + vol_n(π_k(K))`.
3. **General-direction Cavalieri identity** (`volumeI_add_segmentBody`):
   for any nonzero generator `w ∈ ℝ^{n+1}` with `w k ≠ 0`, the single-column shear `B` sending
   `e_k ↦ w` and fixing `e_j` (`j ≠ k`) has `det B = w k`.  Applying
   `MeasureTheory.Measure.addHaar_image_linearMap` reduces `vol_{n+1}(K + [0, w])` to
   `vol_{n+1}(K) + |w k| · vol_n(π_k(B⁻¹(K)))`.
4. **Shephard's formula in all dimensions** (`volumeI_zonotopeBody_eq_sum_sublists`,
   `volumeI_zonotopeBody_eq_zonotopeVolumePolynomial`,
   `volumeI_scaledZonotopeBody_eq_zonotopeVolumePolynomial`):
   double induction on `(n, vs)` matches the Cavalieri recurrence against
   `List.sublistsLen`, identifying the Lebesgue volume of any zonotope with the algebraic
   volume polynomial `CRNT.MixedVolume.zonotopeVolumePolynomial`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Pointwise ENNReal Classical
open Set MeasureTheory

namespace CRNT
namespace Geometry

/-! ## 1. Degenerate zonotopes in arbitrary proper subspaces -/

/-- The segment `[0, v]` is contained in any submodule containing `v`. -/
lemma segmentBody_subset_submodule {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ}
    (hv : v ∈ W) : (CRNT.MixedVolume.Zonotope.segmentBody v : Set (Fin n → ℝ)) ⊆ (W : Set _) := by
  refine convexHull_min ?_ W.convex
  rintro x (rfl | rfl)
  · exact W.zero_mem
  · exact hv

/-- A zonotope whose generators lie in a submodule `W` is contained in `W`. -/
theorem zonotopeBody_subset_submodule {n : ℕ} (vs : List (Fin n → ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) (h : ∀ v ∈ vs, v ∈ W) :
    (zonotopeBody vs : Set (Fin n → ℝ)) ⊆ (W : Set _) := by
  induction vs with
  | nil =>
    intro x hx
    have hx0 : x = 0 := by simpa [zonotopeBody] using hx
    subst hx0; exact W.zero_mem
  | cons v vs ih =>
    intro x hx
    rw [zonotopeBody, List.foldr_cons, ConvexBody.coe_add] at hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact W.add_mem (segmentBody_subset_submodule (h v (List.mem_cons_self ..)) ha)
      (ih (fun u hu => h u (List.mem_cons_of_mem v hu)) hb)

/-- **Any zonotope lying in a proper linear subspace of `ℝⁿ` has Lebesgue volume `0`.** -/
theorem volumeI_zonotopeBody_of_subset_properSubmodule {n : ℕ} (vs : List (Fin n → ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) (hW : W ≠ ⊤) (h : ∀ v ∈ vs, v ∈ W) :
    (zonotopeBody vs).volumeI = 0 := by
  have hsub : (zonotopeBody vs : Set (Fin n → ℝ)) ⊆ (W : Set _) :=
    zonotopeBody_subset_submodule vs W h
  have hzero : volume (W : Set (Fin n → ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume W hW
  have hvol : volume (zonotopeBody vs : Set (Fin n → ℝ)) = 0 :=
    measure_mono_null hsub hzero
  rw [ConvexBody.volumeI, hvol, ENNReal.toReal_zero]

/-! ## 2. 1D fiber identity for `[a, b] + [0, 1]` -/

/-- A segment `[0, v]` equals `{ t • v | t ∈ [0, 1] }`. -/
lemma coe_segmentBody_eq_image {n : ℕ} (v : Fin n → ℝ) :
    (CRNT.MixedVolume.Zonotope.segmentBody v : Set (Fin n → ℝ)) =
      (fun t : ℝ => t • v) '' Set.Icc (0 : ℝ) 1 := by
  ext x
  change x ∈ convexHull ℝ ({0, v} : Set (Fin n → ℝ)) ↔ _
  rw [convexHull_pair, segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp⟩

/-- For any compact convex subset `I ⊆ ℝ`, `volume (I + [0, 1]) = volume I + 1` if `I` is
nonempty, and `0` if `I` is empty. -/
lemma volume_add_Icc_zero_one {I : Set ℝ} (hK : IsCompact I) (hC : Convex ℝ I) :
    volume (I + Set.Icc (0 : ℝ) 1) = volume I + if I.Nonempty then 1 else 0 := by
  by_cases hne : I.Nonempty
  · rw [ite_eq_left hne]
    have hbd_below : BddBelow I := hK.bddBelow
    have hbd_above : BddAbove I := hK.bddAbove
    set a := sInf I with ha_def
    set b := sSup I with hb_def
    have ha : a ∈ I := hK.sInf_mem hne
    have hb : b ∈ I := hK.sSup_mem hne
    have hab : a ≤ b := le_csSup hbd_above ha
    have hI_eq : I = Set.Icc a b := by
      apply Set.Subset.antisymm
      · intro x hx; exact ⟨csInf_le hbd_below hx, le_csSup hbd_above hx⟩
      · exact hC.ordConnected.out ha hb
    have hadd_eq : I + Set.Icc (0 : ℝ) 1 = Set.Icc a (b + 1) := by
      rw [hI_eq]
      ext x
      constructor
      · rintro ⟨u, hu, t, ht, rfl⟩
        exact ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩
      · rintro ⟨hx1, hx2⟩
        by_cases hle : x ≤ b
        · exact ⟨x, ⟨hx1, hle⟩, 0, ⟨le_rfl, zero_le_one⟩, add_zero x⟩
        · push Not at hle
          exact ⟨b, ⟨hab, le_rfl⟩, x - b, ⟨by linarith, by linarith⟩, by ring⟩
    rw [hadd_eq, hI_eq, Real.volume_Icc, Real.volume_Icc]
    have hsub : b + 1 - a = (b - a) + 1 := by ring
    rw [hsub, ENNReal.ofReal_add (sub_nonneg.mpr hab) zero_le_one, ENNReal.ofReal_one]
  · rw [ite_eq_right hne, add_zero]
    have hI : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hI, Set.empty_add]

/-! ## 3. Coordinate-direction Cavalieri formula via Fubini -/

/-- The coordinate projection deleting coordinate `k : Fin (n + 1)`. -/
def delCoord {n : ℕ} (k : Fin (n + 1)) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := x (k.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The image of a convex body under a linear map is a convex body. -/
noncomputable def mapConvexBody {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (K : ConvexBody (Fin n → ℝ)) : ConvexBody (Fin m → ℝ) where
  carrier := L '' (K : Set (Fin n → ℝ))
  convex' := K.convex.linear_image L
  isCompact' := K.isCompact'.image L.continuous_of_finiteDimensional
  nonempty' := K.nonempty.image L

@[simp] lemma coe_mapConvexBody {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (K : ConvexBody (Fin n → ℝ)) :
    (mapConvexBody L K : Set (Fin m → ℝ)) = L '' (K : Set (Fin n → ℝ)) := rfl

/-- **Coordinate-direction Cavalieri formula**: for any convex body `K ⊆ ℝ^{n+1}` and any
standard basis vector `e_k = Pi.single k 1`,
`vol_{n+1}(K + [0, e_k]) = vol_{n+1}(K) + vol_n(delCoord k '' K)`. -/
theorem volumeI_add_segmentBody_single {n : ℕ} (K : ConvexBody (Fin (n + 1) → ℝ))
    (k : Fin (n + 1)) :
    (K + CRNT.MixedVolume.Zonotope.segmentBody (Pi.single k 1)).volumeI =
      K.volumeI + (mapConvexBody (delCoord k) K).volumeI := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have he_fst : ∀ x : Fin (n + 1) → ℝ, (e x).1 = x k := fun _ => rfl
  have he_snd : ∀ (x : Fin (n + 1) → ℝ) (j : Fin n), (e x).2 j = x (k.succAbove j) := fun _ _ => rfl
  have he_symm : ∀ (t : ℝ) (y : Fin n → ℝ),
      e.symm (t, y) = k.insertNth (α := fun _ => ℝ) t y := fun _ _ => rfl
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  let K' : ConvexBody (Fin (n + 1) → ℝ) :=
    K + CRNT.MixedVolume.Zonotope.segmentBody (Pi.single k 1)
  have hmeasK : MeasurableSet (e '' (K : Set (Fin (n + 1) → ℝ))) :=
    (e.measurableSet_image).mpr K.isClosed.measurableSet
  have hmeasK' : MeasurableSet (e '' (K' : Set (Fin (n + 1) → ℝ))) :=
    (e.measurableSet_image).mpr K'.isClosed.measurableSet
  have hvolK : volume (K : Set (Fin (n + 1) → ℝ)) =
      (volume.prod volume) (e '' (K : Set (Fin (n + 1) → ℝ))) := by
    rw [← hmp.measure_preimage hmeasK.nullMeasurableSet, e.preimage_image]
  have hvolK' : volume (K' : Set (Fin (n + 1) → ℝ)) =
      (volume.prod volume) (e '' (K' : Set (Fin (n + 1) → ℝ))) := by
    rw [← hmp.measure_preimage hmeasK'.nullMeasurableSet, e.preimage_image]
  have hprod_symm : ∀ (S : Set (ℝ × (Fin n → ℝ))), MeasurableSet S →
      (volume.prod volume) S = ∫⁻ y : Fin n → ℝ, volume {t : ℝ | (t, y) ∈ S} ∂volume := by
    intro S hS
    rw [Measure.prod_apply_symm hS]
    rfl
  rw [hprod_symm _ hmeasK] at hvolK
  rw [hprod_symm _ hmeasK'] at hvolK'
  have hfiber_eq : ∀ y : Fin n → ℝ,
      {t : ℝ | (t, y) ∈ e '' (K' : Set (Fin (n + 1) → ℝ))} =
        {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))} + Set.Icc (0 : ℝ) 1 := by
    intro y
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨x, hx, hxe⟩
      rw [ConvexBody.coe_add, coe_segmentBody_eq_image] at hx
      rcases Set.mem_add.mp hx with ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
      have ha_y : (e a).2 = y := by
        funext j
        have h2 := congrFun (congrArg Prod.snd hxe) j
        rw [he_snd] at h2 ⊢
        simpa [Fin.succAbove_ne] using h2
      have ha_t : (e a).1 + s = t := by
        have h1 := congrArg Prod.fst hxe
        rw [he_fst] at h1 ⊢
        simpa using h1
      refine ⟨(e a).1, ⟨a, ha, Prod.ext rfl ha_y⟩, s, hs, ha_t⟩
    · rintro ⟨u, ⟨a, ha, hae⟩, s, hs, rfl⟩
      refine ⟨a + s • Pi.single k 1, ?_, ?_⟩
      · rw [ConvexBody.coe_add, coe_segmentBody_eq_image]
        exact Set.mem_add.mpr ⟨a, ha, s • Pi.single k 1, ⟨s, hs, rfl⟩, rfl⟩
      · apply Prod.ext
        · have h1 := congrArg Prod.fst hae
          rw [he_fst] at h1 ⊢
          simp [h1]
        · funext j
          have h2 := congrFun (congrArg Prod.snd hae) j
          rw [he_snd] at h2 ⊢
          simp [Fin.succAbove_ne, h2]
  have hfiber_compact : ∀ y : Fin n → ℝ,
      IsCompact {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))} := by
    intro y
    let ins : ℝ → (Fin (n + 1) → ℝ) := fun t => k.insertNth (α := fun _ => ℝ) t y
    have hpre : {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))} =
        ins ⁻¹' (K : Set (Fin (n + 1) → ℝ)) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxeq : x = ins t := by
          have h1 := congrArg e.symm hxe
          rw [e.symm_apply_apply, he_symm] at h1
          exact h1
        rwa [← hxeq]
      · intro h
        refine ⟨ins t, h, ?_⟩
        rw [show ins t = e.symm (t, y) from (he_symm t y).symm, e.apply_symm_apply]
    rw [hpre]
    have hcont : Continuous ins := by
      rw [continuous_pi_iff]
      intro i
      refine k.succAboveCases
        (by simp [ins]; exact continuous_id)
        (fun j => by simp [ins]; exact continuous_const) i
    have hclosed : IsClosed (ins ⁻¹' (K : Set (Fin (n + 1) → ℝ))) := K.isClosed.preimage hcont
    obtain ⟨R, hR⟩ := K.isCompact'.isBounded.subset_closedBall 0
    have hsub : ins ⁻¹' (K : Set (Fin (n + 1) → ℝ)) ⊆ Metric.closedBall (0 : ℝ) R := by
      intro t ht
      have h1 := hR ht
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      have h2 : ‖t‖ ≤ ‖ins t‖ := by
        simpa [ins] using norm_le_pi_norm (ins t) k
      exact h2.trans h1
    exact (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset hclosed hsub
  have hfiber_convex : ∀ y : Fin n → ℝ,
      Convex ℝ {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))} := by
    intro y t₁ ht₁ t₂ ht₂ a b ha hb hab
    rcases ht₁ with ⟨x₁, hx₁, hxe₁⟩
    rcases ht₂ with ⟨x₂, hx₂, hxe₂⟩
    refine ⟨a • x₁ + b • x₂, K.convex hx₁ hx₂ ha hb hab, ?_⟩
    apply Prod.ext
    · have h1 := congrArg Prod.fst hxe₁
      have h2 := congrArg Prod.fst hxe₂
      rw [he_fst] at h1 h2 ⊢
      simp [h1, h2]
    · funext j
      have h1 := congrFun (congrArg Prod.snd hxe₁) j
      have h2 := congrFun (congrArg Prod.snd hxe₂) j
      rw [he_snd] at h1 h2 ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
      calc a * y j + b * y j = (a + b) * y j := (add_mul a b (y j)).symm
        _ = y j := by rw [hab, one_mul]
  have hfiber_nonempty : ∀ y : Fin n → ℝ,
      {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))}.Nonempty ↔
        y ∈ (mapConvexBody (delCoord k) K : Set (Fin n → ℝ)) := by
    intro y
    constructor
    · rintro ⟨t, x, hx, hxe⟩
      refine ⟨x, hx, ?_⟩
      funext j
      exact congrFun (congrArg Prod.snd hxe) j
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x k, x, hx, Prod.ext rfl (funext fun _ => rfl)⟩
  have hvol_eq : volume (K' : Set (Fin (n + 1) → ℝ)) =
      volume (K : Set (Fin (n + 1) → ℝ)) +
        volume (mapConvexBody (delCoord k) K : Set (Fin n → ℝ)) := by
    rw [hvolK', hvolK]
    have hpt : ∀ y : Fin n → ℝ,
        volume {t : ℝ | (t, y) ∈ e '' (K' : Set (Fin (n + 1) → ℝ))} =
          volume {t : ℝ | (t, y) ∈ e '' (K : Set (Fin (n + 1) → ℝ))} +
            (mapConvexBody (delCoord k) K : Set (Fin n → ℝ)).indicator 1 y := by
      intro y
      rw [hfiber_eq y, volume_add_Icc_zero_one (hfiber_compact y) (hfiber_convex y)]
      congr 1
      by_cases hy : y ∈ (mapConvexBody (delCoord k) K : Set (Fin n → ℝ))
      · rw [Set.indicator_of_mem hy, ite_eq_left ((hfiber_nonempty y).mpr hy)]; rfl
      · rw [Set.indicator_of_notMem hy, ite_eq_right (mt (hfiber_nonempty y).mp hy)]
    simp_rw [hpt]
    have hm2 : Measurable (fun y : Fin n → ℝ =>
        (mapConvexBody (delCoord k) K : Set (Fin n → ℝ)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y) :=
      measurable_const.indicator (mapConvexBody (delCoord k) K).isClosed.measurableSet
    rw [lintegral_add_right _ hm2]
    congr 1
    rw [lintegral_indicator_one (mapConvexBody (delCoord k) K).isClosed.measurableSet]
  show (volume (K' : Set (Fin (n + 1) → ℝ))).toReal =
    (volume (K : Set (Fin (n + 1) → ℝ))).toReal +
      (volume (mapConvexBody (delCoord k) K : Set (Fin n → ℝ))).toReal
  rw [hvol_eq]
  exact ENNReal.toReal_add K.isCompact'.measure_ne_top
    (mapConvexBody (delCoord k) K).isCompact'.measure_ne_top

/-! ## 4. Single-column shear and general-direction Cavalieri formula -/

/-- The single-column shear sending `e_k ↦ w` and fixing `e_j` for `j ≠ k`. -/
def shearLin {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := x + (x k) • (w - Pi.single k 1)
  map_add' x y := by funext i; simp; ring
  map_smul' c x := by funext i; simp; ring

/-- The explicit inverse of `shearLin k w` when `w k ≠ 0`. -/
noncomputable def shearInv {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun v i := if i = k then v k / w k else v i - (v k / w k) * w i
  map_add' u v := by
    funext i; by_cases hi : i = k
    · simp [hi, add_div]
    · simp [hi, add_div]; ring
  map_smul' c v := by
    funext i; by_cases hi : i = k
    · simp [hi, mul_div_assoc]
    · simp [hi, mul_div_assoc]; ring

/-- The projection `π_k ∘ shearInv k w : ℝ^{n+1} →ₗ ℝ^n`. -/
noncomputable def projAlong {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (delCoord k).comp (shearInv k w)

@[simp] lemma projAlong_apply {n : ℕ} (k : Fin (n + 1)) (w v : Fin (n + 1) → ℝ) (j : Fin n) :
    projAlong k w v j = v (k.succAbove j) - (v k / w k) * w (k.succAbove j) := by
  simp [projAlong, delCoord, shearInv, Fin.succAbove_ne]

lemma shearLin_single {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    shearLin k w (Pi.single k 1) = w := by
  funext i; by_cases hi : i = k <;> simp [shearLin, hi]

lemma shearLin_shearInv {n : ℕ} (k : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : w k ≠ 0)
    (v : Fin (n + 1) → ℝ) : shearLin k w (shearInv k w v) = v := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [shearLin, shearInv]; field_simp; ring
  · simp [shearLin, shearInv, hi]

lemma shearInv_shearLin {n : ℕ} (k : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : w k ≠ 0)
    (x : Fin (n + 1) → ℝ) : shearInv k w (shearLin k w x) = x := by
  funext i
  have hk : shearLin k w x k = x k * w k := by simp [shearLin]; ring
  by_cases hi : i = k
  · subst hi; simp [shearInv, hk, mul_div_cancel_right₀ _ hw]
  · simp [shearInv, hi, shearLin]
    have h1 : x k + x k * (w k - 1) = x k * w k := by ring
    rw [h1, mul_div_cancel_right₀ _ hw]; ring

/-- The determinant of `shearLin k w` equals `w k`. -/
theorem det_shearLin {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    LinearMap.det (shearLin k w) = w k := by
  rw [← LinearMap.det_toMatrix' (shearLin k w)]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.updateCol (1 : Matrix _ _ ℝ) k w
  have hmat : LinearMap.toMatrix' (shearLin k w) = M := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    by_cases hj : j = k
    · subst hj
      simp [M, shearLin_single, Matrix.updateCol_self]
    · simp only [M, shearLin, Matrix.updateCol_ne hj, Matrix.one_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hjk : Pi.single (M := fun _ => ℝ) j (1 : ℝ) k = 0 := by
        simp [Ne.symm hj]
      rw [hjk, zero_mul, add_zero, Pi.single_apply]
  rw [hmat, Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n + 1)))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
    rw [Finset.prod_eq_single k]
    · simp [M, Matrix.updateCol_self]
    · intro j _ hj; simp [M, Matrix.updateCol_ne hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro σ _ hσ
    suffices hprod : ∏ j : Fin (n + 1), M (σ j) j = 0 by rw [hprod, smul_zero]
    have hex : ∃ j : Fin (n + 1), j ≠ k ∧ σ j ≠ j := by
      by_contra hall
      push Not at hall
      apply hσ
      apply Equiv.ext
      intro j
      change σ j = j
      by_cases hj : j = k
      · rw [hj]
        by_contra hne
        have hfix : σ (σ k) = σ k := hall (σ k) hne
        exact hne (σ.injective hfix)
      · exact hall j hj
    obtain ⟨j, hj, hσj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [M, Matrix.updateCol_ne hj, hσj]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- **General-direction Cavalieri formula**: for any convex body `K ⊆ ℝ^{n+1}` and any
`w ∈ ℝ^{n+1}` with `w k ≠ 0`,
`vol_{n+1}(K + [0, w]) = vol_{n+1}(K) + |w k| · vol_n(projAlong k w '' K)`. -/
theorem volumeI_add_segmentBody {n : ℕ} (K : ConvexBody (Fin (n + 1) → ℝ))
    (k : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : w k ≠ 0) :
    (K + CRNT.MixedVolume.Zonotope.segmentBody w).volumeI =
      K.volumeI + |w k| * (mapConvexBody (projAlong k w) K).volumeI := by
  let K0 : ConvexBody (Fin (n + 1) → ℝ) := mapConvexBody (shearInv k w) K
  have hB_img : ∀ E : Set (Fin (n + 1) → ℝ),
      volume (shearLin k w '' E) = ENNReal.ofReal |w k| * volume E := by
    intro E
    rw [Measure.addHaar_image_linearMap, det_shearLin]
  have hK_eq : (K : Set (Fin (n + 1) → ℝ)) = shearLin k w '' (K0 : Set (Fin (n + 1) → ℝ)) := by
    ext x
    simp only [K0, coe_mapConvexBody, Set.mem_image]
    constructor
    · intro hx; exact ⟨shearInv k w x, ⟨x, hx, rfl⟩, shearLin_shearInv k hw x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [shearLin_shearInv k hw y]
  have hK_add_eq : ((K + CRNT.MixedVolume.Zonotope.segmentBody w : ConvexBody _) : Set _) =
      shearLin k w '' ((K0 + CRNT.MixedVolume.Zonotope.segmentBody (Pi.single k 1) : ConvexBody _) :
        Set _) := by
    ext x
    simp only [ConvexBody.coe_add, coe_segmentBody_eq_image, Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨shearInv k w a + t • Pi.single k 1, ?_, ?_⟩
      · exact ⟨shearInv k w a, ⟨a, ha, rfl⟩, t • Pi.single k 1, ⟨t, ht, rfl⟩, rfl⟩
      · rw [map_add, map_smul, shearLin_shearInv k hw a, shearLin_single]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a, ha, t • w, ⟨t, ht, rfl⟩, ?_⟩
      rw [map_add, map_smul, shearLin_shearInv k hw a, shearLin_single]
  have hvol_K : K.volumeI = |w k| * K0.volumeI := by
    show (volume (K : Set (Fin (n + 1) → ℝ))).toReal =
      |w k| * (volume (K0 : Set (Fin (n + 1) → ℝ))).toReal
    rw [hK_eq, hB_img, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hvol_K_add : (K + CRNT.MixedVolume.Zonotope.segmentBody w).volumeI =
      |w k| * (K0 + CRNT.MixedVolume.Zonotope.segmentBody (Pi.single k 1)).volumeI := by
    show (volume ((K + CRNT.MixedVolume.Zonotope.segmentBody w :
        ConvexBody (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))).toReal =
      |w k| * (volume ((K0 + CRNT.MixedVolume.Zonotope.segmentBody (Pi.single k 1) :
        ConvexBody (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))).toReal
    rw [hK_add_eq, hB_img, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hproj_eq : mapConvexBody (delCoord k) K0 = mapConvexBody (projAlong k w) K := by
    ext y
    simp only [K0, coe_mapConvexBody, projAlong, LinearMap.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨shearInv k w x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hvol_K_add, volumeI_add_segmentBody_single K0 k, mul_add, ← hvol_K, hproj_eq]

/-- Linear image of a zonotope is the zonotope of the linearly mapped generators. -/
lemma mapConvexBody_zonotopeBody {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (vs : List (Fin n → ℝ)) :
    mapConvexBody L (zonotopeBody vs) = zonotopeBody (vs.map L) := by
  induction vs with
  | nil =>
    ext x
    simp [zonotopeBody, mapConvexBody]
  | cons v vs ih =>
    have hcons : zonotopeBody (v :: vs) = CRNT.MixedVolume.Zonotope.segmentBody v + zonotopeBody vs := rfl
    have hcons' : zonotopeBody ((v :: vs).map L) =
        CRNT.MixedVolume.Zonotope.segmentBody (L v) + zonotopeBody (vs.map L) := rfl
    rw [hcons, hcons']
    ext x
    simp only [coe_mapConvexBody, ConvexBody.coe_add, coe_segmentBody_eq_image,
      Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, b, hb, rfl⟩, rfl⟩
      refine ⟨t • L v, ⟨t, ht, rfl⟩, L b, ?_, by rw [map_add, map_smul]⟩
      have hmem : L b ∈ (mapConvexBody L (zonotopeBody vs) : Set (Fin m → ℝ)) := ⟨b, hb, rfl⟩
      rwa [ih] at hmem
    · rintro ⟨_, ⟨t, ht, rfl⟩, y, hy, rfl⟩
      have hmem : y ∈ (mapConvexBody L (zonotopeBody vs) : Set (Fin m → ℝ)) := by rwa [ih]
      rcases hmem with ⟨b, hb, rfl⟩
      exact ⟨t • v + b, ⟨t • v, ⟨t, ht, rfl⟩, b, hb, rfl⟩, by rw [map_add, map_smul]⟩

/-! ## 5. Determinant reduction and Shephard's formula in all dimensions -/

/-- Determinant reduction under `projAlong k w`:
`|det(w, v₁, …, vₙ)| = |w k| · |det(projAlong k w v₁, …, projAlong k w vₙ)|`. -/
theorem absDet_cons_eq_mul_projAlong {n : ℕ} (k : Fin (n + 1)) {w : Fin (n + 1) → ℝ}
    (hw : w k ≠ 0) (vs : List (Fin (n + 1) → ℝ)) :
    CRNT.MixedVolume.absDet (w :: vs) = |w k| * CRNT.MixedVolume.absDet (vs.map (projAlong k w)) := by
  by_cases hlen : vs.length = n
  · have hlen1 : (w :: vs).length = n + 1 := by simp [hlen]
    have hlen2 : (vs.map (projAlong k w)).length = n := by simp [hlen]
    rw [CRNT.MixedVolume.absDet, ite_eq_left hlen1, CRNT.MixedVolume.absDet, ite_eq_left hlen2]
    let M0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      CRNT.MixedVolume.columnMatrix (Pi.single k 1 :: vs.map (shearInv k w))
    have hfac : CRNT.MixedVolume.columnMatrix (w :: vs) =
        LinearMap.toMatrix' (shearLin k w) * M0 := by
      ext i j
      rw [Matrix.mul_apply]
      have hcol : ∀ u : Fin (n + 1) → ℝ,
          ∑ r : Fin (n + 1), LinearMap.toMatrix' (shearLin k w) i r * u r = shearLin k w u i := by
        intro u
        have := congrFun (LinearMap.toMatrix'_mulVec (shearLin k w) u) i
        simpa [Matrix.mulVec, dotProduct] using this
      rw [show (∑ r : Fin (n + 1), LinearMap.toMatrix' (shearLin k w) i r * M0 r j) =
          shearLin k w ((Pi.single k 1 :: vs.map (shearInv k w)).getD j.val 0) i from hcol _]
      cases j using Fin.cases with
      | zero =>
        simp [CRNT.MixedVolume.columnMatrix, shearLin_single]
      | succ j' =>
        have hj' : j'.val < vs.length := by omega
        have hj'm : j'.val < (vs.map (shearInv k w)).length := by simp [hj']
        simp only [CRNT.MixedVolume.columnMatrix, Fin.val_succ, List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj'm,
          List.getElem_map, shearLin_shearInv k hw]
    rw [hfac, Matrix.det_mul, LinearMap.det_toMatrix', det_shearLin, abs_mul]
    congr 1
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single k]
    · have h0 : M0 k 0 = 1 := by simp [M0, CRNT.MixedVolume.columnMatrix]
      rw [h0, mul_one]
      have hsub : M0.submatrix k.succAbove Fin.succ =
          CRNT.MixedVolume.columnMatrix (vs.map (projAlong k w)) := by
        ext i j
        have hj : j.val < vs.length := by omega
        simp only [Matrix.submatrix_apply, M0, CRNT.MixedVolume.columnMatrix, Fin.val_succ,
          List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
          List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
        rfl
      rw [hsub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    · intro i _ hi
      have h0 : M0 i 0 = 0 := by
        simp [M0, CRNT.MixedVolume.columnMatrix, Pi.single_eq_of_ne hi]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  · have hlen1 : (w :: vs).length ≠ n + 1 := by simp [hlen]
    have hlen2 : (vs.map (projAlong k w)).length ≠ n := by simp [hlen]
    rw [CRNT.MixedVolume.absDet, ite_eq_right hlen1, CRNT.MixedVolume.absDet, ite_eq_right hlen2,
      mul_zero]

/-- If `w = 0`, `absDet (w :: vs) = 0`. -/
lemma absDet_cons_zero {n : ℕ} (vs : List (Fin (n + 1) → ℝ)) :
    CRNT.MixedVolume.absDet ((0 : Fin (n + 1) → ℝ) :: vs) = 0 := by
  by_cases hlen : vs.length = n
  · have hlen1 : ((0 : Fin (n + 1) → ℝ) :: vs).length = n + 1 := by simp [hlen]
    rw [CRNT.MixedVolume.absDet, ite_eq_left hlen1]
    have hcol0 : ∀ i : Fin (n + 1),
        CRNT.MixedVolume.columnMatrix ((0 : Fin (n + 1) → ℝ) :: vs) i 0 = 0 := by
      intro i; simp [CRNT.MixedVolume.columnMatrix]
    rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol0, abs_zero]
  · rw [CRNT.MixedVolume.absDet, ite_eq_right (by simp [hlen])]

/-- Helper: `sublistsLen` commutes with `List.map`. -/
lemma sublistsLen_map_eq {α β : Type*} (f : α → β) :
    ∀ (k : ℕ) (l : List α), (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f)
  | 0, l => by simp [List.sublistsLen_zero]
  | k + 1, [] => by simp
  | k + 1, a :: l => by
    simp only [List.map_cons, List.sublistsLen_succ_cons, List.map_append, List.map_map,
      sublistsLen_map_eq f (k + 1) l, sublistsLen_map_eq f k l]
    rfl

/-- **Shephard's zonotope volume formula in all dimensions `n` (list form):**
The `n`-dimensional Lebesgue volume of the zonotope spanned by `vs` equals the sum of
`|det|` over all `n`-element sublists of `vs`. -/
theorem volumeI_zonotopeBody_eq_sum_sublists :
    ∀ (n : ℕ) (vs : List (Fin n → ℝ)),
      (zonotopeBody vs).volumeI = ((vs.sublistsLen n).map CRNT.MixedVolume.absDet).sum
  | 0, vs => by
    have hsub : vs.sublistsLen 0 = [[]] := List.sublistsLen_zero vs
    rw [hsub]
    have habs : CRNT.MixedVolume.absDet ([] : List (Fin 0 → ℝ)) = 1 := by
      rw [CRNT.MixedVolume.absDet, ite_eq_left (by simp), Matrix.det_isEmpty, abs_one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, habs]
    have htop : (zonotopeBody vs : Set (Fin 0 → ℝ)) = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]; exact mem_zonotopeBody_zero vs
    rw [ConvexBody.volumeI, htop]
    have huniv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ : Fin 0 => volume) from rfl,
        Measure.pi_univ]
      simp
    rw [huniv, ENNReal.toReal_one]
  | n + 1, [] => by
    simp only [List.sublistsLen_succ_nil, List.map_nil, List.sum_nil]
    have h0 : (zonotopeBody ([] : List (Fin (n + 1) → ℝ))) = pointBody 0 := by
      ext x; change x ∈ ({0} : Set (Fin (n + 1) → ℝ)) ↔ x ∈ ({0} : Set (Fin (n + 1) → ℝ)); rfl
    rw [h0, volumeI_pointBody 0 (Nat.succ_pos n)]
  | n + 1, w :: ws => by
    have hrec : (w :: ws).sublistsLen (n + 1) =
        ws.sublistsLen (n + 1) ++ (ws.sublistsLen n).map (List.cons w) :=
      List.sublistsLen_succ_cons n w ws
    rw [hrec, List.map_append, List.sum_append]
    have hfold : zonotopeBody (w :: ws) =
        zonotopeBody ws + CRNT.MixedVolume.Zonotope.segmentBody w := by
      change CRNT.MixedVolume.Zonotope.segmentBody w + zonotopeBody ws =
        zonotopeBody ws + CRNT.MixedVolume.Zonotope.segmentBody w
      exact add_comm _ _
    rw [hfold]
    by_cases hw : w = 0
    · subst hw
      have hseg0 : CRNT.MixedVolume.Zonotope.segmentBody (0 : Fin (n + 1) → ℝ) = 0 := by
        ext x; simp [coe_segmentBody_eq_image]
      rw [hseg0, add_zero, volumeI_zonotopeBody_eq_sum_sublists (n + 1) ws]
      have hz : (((ws.sublistsLen n).map (List.cons 0)).map CRNT.MixedVolume.absDet).sum = 0 := by
        rw [List.map_map]
        exact List.sum_eq_zero (by
          intro x hx; rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact absDet_cons_zero l)
      rw [hz, add_zero]
    · have hex : ∃ k : Fin (n + 1), w k ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      obtain ⟨k, hk⟩ := hex
      rw [volumeI_add_segmentBody (zonotopeBody ws) k hk,
        volumeI_zonotopeBody_eq_sum_sublists (n + 1) ws,
        mapConvexBody_zonotopeBody (projAlong k w) ws,
        volumeI_zonotopeBody_eq_sum_sublists n (ws.map (projAlong k w))]
      congr 1
      rw [sublistsLen_map_eq, List.map_map, List.map_map]
      have hmul : ∀ (c : ℝ) (l : List ℝ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons a t ih => simp [mul_add, ih]
      rw [hmul, List.map_map]
      congr 1
      refine List.map_congr_left fun sub _ => ?_
      simp only [Function.comp_apply]
      exact (absDet_cons_eq_mul_projAlong k hk sub).symm

/-! ## 6. Identification with `zonotopeVolumePolynomial` -/

/-- Helper: every list of positive elements of `Fin (m + 1)` with `Pairwise (· < ·)` lifts
along `Fin.succ` to a `Pairwise (· < ·)` list in `Fin m`. -/
lemma exists_map_succ_of_pos {m : ℕ} :
    ∀ {l : List (Fin (m + 1))}, (∀ x ∈ l, (0 : Fin (m + 1)) < x) → l.Pairwise (· < ·) →
      ∃ l' : List (Fin m), l = l'.map Fin.succ ∧ l'.Pairwise (· < ·)
  | [], _, _ => ⟨[], rfl, List.Pairwise.nil⟩
  | a :: l, hpos, hp => by
    have ha0 : 0 < a := hpos a (List.mem_cons_self ..)
    obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ha0)
    obtain ⟨l', rfl, hp'⟩ := exists_map_succ_of_pos
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (List.pairwise_cons.mp hp).2
    refine ⟨a' :: l', rfl, List.pairwise_cons.mpr ⟨?_, hp'⟩⟩
    intro b hb
    have hlt := (List.pairwise_cons.mp hp).1 b.succ (List.mem_map_of_mem hb)
    exact Fin.succ_lt_succ_iff.mp hlt

/-- Any strictly increasing list of elements of `Fin m` is a sublist of `List.finRange m`. -/
lemma sublist_finRange_of_pairwise_lt :
    ∀ {m : ℕ} {l : List (Fin m)}, l.Pairwise (· < ·) → List.Sublist l (List.finRange m)
  | 0, [], _ => List.Sublist.slnil
  | 0, a :: _, _ => Fin.elim0 a
  | m + 1, [], _ => List.nil_sublist _
  | m + 1, a :: l, hp => by
    rw [List.finRange_succ]
    cases a using Fin.cases with
    | zero =>
      obtain ⟨l', rfl, hp'⟩ := exists_map_succ_of_pos
        (List.pairwise_cons.mp hp).1 (List.pairwise_cons.mp hp).2
      exact List.Sublist.cons_cons 0 ((sublist_finRange_of_pairwise_lt hp').map Fin.succ)
    | succ a' =>
      have hall_pos : ∀ x ∈ a'.succ :: l, (0 : Fin (m + 1)) < x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Fin.succ_pos a'
        · exact (Fin.succ_pos a').trans ((List.pairwise_cons.mp hp).1 x hx')
      obtain ⟨l', hl', hp'⟩ := exists_map_succ_of_pos hall_pos hp
      rw [hl']
      exact List.Sublist.cons 0 ((sublist_finRange_of_pairwise_lt hp').map Fin.succ)

/-- A `Pairwise (· < ·)` list equals `Finset.sort` of its `toFinset`. -/
lemma eq_finsetSorted_of_pairwise_lt {m : ℕ} {l : List (Fin m)} (h : l.Pairwise (· < ·)) :
    CRNT.MixedVolume.finsetSorted l.toFinset = l := by
  unfold CRNT.MixedVolume.finsetSorted
  have hnd : l.Nodup := h.imp ne_of_lt
  have hperm : List.Perm (l.toFinset.sort (· ≤ ·)) l :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => by
      simp [Finset.mem_sort, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) (h.imp le_of_lt)

/-- `List.sublistsLen n (List.finRange m)` lists the sorted `n`-element subsets of `Fin m`. -/
lemma sublistsLen_finRange_eq_powersetCard (m n : ℕ) :
    ((List.finRange m).sublistsLen n).toFinset =
      ((Finset.univ : Finset (Fin m)).powersetCard n).image CRNT.MixedVolume.finsetSorted := by
  ext l
  simp only [List.mem_toFinset, List.mem_sublistsLen, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hsub, hlen⟩
    have hsorted : l.Pairwise (· < ·) := (List.pairwise_lt_finRange m).sublist hsub
    have hnd : l.Nodup := hsorted.imp ne_of_lt
    refine ⟨l.toFinset, ?_, eq_finsetSorted_of_pairwise_lt hsorted⟩
    rw [List.toFinset_card_of_nodup hnd, hlen]
  · rintro ⟨S, hcard, rfl⟩
    unfold CRNT.MixedVolume.finsetSorted
    refine ⟨?_, by rw [Finset.length_sort, hcard]⟩
    have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    have hlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    exact sublist_finRange_of_pairwise_lt hlt

/-- `sublistsLen n l` has no duplicates whenever `l` has no duplicates. -/
lemma nodup_sublistsLen {α : Type*} :
    ∀ (n : ℕ) {l : List α}, l.Nodup → (l.sublistsLen n).Nodup
  | 0, l, _ => by simp [List.sublistsLen_zero]
  | n + 1, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.sublistsLen_succ_cons, List.nodup_append]
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have hl : l.Nodup := (List.nodup_cons.mp h).2
    refine ⟨nodup_sublistsLen (n + 1) hl,
      (nodup_sublistsLen n hl).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro s hs t ht heq
    subst heq
    rcases List.mem_map.mp ht with ⟨u, _, rfl⟩
    have hsub := (List.mem_sublistsLen.mp hs).1
    exact ha (hsub.subset (List.mem_cons_self ..))

/-- **Shephard's formula in `zonotopeVolumePolynomial` form (unit parameters):**
For any `m` generators `z : Fin m → Fin n → ℝ`, the `n`-dimensional Lebesgue volume of
`zonotopeBody (List.ofFn z)` equals `zonotopeVolumePolynomial z (fun _ => 1)`. -/
theorem volumeI_zonotopeBody_eq_zonotopeVolumePolynomial {n m : ℕ} (z : Fin m → Fin n → ℝ) :
    (zonotopeBody (List.ofFn z)).volumeI =
      CRNT.MixedVolume.zonotopeVolumePolynomial z (fun _ => 1) := by
  classical
  rw [volumeI_zonotopeBody_eq_sum_sublists n (List.ofFn z),
    List.ofFn_eq_map, sublistsLen_map_eq, List.map_map]
  have hnd : ((List.finRange m).sublistsLen n).Nodup :=
    nodup_sublistsLen n (List.nodup_finRange m)
  have hsum : (((List.finRange m).sublistsLen n).map (CRNT.MixedVolume.absDet ∘ List.map z)).sum =
      ∑ l ∈ ((List.finRange m).sublistsLen n).toFinset, CRNT.MixedVolume.absDet (l.map z) := by
    rw [← List.sum_toFinset _ hnd]; rfl
  rw [hsum, sublistsLen_finRange_eq_powersetCard m n]
  rw [Finset.sum_image]
  · unfold CRNT.MixedVolume.zonotopeVolumePolynomial CRNT.MixedVolume.absDetFinset
    refine Finset.sum_congr rfl fun S _ => by simp
  · intro S₁ _ S₂ _ h
    have := congrArg List.toFinset h
    simpa [CRNT.MixedVolume.finsetSorted] using this

/-- **General Lebesgue-volume identification of the zonotope volume polynomial:**
For any generators `z : Fin m → Fin n → ℝ` and any nonnegative scaling parameters `t : Fin m → ℝ`,
the `n`-dimensional Lebesgue volume of the scaled zonotope `∑ⱼ [0, tⱼ zⱼ]` equals
`zonotopeVolumePolynomial z t`. -/
theorem volumeI_scaledZonotopeBody_eq_zonotopeVolumePolynomial {n m : ℕ}
    (z : Fin m → Fin n → ℝ) (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j) :
    (zonotopeBody (List.ofFn fun j => t j • z j)).volumeI =
      CRNT.MixedVolume.zonotopeVolumePolynomial z t := by
  classical
  rw [volumeI_zonotopeBody_eq_zonotopeVolumePolynomial (fun j => t j • z j)]
  unfold CRNT.MixedVolume.zonotopeVolumePolynomial CRNT.MixedVolume.absDetFinset
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.prod_const_one, one_mul]
  have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
  have hlen : (CRNT.MixedVolume.finsetSorted S).length = n := by
    rw [CRNT.MixedVolume.finsetSorted, Finset.length_sort, hcard]
  rw [CRNT.MixedVolume.absDet, ite_eq_left (by simp [hlen]),
    CRNT.MixedVolume.absDet, ite_eq_left (by simp [hlen])]
  let s : Fin n → Fin m := fun j => (CRNT.MixedVolume.finsetSorted S)[j.val]'(by omega)
  have hmat : CRNT.MixedVolume.columnMatrix ((CRNT.MixedVolume.finsetSorted S).map fun j => t j • z j) =
      CRNT.MixedVolume.columnMatrix ((CRNT.MixedVolume.finsetSorted S).map z) *
        Matrix.diagonal (fun j : Fin n => t (s j)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [CRNT.MixedVolume.columnMatrix]
    have hj : j.val < (CRNT.MixedVolume.finsetSorted S).length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    simp only [Pi.smul_apply, smul_eq_mul, s]
    exact mul_comm _ _
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, abs_mul, mul_comm]
  congr 1
  have hprod : ∏ j : Fin n, t (s j) = ∏ j ∈ S, t j := by
    have hbij : (Finset.univ : Finset (Fin n)).image s = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (Finset.mem_sort (α := Fin m) (· ≤ ·)).mp (List.getElem_mem _)
      · intro hx
        have hmem : x ∈ CRNT.MixedVolume.finsetSorted S := (Finset.mem_sort _).mpr hx
        rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
        exact ⟨⟨i, by omega⟩, rfl⟩
    have hinj : Function.Injective s := by
      intro i j hij
      have hnd : (CRNT.MixedVolume.finsetSorted S).Nodup := S.sort_nodup (· ≤ ·)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    rw [← hbij, Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [hprod, abs_of_nonneg (Finset.prod_nonneg fun j _ => ht j)]

/-- **Explicit determinant bound on the Lebesgue volume of a circuit Newton polytope in all
dimensions `n`.** -/
theorem volumeI_circuitNewtonPolytope_le_absDet {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    (CRNT.MixedVolume.circuitNewtonPolytope E).volumeI ≤ |E.det| := by
  have h1 := volumeI_circuitNewtonPolytope_le E
  have h2 := volumeI_zonotopeBody_eq_zonotopeVolumePolynomial (fun k : Fin n => E k)
  have hpoly : CRNT.MixedVolume.zonotopeVolumePolynomial (fun k : Fin n => E k) (fun _ => 1) =
      |E.det| := by
    classical
    unfold CRNT.MixedVolume.zonotopeVolumePolynomial CRNT.MixedVolume.absDetFinset
    have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      simpa using Finset.card_eq_iff_eq_univ S
    rw [hpc, Finset.sum_singleton, Finset.prod_const_one, one_mul]
    have hsort : CRNT.MixedVolume.finsetSorted (Finset.univ : Finset (Fin n)) = List.finRange n := by
      have hto : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
        ext i; simp
      rw [← hto]
      exact eq_finsetSorted_of_pairwise_lt (List.pairwise_lt_finRange n)
    rw [hsort, CRNT.MixedVolume.absDet, ite_eq_left (by simp)]
    have hmat : CRNT.MixedVolume.columnMatrix ((List.finRange n).map fun k : Fin n => E k) =
        E.transpose := by
      ext i j
      simp only [CRNT.MixedVolume.columnMatrix, Matrix.transpose_apply]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      rfl
    rw [hmat, Matrix.det_transpose]
  linarith

end Geometry
end CRNT
