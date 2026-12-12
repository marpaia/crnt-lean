import CRNT.Geometry.ZeroSeparatingInduction
import CRNT.Geometry.FaithfulCurve
import CRNT.Geometry.ConeFace
import CRNT.Geometry.FiniteConeClosed
import Mathlib.Geometry.Convex.Cone.DualFinite
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fan refinement and faithful transfer to a coarser fan

A ruled patch aligned simultaneously to several attracting directions has no surface normal once
those directions span the ambient space, which first occurs in dimension four
(`ZeroSeparatingInduction.over_determined_in_dim_four`). Craciun's faithful blueprint controls which
fan cones constrain a normal at each smooth point. This module proves that admissibility transfers
from a supplied fine cell to a containing coarse cell, and that an explicitly supplied constraint
family of cardinality below `finrank` admits a nonzero orthogonal normal. It does not construct the
blueprint subdivision or prove that its local patches satisfy that cardinality bound.

This module provides the transfer and finite-refinement engines:

* the **faithful-transfer engine** — admissibility for a finer cell transfers to the containing coarse
  cell, so the finer surface's normals are admissible for the coarse fan; and

* the **finite common-refinement engine** — a finite list of supplied fans can be intersected
  successively, preserving the fan axioms and dual finite generation of every cell; and

* the **projection coverage step** — images of a complete fan cover the target of a surjective
  linear map, and images of finitely generated cells are exact finitely generated cones;

* the **one-dimensional projection step** — a finite half-space description remains finite under
  projection when each fiber is a translate of a single kernel direction and a linear section is
  supplied;

* the **conditional feasibility lemma** — a supplied patch with fewer than `finrank ℝ E` active
  attracting directions admits a valid surface normal.

* the **central-arrangement fan engine** — the family of all weak sign/equality cells for a finite
  set of hyperplane normals is a complete polyhedral fan, with exposed-face closure from finite
  Farkas decomposition; and

* the **conditional arrangement-refinement engine** — for any supplied covering polyhedral fan
  whose cells have finite dual representations, the arrangement of the union of those normals
  refines the fan;

## Contents

* `Refines F' F` — the refinement relation: every cell of `F'` is contained (as a set) in some cell
  of `F`.

* `attractsToward_coarse_of_fine` — a normal admissible for a finer cell `C' ⊆ C` is admissible for
  the coarse cell `C` (`Faithful.AttractsToward` is monotone under cell containment).

* `coneDual_coarse_subset_halfPlane_of_fine_mem` — consequently the coarse cell's toric-field polar
  `coneDual C` lies in the normal's region-side half-plane `{y | 0 ≤ ⟪n, y⟫_ℝ}`: a fine-admissible
  normal makes the coarse field inward.

* `exists_coarse_cell_of_refines` — packaged over `Refines`: a normal admissible for a cell of the
  refinement is admissible for some cell of the coarse fan.

* `exists_patch_normal_of_card_lt_finrank` — an explicitly indexed patch with fewer than
  `finrank ℝ E` attracting-direction constraints admits a nonzero orthogonal surface normal.


## Scope

This module proves the refinement relation, the faithful-transfer of admissibility (and of field
inwardness) from fine to coarse cells, finite common-refinement closure for supplied polyhedral fans
with dual-finitely-generated cells, and coverage of the closed-cone image family under a surjective
linear map. It also proves that split projections with a one-dimensional kernel preserve finite
dual representations, that a finite central hyperplane arrangement gives a polyhedral fan covering
the ambient space, and that its arrangement refines any supplied covering cone family with
dual-finitely-generated cells. In particular, the arrangement refines the projected image family of
a complete polyhedral fan under such a projection, yielding a complete polyhedral fan refinement
with dual-finitely-generated cells; this does not establish that the image family itself is a fan. The
faithful blueprint, its patch decomposition, and the analysis matching per-patch attracting
directions remain separate constructions.

Depends on: `CRNT.Geometry.ZeroSeparatingInduction`,
`CRNT.Geometry.FaithfulCurve`.
-/

namespace CRNT

namespace FanRefinement

open scoped InnerProductSpace
open CRNT.Faithful ZeroSeparatingInduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The refinement relation.** `F'` refines `F` when every cell of `F'` is contained, as a set, in
some cell of `F`: each coarse cell is subdivided into finer cells, so the finer fan resolves the
coarse one. -/
def Refines [CompleteSpace E] (F' F : Fan E) : Prop :=
  ∀ C' ∈ F', ∃ C ∈ F, (C' : Set E) ⊆ (C : Set E)

/-- The actual common-face condition for a fan: every pairwise intersection is an exposed face of
both incident cones. `IsPolyhedralFan.inter_common` records only the set equality to a fan cell;
this stronger property is needed when transferring local toric-field polars across a wall. -/
def HasExposedCommonFaces [CompleteSpace E] (F : Fan E) : Prop :=
  ∀ C ∈ F, ∀ D ∈ F, ∃ G ∈ F,
    (G : Set E) = (C : Set E) ∩ (D : Set E) ∧
      IsExposedFaceOf G C ∧ IsExposedFaceOf G D

/-- Compact subsets of an open set have a uniform positive ball margin. -/
theorem IsCompact.exists_pos_uniform_ball_subset {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ x ∈ K, Metric.ball x δ ⊆ U := by
  classical
  by_cases hKempty : K = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact (hKempty ▸ hx).elim
  have hlocal : ∀ x ∈ K, ∃ r > 0, Metric.ball x (2 * r) ⊆ U := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU hx))
    refine ⟨r / 2, half_pos hr, ?_⟩
    intro y hy
    apply hball
    have hy' : dist y x < r := by
      simpa only [Metric.mem_ball, show 2 * (r / 2) = r by ring] using hy
    exact Metric.mem_ball.mpr hy'
  let radius : K → ℝ := fun x => Classical.choose (hlocal x.1 x.2)
  have hradius_pos (x : K) : 0 < radius x := (Classical.choose_spec (hlocal x.1 x.2)).1
  have hlocal_ball (x : K) : Metric.ball x.1 (2 * radius x) ⊆ U :=
    (Classical.choose_spec (hlocal x.1 x.2)).2
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (radius x) := by
    intro x hx
    have hxball : x ∈ Metric.ball x (radius ⟨x, hx⟩) :=
      Metric.mem_ball_self (hradius_pos ⟨x, hx⟩)
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxball⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (radius x)) (fun x => Metric.isOpen_ball) hcover
  have hsne : s.Nonempty := by
    by_contra h
    have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hKempty' : K = ∅ := by
      ext x
      constructor
      · intro hx
        have hxcover := hs hx
        simp [hsempty] at hxcover
      · simp
    exact hKempty hKempty'
  let radii := s.image radius
  have hradii : radii.Nonempty := Finset.image_nonempty.mpr hsne
  let δ := radii.min' hradii
  have hδ : 0 < δ := by
    obtain ⟨x, hx, hxδ⟩ := Finset.mem_image.mp (Finset.min'_mem radii hradii)
    change 0 < radii.min' hradii
    rw [← hxδ]
    exact hradius_pos x
  refine ⟨δ, hδ, ?_⟩
  intro x hx z hz
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hδy : δ ≤ radius y := by
    exact Finset.min'_le radii (radius y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hzy : dist z y.1 < 2 * radius y := by
    calc
      dist z y.1 ≤ dist z x + dist x y.1 := dist_triangle _ _ _
      _ < δ + radius y := add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hxy)
      _ ≤ radius y + radius y := add_le_add hδy le_rfl
      _ = 2 * radius y := by ring
  exact hlocal_ball y (Metric.mem_ball.mpr hzy)

/-- A genuine face of a cone that contains an interior point is the whole cone. -/
theorem exposedFace_eq_of_mem_interior [CompleteSpace E]
    {G D : ProperCone ℝ E} (hface : IsExposedFaceOf G D) {x : E}
    (hxD : x ∈ interior (D : Set E)) (hxG : x ∈ (G : Set E)) : G = D := by
  have hface' := isExposedFaceOf_isFaceOf hface
  have hDG : (D : Set E) ⊆ (G : Set E) := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (isOpen_interior.mem_nhds hxD)
    let t : ℝ := r / (‖z‖ + 1)
    have ht : 0 < t := div_pos hr (by positivity)
    have hdist : dist (x - t • z) x = t * ‖z‖ := by
      rw [dist_eq_norm, show x - t • z - x = -(t • z) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hnear : t * ‖z‖ < r := by
      calc
        t * ‖z‖ = r * ‖z‖ / (‖z‖ + 1) := by dsimp [t]; ring
        _ < r := (div_lt_iff₀ (by positivity : 0 < ‖z‖ + 1)).2 (by
          nlinarith [hr, norm_nonneg z])
    have hyD : x - t • z ∈ (D : Set E) :=
      interior_subset (hball (Metric.mem_ball.mpr (calc
        dist (x - t • z) x = t * ‖z‖ := hdist
        _ < r := hnear)))
    have hsum : t • z + (x - t • z) = x := by abel
    have hsumG : t • z + (x - t • z) ∈ (G : Set E) := by rw [hsum]; exact hxG
    exact hface'.mem_of_smul_add_mem hz hyD ht hsumG
  have hGsubD : (G : Set E) ⊆ (D : Set E) := SetLike.coe_subset_coe.mpr hface'.le
  have hGDset : (G : Set E) = (D : Set E) := Set.Subset.antisymm hGsubD hDG
  exact SetLike.coe_injective hGDset

/-- If a metric ball around a state lies inside one fan cell, every cone admitted by the toric
differential inclusion has its polar contained in that cell's polar. Hence every allowed velocity
obeys all linear inequalities given by vectors in the cell. This is the local field-to-normal
bridge used after the Craciun blueprint has placed a patch within a single fan chamber. -/
theorem toricField_subset_coneDual_of_ball_inside_cell [CompleteSpace E]
    {F : Fan E} (hFfaces : HasExposedCommonFaces F)
    {D : ProperCone ℝ E} (hD : D ∈ F) {x : E} {δ : ℝ}
    (hball : Metric.ball x δ ⊆ interior (D : Set E)) :
    (toricField F δ x : Set E) ⊆ (coneDual (D : Set E) : Set E) := by
  have hgenerators : toricGenerators F δ x ⊆ coneDual (D : Set E) := by
    intro v hv
    obtain ⟨C, hC, hnear, hvC⟩ := mem_toricGenerators.mp hv
    obtain ⟨y, hyC, hyDist⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem C⟩).mp hnear
    have hyball : y ∈ Metric.ball x δ := Metric.mem_ball.mpr (by
      rw [dist_comm]
      exact hyDist)
    have hyD : y ∈ interior (D : Set E) := hball hyball
    obtain ⟨G, _hG, hintersection, _hGC, hGD⟩ := hFfaces C hC D hD
    have hyG : y ∈ (G : Set E) := by
      rw [hintersection]
      exact ⟨hyC, interior_subset hyD⟩
    have hGD_eq : G = D := exposedFace_eq_of_mem_interior hGD hyD hyG
    have hDsubsetC : (D : Set E) ⊆ (C : Set E) := by
      intro z hz
      have hzG : z ∈ (G : Set E) := by rw [hGD_eq]; exact hz
      rw [hintersection] at hzG
      exact hzG.1
    have hvC' : v ∈ coneDual (C : Set E) := by simpa using hvC
    exact mem_coneDual.mpr (by
      intro z hz
      exact (mem_coneDual.mp hvC') (hDsubsetC hz))
  change (PointedCone.hull ℝ (toricGenerators F δ x) : Set E) ⊆
    (coneDual (D : Set E) : Set E)
  intro v hv
  change v ∈ Submodule.span (Nonneg ℝ) (toricGenerators F δ x) at hv
  have hspan : Submodule.span (Nonneg ℝ) (toricGenerators F δ x) ≤
      (coneDual (D : Set E)).toPointedCone := by
    exact Submodule.span_le.2 hgenerators
  exact hspan hv

/-- Intersecting a compact seam patch with every cell of a finite complete fan refinement gives a
finite compact cover whose pieces inherit a containing cell label from the coarse fan. This is the
compact local-patch decomposition used to pass projected tile seams into the faithful fan stage. -/
theorem compactSet_fanRefinement_patchCover [CompleteSpace E]
    (K : Set E) (hK : IsCompact K) {F' F : Fan E}
    (href : Refines F' F) (hF' : IsPolyhedralFan F') :
    (∀ C ∈ F', IsCompact (K ∩ (C : Set E))) ∧
      K = ⋃ C ∈ F', K ∩ (C : Set E) ∧
      (∀ C ∈ F', ∃ D ∈ F, (K ∩ (C : Set E)) ⊆ (D : Set E)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    exact hK.inter_right C.isClosed
  · ext x
    constructor
    · intro hx
      have hxcover : x ∈ ⋃ C ∈ F', (C : Set E) := by
        rw [hF'.covers]
        simp
      rcases Set.mem_iUnion.mp hxcover with ⟨C, hxC⟩
      rcases Set.mem_iUnion.mp hxC with ⟨hC, hxCmem⟩
      exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC, ⟨hx, hxCmem⟩⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨C, hxC⟩
      rcases Set.mem_iUnion.mp hxC with ⟨_, hxPatch⟩
      exact hxPatch.1
  · intro C hC
    obtain ⟨D, hD, hsubset⟩ := href C hC
    exact ⟨D, hD, fun x hx => hsubset hx.2⟩

/-- Two compact pieces cut from a polyhedral fan refinement overlap in the patch cut from their
common fan face. This records exact overlap compatibility for the finite chamber-labeled cover. -/
theorem compactSet_fanRefinement_patch_intersection [CompleteSpace E]
    (K : Set E) {F : Fan E} (hF : IsPolyhedralFan F)
    (C D : ProperCone ℝ E) (hC : C ∈ F) (hD : D ∈ F) :
    ∃ G ∈ F,
      (K ∩ (C : Set E)) ∩ (K ∩ (D : Set E)) = K ∩ (G : Set E) := by
  obtain ⟨G, hG, hcommon⟩ := hF.inter_common C hC D hD
  refine ⟨G, hG, ?_⟩
  rw [hcommon]
  ext x
  simp [and_assoc, and_left_comm]

/-- The finite family of closed-cone images of a fan under a continuous linear map. Since the
proper-cone image operation takes closure, this family need not itself satisfy the fan axioms. -/
noncomputable def linearImageFamily {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F) [CompleteSpace E]
    (G : Fan E) : Fan F := by
  classical
  exact G.image (fun C => ProperCone.map f C)

/-- A surjective linear map sends the complete family of a covering fan to a family that covers
the target. This is the coverage part of projection; face-to-face intersection structure still
requires a separate refinement argument. -/
theorem linearImageFamily_covers_of_surjective {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [CompleteSpace E]
    {G : Fan E} (hG : IsPolyhedralFan G) (f : E →L[ℝ] F)
    (hf : Function.Surjective f) :
    (⋃ C ∈ linearImageFamily f G, (C : Set F)) = Set.univ := by
  classical
  ext y
  constructor
  · intro _
    simp
  · intro _
    obtain ⟨x, rfl⟩ := hf y
    have hxcover : x ∈ ⋃ C ∈ G, (C : Set E) := by
      rw [hG.covers]
      simp
    rcases Set.mem_iUnion.mp hxcover with ⟨C, hC⟩
    rcases Set.mem_iUnion.mp hC with ⟨hCG, hxC⟩
    have hfxC : f x ∈ ProperCone.map f C := by
      rw [ProperCone.mem_map]
      change f x ∈ closure (f '' (C : Set E))
      exact subset_closure ⟨x, hxC, rfl⟩
    refine Set.mem_iUnion.mpr ⟨ProperCone.map f C, ?_⟩
    refine Set.mem_iUnion.mpr ⟨?_, hfxC⟩
    change ProperCone.map f C ∈ G.image (fun C => ProperCone.map f C)
    exact Finset.mem_image.mpr ⟨C, hCG, rfl⟩

/-- The family of all final-coordinate deletions of a complete Euclidean coordinate fan covers the
lower coordinate space. This supplies the coverage clause before refining the projected cone family
into a fan. -/
theorem linearImageFamily_forgetLastEuclidean_covers {n : ℕ}
    (G : Fan (EuclideanSpace ℝ (Fin (n + 1)))) (hG : IsPolyhedralFan G) :
    (⋃ C ∈ linearImageFamily (forgetLastEuclidean n) G,
      (C : Set (EuclideanSpace ℝ (Fin n)))) = Set.univ :=
  linearImageFamily_covers_of_surjective hG _
    (forgetLastEuclidean_surjective n)

/-- The closed-cone image of a finite-generated cone equals the cone generated by the images of
its finite generators. In particular, the closure in `ProperCone.map` adds no extra points here. -/
theorem properCone_map_eq_finiteConeImage {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [DecidableEq F]
    (f : E →L[ℝ] F) [CompleteSpace E] (S : Finset E) :
    ProperCone.map f (properConeOfFinset S) =
      properConeOfFinset (S.image (f : E →ₗ[ℝ] F)) := by
  classical
  apply ProperCone.ext
  intro y
  rw [ProperCone.mem_map]
  change y ∈ closure ((f : E →ₗ[ℝ] F) ''
    (properConeOfFinset S : Set E)) ↔
      y ∈ (properConeOfFinset (S.image (f : E →ₗ[ℝ] F)) : Set F)
  rw [linearMap_image_properConeOfFinset (f : E →ₗ[ℝ] F) S,
    (properConeOfFinset (S.image (f : E →ₗ[ℝ] F))).isClosed.closure_eq]

/-- The finite family of pairwise intersections of two cone families. Each cell lies in a cell
of either input family. This is only the cell data for a common refinement: proving exposed-face
closure is still necessary before it can be called a polyhedral fan. -/
noncomputable def intersectionFamily [CompleteSpace E] (F G : Fan E) : Fan E := by
  classical
  exact (F.product G).image (fun p : ProperCone ℝ E × ProperCone ℝ E => p.1 ⊓ p.2)

/-- Every cell in the pairwise intersection family is contained in a cell of the left family. -/
theorem intersectionFamily_refines_left [CompleteSpace E] {F G : Fan E} :
    Refines (intersectionFamily F G) F := by
  classical
  intro C' hC'
  rcases Finset.mem_image.mp hC' with ⟨⟨C, D⟩, hp, hEq⟩
  rcases Finset.mem_product.mp hp with ⟨hC, hD⟩
  subst C'
  exact ⟨C, hC, inf_le_left⟩

/-- Every cell in the pairwise intersection family is contained in a cell of the right family. -/
theorem intersectionFamily_refines_right [CompleteSpace E] {F G : Fan E} :
    Refines (intersectionFamily F G) G := by
  classical
  intro C' hC'
  rcases Finset.mem_image.mp hC' with ⟨⟨C, D⟩, hp, hEq⟩
  rcases Finset.mem_product.mp hp with ⟨hC, hD⟩
  subst C'
  exact ⟨D, hD, inf_le_right⟩

/-- Pairwise intersections of two polyhedral fans cover the ambient space. -/
theorem intersectionFamily_covers [CompleteSpace E] {F G : Fan E}
    (hF : IsPolyhedralFan F) (hG : IsPolyhedralFan G) :
    (⋃ C ∈ intersectionFamily F G, (C : Set E)) = Set.univ := by
  classical
  ext x
  constructor
  · intro _
    simp
  · intro _
    have hxF : ∃ C ∈ F, x ∈ (C : Set E) := by
      have hx := congrArg (fun s : Set E => x ∈ s) hF.covers
      simpa using hx
    have hxG : ∃ D ∈ G, x ∈ (D : Set E) := by
      have hx := congrArg (fun s : Set E => x ∈ s) hG.covers
      simpa using hx
    rcases hxF with ⟨C, hC, hxC⟩
    rcases hxG with ⟨D, hD, hxD⟩
    refine Set.mem_iUnion.mpr ⟨C ⊓ D, ?_⟩
    refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨(C, D), Finset.mem_product.mpr ⟨hC, hD⟩, rfl⟩
    · simpa using And.intro hxC hxD

/-- The pairwise intersection family satisfies the common-intersection axiom when both inputs
do. Exposed-face closure, the remaining polyhedral-fan axiom, is not provided by these data. -/
theorem intersectionFamily_inter_common [CompleteSpace E] {F G : Fan E}
    (hF : IsPolyhedralFan F) (hG : IsPolyhedralFan G) :
    ∀ C ∈ intersectionFamily F G, ∀ D ∈ intersectionFamily F G,
      ∃ H ∈ intersectionFamily F G, (H : Set E) = (C : Set E) ∩ (D : Set E) := by
  classical
  intro C hC D hD
  rcases Finset.mem_image.mp hC with ⟨⟨C₁, D₁⟩, hpair₁, rfl⟩
  rcases Finset.mem_product.mp hpair₁ with ⟨hC₁, hD₁⟩
  rcases Finset.mem_image.mp hD with ⟨⟨C₂, D₂⟩, hpair₂, rfl⟩
  rcases Finset.mem_product.mp hpair₂ with ⟨hC₂, hD₂⟩
  obtain ⟨C₃, hC₃, hmeetC⟩ := hF.inter_common C₁ hC₁ C₂ hC₂
  obtain ⟨D₃, hD₃, hmeetD⟩ := hG.inter_common D₁ hD₁ D₂ hD₂
  refine ⟨C₃ ⊓ D₃, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨(C₃, D₃), Finset.mem_product.mpr ⟨hC₃, hD₃⟩, rfl⟩
  · ext x
    simp [hmeetC, hmeetD]
    tauto


/-- Closed-cone version of a supporting hyperplane. -/
noncomputable def properSupportingHyperplane (a : E) : ProperCone ℝ E where
  toSubmodule := Submodule.restrictScalars (Nonneg ℝ) (LinearMap.ker (innerₗ E a))
  isClosed' := by
    change IsClosed {x : E | ⟪a, x⟫_ℝ = 0}
    exact isClosed_singleton.preimage (continuous_const.inner continuous_id)

@[simp] theorem mem_properSupportingHyperplane {a x : E} :
    x ∈ properSupportingHyperplane a ↔ ⟪a, x⟫_ℝ = 0 := by
  change x ∈ (LinearMap.ker (innerₗ E a) : Submodule ℝ E) ↔ _
  simp [LinearMap.mem_ker, innerₗ_apply_apply]

/-- A supporting hyperplane is the intersection of the two half-spaces with opposite normals,
so it has a finite half-space representation. -/
theorem properSupportingHyperplane_hasDualFG [CompleteSpace E] (a : E) :
    (properSupportingHyperplane a : PointedCone ℝ E).DualFG (innerₗ E) := by
  classical
  let S : Finset E := {a, -a}
  have hS : (coneDual (S : Set E) : PointedCone ℝ E).DualFG (innerₗ E) := by
    change (PointedCone.dual (innerₗ E) (S : Set E)).DualFG (innerₗ E)
    exact PointedCone.DualFG.dual_of_finset (innerₗ E) S
  have hEq : properSupportingHyperplane a = coneDual (S : Set E) := by
    apply ProperCone.ext
    intro x
    simp [S, mem_properSupportingHyperplane]
    constructor
    · intro hx
      rw [hx]
      exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨hpos, hneg⟩
      exact le_antisymm hneg hpos
  rw [hEq]
  exact hS

/-- Exposed face represented as a closed cone, for use in the closed-cone fan family. -/
noncomputable def properExposedFace (C : ProperCone ℝ E) (a : E) : ProperCone ℝ E :=
  C ⊓ properSupportingHyperplane a

@[simp] theorem mem_properExposedFace {C : ProperCone ℝ E} {a x : E} :
    x ∈ properExposedFace C a ↔ x ∈ C ∧ ⟪a, x⟫_ℝ = 0 := by
  simp [properExposedFace]

/-- Taking an exposed face preserves finite half-space representability: it adds the two
inequalities for the exposing hyperplane to the existing finite description. -/
theorem properExposedFace_hasDualFG [CompleteSpace E] {C : ProperCone ℝ E} {a : E}
    (hC : (C : PointedCone ℝ E).DualFG (innerₗ E)) :
    (properExposedFace C a : PointedCone ℝ E).DualFG (innerₗ E) := by
  change ((C : PointedCone ℝ E) ⊓
    (properSupportingHyperplane a : PointedCone ℝ E)).DualFG (innerₗ E)
  exact hC.inf (properSupportingHyperplane_hasDualFG a)

/-- A closed exposed face belongs to its input fan. -/
theorem properExposedFace_isExposedFaceOf [CompleteSpace E] {C : ProperCone ℝ E} {a : E}
    (ha : a ∈ coneDual (C : Set E)) : IsExposedFaceOf (properExposedFace C a) C := by
  refine ⟨a, ha, ?_⟩
  ext x
  simp [properExposedFace, properSupportingHyperplane, mem_exposedFace,
    LinearMap.mem_ker, innerₗ_apply_apply]

/-- The rank used to order Craciun's face-filling tasks is the dimension of the linear span
of a cone. -/
noncomputable def coneSpanRank (C : ProperCone ℝ E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (C : Set E))

/-- A proper exposed face has strictly smaller span dimension than its containing cone. This is
the geometric decrease needed for the lexicographic face recursion: it is proved from the actual
exposing functional, not assumed as a property of an abstract dependency relation. -/
theorem coneSpanRank_lt_of_isExposedFaceOf_of_ne [CompleteSpace E]
    [FiniteDimensional ℝ E] {D C : ProperCone ℝ E}
    (hface : IsExposedFaceOf D C) (hne : D ≠ C) :
    coneSpanRank D < coneSpanRank C := by
  obtain ⟨a, ha, hfaceSet⟩ := hface
  have hfaceSet' : (D : Set E) = (exposedFace (C : PointedCone ℝ E) a : Set E) := by
    ext x
    have hmem := congrArg (fun A : Set E => x ∈ A) hfaceSet
    simpa using hmem
  have hsubset : (D : Set E) ⊆ (C : Set E) := by
    intro x hx
    have hface' : x ∈ exposedFace (C : PointedCone ℝ E) a := by
      change x ∈ (exposedFace (C : PointedCone ℝ E) a : Set E)
      rw [← hfaceSet']
      exact hx
    exact (mem_exposedFace.mp hface').1
  have hnotSubset : ¬ (C : Set E) ⊆ (D : Set E) := by
    intro hCD
    apply hne
    exact SetLike.coe_injective (Set.Subset.antisymm hsubset hCD)
  obtain ⟨x, hxC, hxD⟩ := Set.not_subset.mp hnotSubset
  let φ : E →ₗ[ℝ] ℝ := innerₗ E a
  have hspanKernel :
      Submodule.span ℝ (D : Set E) ≤ LinearMap.ker φ := by
    apply Submodule.span_le.2
    intro y hy
    apply LinearMap.mem_ker.mpr
    have hyFace : y ∈ exposedFace (C : PointedCone ℝ E) a := by
      change y ∈ (exposedFace (C : PointedCone ℝ E) a : Set E)
      rw [← hfaceSet']
      exact hy
    simpa [φ, innerₗ_apply_apply] using (mem_exposedFace.mp hyFace).2
  have hxNotKernel : φ x ≠ 0 := by
    intro hxKernel
    have hxFace : x ∈ exposedFace (C : PointedCone ℝ E) a :=
      (mem_exposedFace).2 ⟨hxC, by
        simpa [φ, innerₗ_apply_apply] using hxKernel⟩
    have hxD' : x ∈ D := by
      change x ∈ (D : Set E)
      rw [hfaceSet']
      exact hxFace
    exact hxD hxD'
  let SD : Submodule ℝ E := Submodule.span ℝ (D : Set E)
  let SC : Submodule ℝ E := Submodule.span ℝ (C : Set E)
  have hSDleSC : SD ≤ SC := Submodule.span_mono hsubset
  have hSDneSC : SD ≠ SC := by
    intro hEq
    have hxSD : x ∈ SD := by
      rw [hEq]
      exact Submodule.subset_span hxC
    exact hxNotKernel (hspanKernel hxSD)
  have hSDltSC : SD < SC := lt_of_le_of_ne hSDleSC hSDneSC
  simpa [coneSpanRank, SD, SC] using Submodule.finrank_lt_finrank_of_lt hSDltSC

/-- A face dependency points from the face being filled to a strictly lower-dimensional exposed
face whose data it needs. The relation is well-founded because every dependency lowers the span
rank. -/
def ProperExposedFaceDependency [CompleteSpace E]
    (required face : ProperCone ℝ E) : Prop :=
  IsExposedFaceOf required face ∧ required ≠ face

/-- The one-bit fiber cell attached to a fan cell during Craciun's face filling. A strip has one
additional geometric dimension over its projected fan cell; an endpoint graph has none. -/
inductive OneBitFiberCell (m : ℕ)
  | strip : Fin (m + 1) → OneBitFiberCell m
  | endpoint : Fin (m + 2) → OneBitFiberCell m

/-- A face-filling task identifies its fan cell, projected small-tile label, and one-bit strip or
endpoint seam. The label is kept separate from the fan cell so proper-face dependencies retain the
same projected tile while replacing the cell by its actual common face. -/
abbrev OneBitFanFaceTask (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) (m : ℕ) := (ProperCone ℝ E × ι) × OneBitFiberCell m

/-- Geometric dimension for the one-bit face recursion: the span rank of the fan cell, plus one
for an interval strip and zero for an endpoint face. -/
noncomputable def oneBitFanFaceTaskRank [CompleteSpace E] {m : ℕ}
    {ι : Type*} (task : OneBitFanFaceTask E ι m) : ℕ :=
  coneSpanRank task.1.1 + (match task.2 with
    | .strip _ => 1
    | .endpoint _ => 0)

/-- A fan-face or fiber-endpoint dependency points from a required lower-dimensional task to the
strip or endpoint task whose boundary uses it. -/
inductive OneBitFanFaceDependency [CompleteSpace E] {ι : Type*} {m : ℕ} :
    OneBitFanFaceTask E ι m → OneBitFanFaceTask E ι m → Prop
  | fanFace (C G : ProperCone ℝ E) (k : ι) (i : Fin (m + 1))
      (hface : IsExposedFaceOf G C) (hne : G ≠ C) :
      OneBitFanFaceDependency ((G, k), .strip i) ((C, k), .strip i)
  | fanFaceEndpoint (C G : ProperCone ℝ E) (k : ι) (j : Fin (m + 2))
      (hface : IsExposedFaceOf G C) (hne : G ≠ C) :
      OneBitFanFaceDependency ((G, k), .endpoint j) ((C, k), .endpoint j)
  | fiberEndpoint (C G : ProperCone ℝ E) (k : ι) (i : Fin (m + 1))
      (j : Fin (m + 2))
      (hface : IsExposedFaceOf G C)
      (hadjacent : j = i.castSucc ∨ j = i.succ) :
      OneBitFanFaceDependency ((G, k), .endpoint j) ((C, k), .strip i)

/-- The geometric output attached to a one-bit fan-face task: a strip task returns the face patch
inside that projected tile and fiber strip, while an endpoint task returns the face patch on the
corresponding endpoint graph. -/
noncomputable def oneBitFanFaceTaskPatch {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ))
    (baseTile : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (task : OneBitFanFaceTask (EuclideanSpace ℝ (Fin n)) ι m) :
    Set (Fin (n + 1) → ℝ) :=
  match task.2 with
  | .strip i =>
      facePatch ∩ projectionFiberSubdivisionTile (baseTile task.1) lower upper i
  | .endpoint j =>
      facePatch ∩ (projectionFiberSubdivisionEndpointGraphPoint lower upper j) ''
        baseTile task.1

/-- Proper exposed-face tasks carry nested geometric outputs whenever their projected tiles are
nested. This is the patch-level invariant needed by a recursive face filler: all inherited strip
or endpoint data actually lie in the parent task's patch. -/
theorem oneBitFanFaceTaskPatch_mono_of_commonFace {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ))
    (baseTile : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (hbaseTile : ∀ {G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))},
      IsExposedFaceOf G C → ∀ k, baseTile (G, k) ⊆ baseTile (C, k))
    (G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (k : ι)
    (hface : IsExposedFaceOf G C) (cell : OneBitFiberCell m) :
    oneBitFanFaceTaskPatch facePatch baseTile lower upper ((G, k), cell) ⊆
      oneBitFanFaceTaskPatch facePatch baseTile lower upper ((C, k), cell) := by
  cases cell with
  | strip i =>
      intro x hx
      exact ⟨hx.1, projectionFiberSubdivisionTile_mono (hbaseTile hface k)
        lower upper i hx.2⟩
  | endpoint j =>
      intro x hx
      exact ⟨hx.1, Set.image_mono (hbaseTile hface k) hx.2⟩

/-- The combined fan-cell/one-bit-face dependency order is well-founded. Fan-face steps lower the
cone span rank; endpoint steps lower the one-bit fiber dimension, including when the fan cell is
unchanged. -/
theorem oneBitFanFaceDependency_wellFounded [CompleteSpace E] [FiniteDimensional ℝ E]
    {ι : Type*} {m : ℕ} :
    WellFounded (OneBitFanFaceDependency (E := E) (ι := ι) (m := m)) := by
  have hmeasure : WellFounded (fun a b : OneBitFanFaceTask E ι m =>
      oneBitFanFaceTaskRank a < oneBitFanFaceTaskRank b) :=
    InvImage.wf oneBitFanFaceTaskRank (Nat.lt_wfRel).2
  apply hmeasure.mono
  intro a b hab
  cases hab with
  | fanFace C G k i hface hne =>
      simp [oneBitFanFaceTaskRank]
      exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hne
  | fanFaceEndpoint C G k j hface hne =>
      simp [oneBitFanFaceTaskRank]
      exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hne
  | fiberEndpoint C G k i j hface hadjacent =>
      have hrank : coneSpanRank G ≤ coneSpanRank C := by
        by_cases hGC : G = C
        · subst G
          exact le_rfl
        · exact (coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hGC).le
      simp [oneBitFanFaceTaskRank]
      omega

/-- Construct data for every one-bit fan-face task by the same well-founded order. Unlike
`oneBitFanFaceDependency_induction`, this recursion is `Sort`-valued and therefore returns the
filled patch, barrier, or seam object itself from the already-constructed predecessor data. -/
noncomputable def oneBitFanFaceDependency_recursion [CompleteSpace E]
    [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ}
    {P : OneBitFanFaceTask E ι m → Sort v}
    (step : ∀ task, (∀ predecessor,
      OneBitFanFaceDependency (E := E) (ι := ι) (m := m) predecessor task → P predecessor) → P task) :
    ∀ task, P task :=
  (oneBitFanFaceDependency_wellFounded (E := E) (ι := ι) (m := m)).fix step

/-- Mixed-label recursion for the actual product atlas. Ordinary face tasks use a single small-tile
label; a shared seam uses a pair label and is a predecessor of each incident single-label strip. -/
inductive OneBitFanFaceSeamDependency [CompleteSpace E] {ι : Type*} {m : ℕ} :
    OneBitFanFaceTask E (Sum ι (ι × ι)) m →
      OneBitFanFaceTask E (Sum ι (ι × ι)) m → Prop
  | inherited {a b : OneBitFanFaceTask E (Sum ι (ι × ι)) m}
      (hdep : OneBitFanFaceDependency (E := E) (ι := Sum ι (ι × ι)) (m := m) a b) :
      OneBitFanFaceSeamDependency a b
  | productSeamLeft (C G : ProperCone ℝ E) (i j : ι)
      (k : Fin (m + 1)) (endpoint : Fin (m + 2))
      (hface : IsExposedFaceOf G C)
      (hadjacent : endpoint = k.castSucc ∨ endpoint = k.succ) :
      OneBitFanFaceSeamDependency
        ((G, Sum.inr (i, j)), .endpoint endpoint)
        ((C, Sum.inl i), .strip k)
  | productSeamRight (C G : ProperCone ℝ E) (i j : ι)
      (k : Fin (m + 1)) (endpoint : Fin (m + 2))
      (hface : IsExposedFaceOf G C)
      (hadjacent : endpoint = k.castSucc ∨ endpoint = k.succ) :
      OneBitFanFaceSeamDependency
        ((G, Sum.inr (i, j)), .endpoint endpoint)
        ((C, Sum.inl j), .strip k)

/-- The inherited fan/endpoint dependencies together with pair-labelled product seams remain
well-founded under the same geometric rank: an endpoint graph has lower fiber rank than either
incident strip, and an exposed-face step never increases cone rank. -/
theorem oneBitFanFaceSeamDependency_wellFounded [CompleteSpace E]
    [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ} :
    WellFounded (OneBitFanFaceSeamDependency (E := E) (ι := ι) (m := m)) := by
  have hmeasure : WellFounded (fun a b : OneBitFanFaceTask E (Sum ι (ι × ι)) m =>
      oneBitFanFaceTaskRank a < oneBitFanFaceTaskRank b) :=
    InvImage.wf oneBitFanFaceTaskRank (Nat.lt_wfRel).2
  apply hmeasure.mono
  intro a b hab
  cases hab with
  | inherited hdep =>
      cases hdep with
      | fanFace C G k i hface hne =>
          simp [oneBitFanFaceTaskRank]
          exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hne
      | fanFaceEndpoint C G k j hface hne =>
          simp [oneBitFanFaceTaskRank]
          exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hne
      | fiberEndpoint C G k i j hface hadjacent =>
          have hrank : coneSpanRank G ≤ coneSpanRank C := by
            by_cases hGC : G = C
            · subst G
              exact le_rfl
            · exact (coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hGC).le
          simp [oneBitFanFaceTaskRank]
          omega
  | productSeamLeft C G i j k endpoint hface hadjacent =>
      by_cases hGC : G = C
      · subst G
        simp [oneBitFanFaceTaskRank]
      · simp [oneBitFanFaceTaskRank]
        have hlt := coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hGC
        omega
  | productSeamRight C G i j k endpoint hface hadjacent =>
      by_cases hGC : G = C
      · subst G
        simp [oneBitFanFaceTaskRank]
      · simp [oneBitFanFaceTaskRank]
        have hlt := coneSpanRank_lt_of_isExposedFaceOf_of_ne hface hGC
        omega

/-- Sort-valued recursion on the mixed-label dependency order, so each seam and strip task can
return geometric data constructed from all of its completed predecessors. -/
noncomputable def oneBitFanFaceSeamDependency_recursion [CompleteSpace E]
    [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ}
    {P : OneBitFanFaceTask E (Sum ι (ι × ι)) m → Sort v}
    (step : ∀ task, (∀ predecessor,
      OneBitFanFaceSeamDependency (E := E) (ι := ι) (m := m) predecessor task →
        P predecessor) → P task) :
    ∀ task, P task :=
  (oneBitFanFaceSeamDependency_wellFounded (E := E) (ι := ι) (m := m)).fix step

/-- Prop-valued induction for the combined fan-cell/fiber-cell dependency. For constructions that
must return actual patch data rather than only a proposition, use
`oneBitFanFaceDependency_recursion`. -/
theorem oneBitFanFaceDependency_induction [CompleteSpace E] [FiniteDimensional ℝ E]
    {ι : Type*} {m : ℕ} {P : OneBitFanFaceTask E ι m → Prop}
    (step : ∀ task, (∀ predecessor,
      OneBitFanFaceDependency (E := E) (ι := ι) (m := m) predecessor task → P predecessor) → P task) :
    ∀ task, P task := by
  intro task
  exact oneBitFanFaceDependency_recursion step task

theorem properExposedFaceDependency_wellFounded [CompleteSpace E]
    [FiniteDimensional ℝ E] :
    WellFounded (ProperExposedFaceDependency (E := E)) := by
  have hacc : ∀ n : ℕ, ∀ C : ProperCone ℝ E,
      coneSpanRank C = n → Acc (ProperExposedFaceDependency (E := E)) C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro C hC
        apply Acc.intro
        intro D hdep
        have hdecrease : coneSpanRank D < n := by
          rw [← hC]
          exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hdep.1 hdep.2
        exact ih (coneSpanRank D) hdecrease D rfl
  exact ⟨fun C => hacc (coneSpanRank C) C rfl⟩

/-- Dual decomposition condition needed to prove exposed-face closure for pairwise intersections. -/
def HasIntersectionDualDecomposition [CompleteSpace E] (F G : Fan E) : Prop :=
  ∀ C ∈ F, ∀ D ∈ G, ∀ a : E,
    a ∈ coneDual ((C : Set E) ∩ (D : Set E)) →
      ∃ b c : E, a = b + c ∧ b ∈ coneDual (C : Set E) ∧ c ∈ coneDual (D : Set E)

/-- If dual vectors of each cell intersection split between input dual cones, then the
pairwise-intersection family is closed under exposed faces. -/
theorem intersectionFamily_faces_mem [CompleteSpace E] {F G : Fan E}
    (hF : IsPolyhedralFan F) (hG : IsPolyhedralFan G)
    (hdual : HasIntersectionDualDecomposition F G) :
    ∀ C' ∈ intersectionFamily F G, ∀ H : ProperCone ℝ E,
      IsExposedFaceOf H C' → H ∈ intersectionFamily F G := by
  classical
  intro K hK H hHK
  rcases Finset.mem_image.mp hK with ⟨⟨C, D⟩, hpair, rfl⟩
  rcases Finset.mem_product.mp hpair with ⟨hC, hD⟩
  rcases hHK with ⟨a, ha, hset⟩
  have ha' : a ∈ coneDual ((C : Set E) ∩ (D : Set E)) := by
    rw [mem_coneDual]
    rw [mem_coneDual] at ha
    intro x hx
    have hx' : x ∈ (C ⊓ D : ProperCone ℝ E) := by simpa using hx
    exact ha hx'
  obtain ⟨b, c, hab, hb, hc⟩ := hdual C hC D hD a ha'
  let C' := properExposedFace C b
  let D' := properExposedFace D c
  have hC' : C' ∈ F := hF.faces_mem C hC C' (properExposedFace_isExposedFaceOf hb)
  have hD' : D' ∈ G := hG.faces_mem D hD D' (properExposedFace_isExposedFaceOf hc)
  have hcell : C' ⊓ D' ∈ intersectionFamily F G := by
    apply Finset.mem_image.mpr
    exact ⟨(C', D'), Finset.mem_product.mpr ⟨hC', hD'⟩, rfl⟩
  have hset' : ((H : PointedCone ℝ E) : Set E) =
      ((C' ⊓ D' : ProperCone ℝ E) : PointedCone ℝ E) := by
    rw [hset]
    ext x
    change ((x ∈ C ∧ x ∈ D) ∧ ⟪a, x⟫_ℝ = 0) ↔
      ((x ∈ C ∧ ⟪b, x⟫_ℝ = 0) ∧ x ∈ D ∧ ⟪c, x⟫_ℝ = 0)
    have hinner : ⟪a, x⟫_ℝ = ⟪b, x⟫_ℝ + ⟪c, x⟫_ℝ := by
      calc
        ⟪a, x⟫_ℝ = ⟪b + c, x⟫_ℝ := by rw [hab]
        _ = ⟪x, b + c⟫_ℝ := real_inner_comm _ _
        _ = ⟪x, b⟫_ℝ + ⟪x, c⟫_ℝ := inner_add_right (𝕜 := ℝ) x b c
        _ = ⟪b, x⟫_ℝ + ⟪c, x⟫_ℝ := by rw [real_inner_comm x b, real_inner_comm x c]
    constructor
    · rintro ⟨⟨hxC, hxD⟩, hzero⟩
      have hbn := inner_nonneg_of_mem_coneDual hb hxC
      have hcn := inner_nonneg_of_mem_coneDual hc hxD
      have hsum : ⟪b, x⟫_ℝ + ⟪c, x⟫_ℝ = 0 := by rw [← hinner, hzero]
      have hbzero : ⟪b, x⟫_ℝ = 0 := by nlinarith
      have hczero : ⟪c, x⟫_ℝ = 0 := by nlinarith
      exact ⟨⟨hxC, hbzero⟩, hxD, hczero⟩
    · rintro ⟨⟨hxC, hbzero⟩, hxD, hczero⟩
      refine ⟨⟨hxC, hxD⟩, ?_⟩
      rw [hinner, hbzero, hczero]
      ring
  have hpc : (H : PointedCone ℝ E) =
      (C' ⊓ D' : ProperCone ℝ E) := SetLike.coe_injective hset'
  have hcone : H = C' ⊓ D' := ProperCone.toPointedCone_injective hpc
  rw [hcone]
  exact hcell

/-- Pairwise intersections form a polyhedral fan once the dual-decomposition condition holds. -/
theorem intersectionFamily_isPolyhedralFan [CompleteSpace E] {F G : Fan E}
    (hF : IsPolyhedralFan F) (hG : IsPolyhedralFan G)
    (hdual : HasIntersectionDualDecomposition F G) :
    IsPolyhedralFan (intersectionFamily F G) :=
  ⟨intersectionFamily_faces_mem hF hG hdual,
    intersectionFamily_inter_common hF hG,
    intersectionFamily_covers hF hG⟩


/-- The dual of a finitely generated cone is the dual of its generators. -/
theorem coneDual_hull_eq [CompleteSpace E] (T : Finset E) :
    (coneDual (PointedCone.hull ℝ (T : Set E) : Set E) : Set E) =
      (PointedCone.dual (innerₗ E) (T : Set E) : Set E) := by
  ext x
  change x ∈ coneDual (PointedCone.hull ℝ (T : Set E) : Set E) ↔
    x ∈ PointedCone.dual (innerₗ E) (T : Set E)
  rw [mem_coneDual]
  change (∀ ⦃y⦄, y ∈ PointedCone.hull ℝ (T : Set E) → 0 ≤ ⟪y, x⟫_ℝ) ↔
    x ∈ PointedCone.dual (innerₗ E) (T : Set E)
  rw [PointedCone.mem_dual]
  constructor
  · intro h y hy
    exact h (PointedCone.subset_hull hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h hy
    | zero => simp
    | add y z _ _ hy hz =>
        rw [inner_add_left (𝕜 := ℝ)]
        exact add_nonneg hy hz
    | smul c y _ hy =>
        rw [← Nonneg.coe_smul, real_inner_smul_left]
        exact mul_nonneg c.2 hy

/-- The dual of the finite half-space cone with normals `S` is exactly the conical hull of those
normals. This finite Farkas representation is the face-closure input for hyperplane arrangements. -/
theorem coneDual_finset_dual_eq [CompleteSpace E] (S : Finset E) :
    coneDual (coneDual (S : Set E) : Set E) = properConeOfFinset S := by
  have hHull : (properConeOfFinset S : Set E) =
      (PointedCone.hull ℝ (S : Set E) : Set E) := by
    simp [coe_properConeOfFinset]
  have hDualSet : (coneDual (properConeOfFinset S : Set E) : Set E) =
      (PointedCone.dual (innerₗ E) (S : Set E) : Set E) := by
    rw [hHull]
    exact coneDual_hull_eq S
  have hDual : coneDual (properConeOfFinset S : Set E) = coneDual (S : Set E) := by
    apply ProperCone.ext
    intro x
    change x ∈ (coneDual (properConeOfFinset S : Set E) : Set E) ↔
      x ∈ (coneDual (S : Set E) : Set E)
    rw [hDualSet]
    rfl
  rw [← hDual]
  exact cone_dual_dual (properConeOfFinset S)

/-- For dual-finitely-generated cones, every dual vector of an intersection splits as a sum
of dual vectors of the two cones. -/
theorem coneDual_intersection_decomp_of_dualFG [CompleteSpace E] {C D : ProperCone ℝ E}
    (hCfin : (C : PointedCone ℝ E).DualFG (innerₗ E))
    (hDfin : (D : PointedCone ℝ E).DualFG (innerₗ E))
    {a : E} (ha : a ∈ coneDual ((C : Set E) ∩ (D : Set E))) :
    ∃ b c : E, a = b + c ∧ b ∈ coneDual (C : Set E) ∧ c ∈ coneDual (D : Set E) := by
  classical
  obtain ⟨S, hCfin⟩ := hCfin
  obtain ⟨T, hDfin⟩ := hDfin
  let A : ProperCone ℝ E := properConeOfFinset S
  let B : ProperCone ℝ E := properConeOfFinset T
  let U : ProperCone ℝ E := properConeOfFinset (S ∪ T)
  have hAco : (A : Set E) = (PointedCone.hull ℝ (S : Set E) : Set E) := by
    simpa [A] using coe_properConeOfFinset S
  have hBco : (B : Set E) = (PointedCone.hull ℝ (T : Set E) : Set E) := by
    simpa [B] using coe_properConeOfFinset T
  have hUco : (U : Set E) = (PointedCone.hull ℝ (S ∪ T : Set E) : Set E) := by
    simpa [U] using coe_properConeOfFinset (S ∪ T)
  have hAdualSet : (coneDual (A : Set E) : Set E) =
      (PointedCone.dual (innerₗ E) (S : Set E) : Set E) := by
    rw [hAco]
    exact coneDual_hull_eq S
  have hBdualSet : (coneDual (B : Set E) : Set E) =
      (PointedCone.dual (innerₗ E) (T : Set E) : Set E) := by
    rw [hBco]
    exact coneDual_hull_eq T
  have hUdualSet : (coneDual (U : Set E) : Set E) =
      (PointedCone.dual (innerₗ E) ((S ∪ T : Finset E) : Set E) : Set E) := by
    rw [hUco]
    simpa only [Finset.coe_union] using coneDual_hull_eq (S ∪ T)
  have hAdual : (coneDual (A : Set E) : PointedCone ℝ E) =
      PointedCone.dual (innerₗ E) (S : Set E) := SetLike.coe_injective hAdualSet
  have hBdual : (coneDual (B : Set E) : PointedCone ℝ E) =
      PointedCone.dual (innerₗ E) (T : Set E) := SetLike.coe_injective hBdualSet
  have hUdual : (coneDual (U : Set E) : PointedCone ℝ E) =
      PointedCone.dual (innerₗ E) ((S ∪ T : Finset E) : Set E) := SetLike.coe_injective hUdualSet
  have hCset : (C : Set E) = (coneDual (A : Set E) : Set E) := by
    ext x
    change x ∈ (C : PointedCone ℝ E) ↔
      x ∈ (coneDual (A : Set E) : PointedCone ℝ E)
    rw [← hCfin, hAdual]
  have hDset : (D : Set E) = (coneDual (B : Set E) : Set E) := by
    ext x
    change x ∈ (D : PointedCone ℝ E) ↔
      x ∈ (coneDual (B : Set E) : PointedCone ℝ E)
    rw [← hDfin, hBdual]
  have hCdualSet : (coneDual (C : Set E) : Set E) = (A : Set E) := by
    calc
      (coneDual (C : Set E) : Set E) =
          (coneDual (coneDual (A : Set E) : Set E) : Set E) := by rw [hCset]
      _ = (A : Set E) := congrArg (fun K : ProperCone ℝ E => (K : Set E)) (cone_dual_dual A)
  have hDdualSet : (coneDual (D : Set E) : Set E) = (B : Set E) := by
    calc
      (coneDual (D : Set E) : Set E) =
          (coneDual (coneDual (B : Set E) : Set E) : Set E) := by rw [hDset]
      _ = (B : Set E) := congrArg (fun K : ProperCone ℝ E => (K : Set E)) (cone_dual_dual B)
  have hKset : (C : Set E) ∩ (D : Set E) = (coneDual (U : Set E) : Set E) := by
    ext x
    rw [hCset, hDset, hAdualSet, hBdualSet, hUdualSet]
    change (x ∈ PointedCone.dual (innerₗ E) (S : Set E) ∧
      x ∈ PointedCone.dual (innerₗ E) (T : Set E)) ↔
      x ∈ PointedCone.dual (innerₗ E) ((S ∪ T : Finset E) : Set E)
    rw [show ((S ∪ T : Finset E) : Set E) = (S : Set E) ∪ (T : Set E) by simp]
    rw [PointedCone.dual_union]
    simp
  have hKinf : (C ⊓ D : ProperCone ℝ E) = coneDual (U : Set E) := by
    apply ProperCone.ext
    intro x
    have hmem : x ∈ (C ⊓ D : ProperCone ℝ E) ↔ x ∈ coneDual (U : Set E) := by
      change (x ∈ (C : Set E) ∧ x ∈ (D : Set E)) ↔
        x ∈ (coneDual (U : Set E) : Set E)
      exact Iff.of_eq (congrArg (fun s : Set E => x ∈ s) hKset)
    exact hmem
  have hKdual : (coneDual ((C : Set E) ∩ (D : Set E)) : Set E) = (U : Set E) := by
    have hInfSet : (C ⊓ D : ProperCone ℝ E) = (C : Set E) ∩ (D : Set E) := by
      ext x
      simp
    rw [← hInfSet, hKinf]
    exact congrArg (fun K : ProperCone ℝ E => (K : Set E)) (cone_dual_dual U)
  have haU : a ∈ (U : Set E) := by
    rw [← hKdual]
    exact ha
  have hUsup : (U : PointedCone ℝ E) =
      (A : PointedCone ℝ E) ⊔ (B : PointedCone ℝ E) := by
    apply PointedCone.ext
    intro x
    change x ∈ Submodule.span (Nonneg ℝ) ((S ∪ T : Finset E) : Set E) ↔
      x ∈ Submodule.span (Nonneg ℝ) (S : Set E) ⊔
        Submodule.span (Nonneg ℝ) (T : Set E)
    rw [Finset.coe_union, Submodule.span_union]
  have haSup : a ∈ (A : PointedCone ℝ E) ⊔ (B : PointedCone ℝ E) := by
    change a ∈ (U : PointedCone ℝ E) at haU
    rw [hUsup] at haU
    exact haU
  rcases Submodule.mem_sup.mp haSup with ⟨b, hbA, c, hcB, hbc⟩
  have hb : b ∈ coneDual (C : Set E) := by
    exact (Iff.of_eq (congrArg (fun s : Set E => b ∈ s) hCdualSet)).mpr hbA
  have hc : c ∈ coneDual (D : Set E) := by
    exact (Iff.of_eq (congrArg (fun s : Set E => c ∈ s) hDdualSet)).mpr hcB
  exact ⟨b, c, hbc.symm, hb, hc⟩

/-- Every cell of a fan is dual-finitely-generated. -/
def HasDualFGCells [CompleteSpace E] (F : Fan E) : Prop :=
  ∀ C ∈ F, (C : PointedCone ℝ E).DualFG (innerₗ E)

theorem exists_scalar_for_finite_linear_inequalities
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ)
    (hzero : ∀ i ∈ S, b i = 0 → 0 ≤ a i)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, 0 < b i → b j < 0 →
      0 ≤ b i * a j - b j * a i) :
    ∃ t : ℝ, ∀ i ∈ S, 0 ≤ a i + b i * t := by
  classical
  let Pos := S.filter (fun i => 0 < b i)
  let Neg := S.filter (fun i => b i < 0)
  let lower (i : ι) := -a i / b i
  let upper (i : ι) := a i / (-b i)
  by_cases hPos : Pos.Nonempty
  · let lowers := Pos.image lower
    have hLowers : lowers.Nonempty := Finset.image_nonempty.mpr hPos
    let t := lowers.max' hLowers
    refine ⟨t, ?_⟩
    intro i hi
    by_cases hbi : 0 < b i
    · have hiPos : i ∈ Pos := Finset.mem_filter.mpr ⟨hi, hbi⟩
      have hlow : lower i ≤ t := by
        exact Finset.le_max' lowers (lower i) (Finset.mem_image.mpr ⟨i, hiPos, rfl⟩)
      have hmul := (div_le_iff₀ hbi).mp hlow
      linarith
    · by_cases hneg : b i < 0
      · have hiNeg : i ∈ Neg := Finset.mem_filter.mpr ⟨hi, hneg⟩
        have hupper : t ≤ upper i := by
          apply (Finset.max'_le_iff lowers hLowers).2
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨j, hjPos, rfl⟩
          have hjmem : j ∈ S := (Finset.mem_filter.mp hjPos).1
          have hjpos : 0 < b j := (Finset.mem_filter.mp hjPos).2
          have hpair' := hpair j hjmem i hi hjpos hneg
          have hbi' : 0 < -b i := neg_pos.mpr hneg
          have hratio : lower j ≤ upper i := by
            apply (div_le_div_iff₀ hjpos hbi').2
            nlinarith
          exact hratio
        have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp hupper
        linarith
      · have hbi0 : b i = 0 := le_antisymm (le_of_not_gt hbi) (le_of_not_gt hneg)
        have ha := hzero i hi hbi0
        simpa [hbi0] using ha
  · by_cases hNeg : Neg.Nonempty
    · let uppers := Neg.image upper
      have hUppers : uppers.Nonempty := Finset.image_nonempty.mpr hNeg
      let t := uppers.min' hUppers
      refine ⟨t, ?_⟩
      intro i hi
      by_cases hbi : 0 < b i
      · exact (False.elim (hPos <| ⟨i, Finset.mem_filter.mpr ⟨hi, hbi⟩⟩))
      · by_cases hneg : b i < 0
        · have hiNeg : i ∈ Neg := Finset.mem_filter.mpr ⟨hi, hneg⟩
          have hupper : t ≤ upper i :=
            Finset.min'_le uppers (upper i) (Finset.mem_image.mpr ⟨i, hiNeg, rfl⟩)
          have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp hupper
          linarith
        · have hbi0 : b i = 0 := le_antisymm (le_of_not_gt hbi) (le_of_not_gt hneg)
          have ha := hzero i hi hbi0
          simpa [hbi0] using ha
    · refine ⟨0, ?_⟩
      intro i hi
      have hnotPos : ¬ 0 < b i := fun h => hPos ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      have hnotNeg : ¬ b i < 0 := fun h => hNeg ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      have hbi0 : b i = 0 := le_antisymm (le_of_not_gt hnotPos) (le_of_not_gt hnotNeg)
      simpa [hbi0] using hzero i hi hbi0



/-- A projection of a finitely described closed cone still has a finite half-space description when
each fiber is a translate of the supplied kernel direction. The proof is Fourier--Motzkin
elimination along that direction. -/
theorem properCone_map_dualFG_of_dualFG_of_oneDimensionalFibers
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [DecidableEq E] [DecidableEq F]
    (f : E →L[ℝ] F) (g : F →L[ℝ] E) (v : E)
    (hfg : ∀ y, f (g y) = y)
    (hv0 : f v = 0)
    (hdecomp : ∀ x, ∃ t : ℝ, x = g (f x) + t • v)
    (C : ProperCone ℝ E)
    (hC : (C : PointedCone ℝ E).DualFG (innerₗ E)) :
    (C.map f : PointedCone ℝ F).DualFG (innerₗ F) := by
  classical
  obtain ⟨S, hS⟩ := hC
  change PointedCone.dual (innerₗ E) (S : Set E) = (C : PointedCone ℝ E) at hS
  have hCset : (C : Set E) = (coneDual (S : Set E) : Set E) := by
    apply congrArg (fun K : PointedCone ℝ E => (K : Set E)) hS.symm
  let normal (s : E) : F := g.adjoint s
  let beta (s : E) : ℝ := ⟪s, v⟫_ℝ
  let alpha (s : E) (y : F) : ℝ := ⟪normal s, y⟫_ℝ
  let Pos := S.filter (fun s => 0 < beta s)
  let Neg := S.filter (fun s => beta s < 0)
  let Zero := S.filter (fun s => beta s = 0)
  let pairNormal (p : E × E) : F :=
    (-beta p.2) • normal p.1 + beta p.1 • normal p.2
  let T : Finset F := Zero.image normal ∪ (Pos.product Neg).image pairNormal
  have hinner (x : E) (t : ℝ) (ht : x = g (f x) + t • v) (s : E) :
      ⟪s, x⟫_ℝ = alpha s (f x) + beta s * t := by
    calc
      ⟪s, x⟫_ℝ = ⟪s, g (f x) + t • v⟫_ℝ := by nth_rw 1 [ht]
      _ = ⟪s, g (f x)⟫_ℝ + t * ⟪s, v⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]
      _ = ⟪normal s, f x⟫_ℝ + beta s * t := by
        rw [← g.adjoint_inner_left (f x) s]
        dsimp [normal, beta]
        ring
      _ = alpha s (f x) + beta s * t := rfl
  have hImageSub : f '' (C : Set E) ⊆ (coneDual (T : Set F) : Set F) := by
    rintro y ⟨x, hxC, rfl⟩
    have hxS : x ∈ coneDual (S : Set E) := by
      rw [hCset] at hxC
      exact hxC
    obtain ⟨t, ht⟩ := hdecomp x
    have hAlpha (s : E) : alpha s (f x) = ⟪s, x⟫_ℝ - beta s * t := by
      have hi := hinner x t ht s
      linarith
    apply mem_coneDual.mpr
    intro u hu
    rcases Finset.mem_union.mp hu with huZero | huPair
    · rcases Finset.mem_image.mp huZero with ⟨s, hsZero, rfl⟩
      have hsS : s ∈ S := (Finset.mem_filter.mp hsZero).1
      have hbeta : beta s = 0 := (Finset.mem_filter.mp hsZero).2
      have hxs := (mem_coneDual.mp hxS) hsS
      change 0 ≤ alpha s (f x)
      rw [hAlpha s]
      simpa [hbeta] using hxs
    · rcases Finset.mem_image.mp huPair with ⟨⟨s, j⟩, hp, rfl⟩
      have hsS : s ∈ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      have hjS : j ∈ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hsPos : 0 < beta s := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hjNeg : beta j < 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have hxs := (mem_coneDual.mp hxS) hsS
      have hxj := (mem_coneDual.mp hxS) hjS
      have hcombo : ⟪pairNormal (s, j), f x⟫_ℝ =
          (-beta j) * ⟪s, x⟫_ℝ + beta s * ⟪j, x⟫_ℝ := by
        calc
          ⟪pairNormal (s, j), f x⟫_ℝ =
              (-beta j) * alpha s (f x) + beta s * alpha j (f x) := by
                simp [pairNormal, normal, alpha, inner_add_left, real_inner_smul_left]
          _ = (-beta j) * (⟪s, x⟫_ℝ - beta s * t) +
              beta s * (⟪j, x⟫_ℝ - beta j * t) := by rw [hAlpha s, hAlpha j]
          _ = _ := by ring
      rw [hcombo]
      exact add_nonneg (mul_nonneg (le_of_lt (neg_pos.mpr hjNeg)) hxs)
        (mul_nonneg hsPos.le hxj)
  have hMapEq : (C.map f : Set F) = (coneDual (T : Set F) : Set F) := by
    ext y
    change y ∈ C.map f ↔ y ∈ coneDual (T : Set F)
    constructor
    · intro hy
      rw [ProperCone.mem_map] at hy
      exact closure_minimal hImageSub (coneDual (T : Set F)).isClosed hy
    · intro hy
      have hzero (s : E) (hs : s ∈ S) (hb : beta s = 0) : 0 ≤ alpha s y := by
        have hsZero : s ∈ Zero := Finset.mem_filter.mpr ⟨hs, hb⟩
        have hn : normal s ∈ T := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hsZero, rfl⟩)
        simpa [alpha, normal] using (mem_coneDual.mp hy) hn
      have hpair (s : E) (hs : s ∈ S) (j : E) (hj : j ∈ S)
          (hbs : 0 < beta s) (hbj : beta j < 0) :
          0 ≤ beta s * alpha j y - beta j * alpha s y := by
        have hsPos : s ∈ Pos := Finset.mem_filter.mpr ⟨hs, hbs⟩
        have hjNeg : j ∈ Neg := Finset.mem_filter.mpr ⟨hj, hbj⟩
        have hp : (s, j) ∈ Pos.product Neg := Finset.mem_product.mpr ⟨hsPos, hjNeg⟩
        have hn : pairNormal (s, j) ∈ T :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, j), hp, rfl⟩)
        have hy' := (mem_coneDual.mp hy) hn
        have hEq : ⟪pairNormal (s, j), y⟫_ℝ =
            beta s * alpha j y - beta j * alpha s y := by
          simp [pairNormal, normal, alpha, inner_add_left, real_inner_smul_left]
          ring
        rw [hEq] at hy'
        exact hy'
      obtain ⟨t, ht⟩ := exists_scalar_for_finite_linear_inequalities S
        (fun s => alpha s y) beta hzero hpair
      let x : E := g y + t • v
      have hxS : x ∈ coneDual (S : Set E) := by
        apply mem_coneDual.mpr
        intro s hs
        have hsineq := ht s hs
        have hcalc : ⟪s, x⟫_ℝ = alpha s y + beta s * t := by
          dsimp [x, alpha, normal, beta]
          rw [inner_add_right, real_inner_smul_right, ← g.adjoint_inner_left y s]
          ring
        rw [hcalc]
        exact hsineq
      have hxC : x ∈ C := by
        change x ∈ (C : Set E)
        rw [hCset]
        exact hxS
      have hfx : f x = y := by
        dsimp [x]
        simp [hfg, hv0]
      have himage : y ∈ f '' (C : Set E) := ⟨x, hxC, hfx⟩
      change y ∈ C.map f
      rw [ProperCone.mem_map]
      exact subset_closure himage
  have hMapEqCone : C.map f = coneDual (T : Set F) :=
    ProperCone.ext (fun y => Iff.of_eq (congrArg (fun U : Set F => y ∈ U) hMapEq))
  rw [hMapEqCone]
  change (PointedCone.dual (innerₗ F) (T : Set F)).DualFG (innerₗ F)
  exact PointedCone.DualFG.dual_of_finset (innerₗ F) T


/-- A finite family of cones with fibers directed by one supplied kernel vector inherits finite dual
representations from its source cones. -/
theorem linearImageFamily_hasDualFGCells_of_oneDimensionalFibers
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [DecidableEq E] [DecidableEq F] [CompleteSpace E]
    (f : E →L[ℝ] F) (g : F →L[ℝ] E) (v : E)
    (hfg : ∀ y, f (g y) = y) (hv0 : f v = 0)
    (hdecomp : ∀ x, ∃ t : ℝ, x = g (f x) + t • v)
    (G : Fan E) (hG : HasDualFGCells G) :
    HasDualFGCells (linearImageFamily f G) := by
  classical
  intro C hC
  change C ∈ G.image (fun D => ProperCone.map f D) at hC
  rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
  exact properCone_map_dualFG_of_dualFG_of_oneDimensionalFibers
    f g v hfg hv0 hdecomp D (hG D hD)

/-- The linear map appending a zero coordinate. -/
def appendZeroCoordinate (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  map_smul' c x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]


end FanRefinement
end CRNT
