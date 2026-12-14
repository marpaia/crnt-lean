import CRNT.Geometry.FanRefinement.HyperplaneArrangement

namespace CRNT

namespace FanRefinement

open scoped InnerProductSpace
open CRNT.Faithful ZeroSeparatingInduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower-dimensional base tile cut out by a fan arrangement, expressed in the coordinate
function space used by the one-bit fiber blueprint. The arrangement itself lives in
`EuclideanSpace`, where the fan's inner-product geometry is available; `EuclideanSpace.equiv`
transports its cells to the coordinate chart without changing their topology. -/
noncomputable def euclideanHyperplaneArrangementBaseTile {n : ℕ}
    (base : Set (Fin n → ℝ)) (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hFdual : HasDualFGCells F) :
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} → Set (Fin n → ℝ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  exact fun C => e '' (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n))))

/-- The coordinate-space tile cut out by an arbitrary proper cone, before restricting its label
to the finite arrangement family. Keeping this untagged form lets the well-founded face task
retain its geometric output at every predecessor. -/
noncomputable def euclideanProperConeBaseTile {n : ℕ} (base : Set (Fin n → ℝ))
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) : Set (Fin n → ℝ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  exact e '' (baseE ∩ (C : Set (EuclideanSpace ℝ (Fin n))))

/-- Exposed-face incidence gives genuine nesting of the untagged projected cone tiles. -/
theorem euclideanProperConeBaseTile_mono {n : ℕ}
    (base : Set (Fin n → ℝ)) {G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hsubset : (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ C) :
    euclideanProperConeBaseTile base G ⊆ euclideanProperConeBaseTile base C := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  change e '' (baseE ∩ (G : Set (EuclideanSpace ℝ (Fin n)))) ⊆
    e '' (baseE ∩ (C : Set (EuclideanSpace ℝ (Fin n))))
  apply Set.image_mono
  intro x hx
  exact ⟨hx.1, hsubset hx.2⟩

/-- Projected cone/small-tile patch for a pair label, used for the exact common seam of two
incident small tiles. -/
noncomputable def euclideanProperConeSmallTilePairBaseTile {n : ℕ} {ι : Type*}
    (base : Set (Fin n → ℝ)) (smallTile : ι → Set (Fin n → ℝ)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × (ι × ι) → Set (Fin n → ℝ) :=
  fun p => euclideanProperConeBaseTile base p.1 ∩
    (smallTile p.2.1 ∩ smallTile p.2.2)

/-- Single-tile strip labels and pair-labelled seam labels in one common task base family. -/
noncomputable def euclideanProperConeMixedTileBaseTile {n : ℕ} {ι : Type*}
    (base : Set (Fin n → ℝ)) (smallTile : ι → Set (Fin n → ℝ)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × Sum ι (ι × ι) → Set (Fin n → ℝ)
  | (C, .inl i) => euclideanProperConeBaseTile base C ∩ smallTile i
  | (C, .inr (i, j)) => euclideanProperConeBaseTile base C ∩ (smallTile i ∩ smallTile j)

/-- The underlying set of an exposed face lies in its parent cone. -/
theorem properCone_subset_of_isExposedFaceOf {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G C : ProperCone ℝ E} (hface : IsExposedFaceOf G C) :
    (G : Set E) ⊆ C := by
  rcases hface with ⟨a, ha, hfaceEq⟩
  intro x hx
  have hx' : x ∈ (exposedFace (C : PointedCone ℝ E) a : Set E) := by
    rw [← hfaceEq]
    exact hx
  exact exposedFace_subset (C : PointedCone ℝ E) a hx'

/-- Specialization of the patch monotonicity theorem to the projected cone arrangement crossed
with a small blueprint tile. Thus every exposed-face predecessor has its actual strip or endpoint
patch contained in the corresponding parent patch, with the projected small-tile label fixed. -/
theorem euclideanArrangementTaskPatch_mono_of_commonFace {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (smallTile : ι → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (k : ι)
    (hface : IsExposedFaceOf G C) (cell : OneBitFiberCell m) :
    oneBitFanFaceTaskPatch facePatch
        (fun p : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι =>
          euclideanProperConeBaseTile base p.1 ∩ smallTile p.2)
        lower upper ((G, k), cell) ⊆
      oneBitFanFaceTaskPatch facePatch
        (fun p : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι =>
          euclideanProperConeBaseTile base p.1 ∩ smallTile p.2)
        lower upper ((C, k), cell) := by
  apply oneBitFanFaceTaskPatch_mono_of_commonFace facePatch _ lower upper ?_ G C k hface cell
  intro G C hface k
  exact Set.inter_subset_inter
    (euclideanProperConeBaseTile_mono base (properCone_subset_of_isExposedFaceOf hface))
    (fun _ hx => hx)

/-- Every endpoint graph lies in either adjacent closed strip. -/
theorem projectionFiberSubdivisionEndpointGraphPoint_mem_adjacentTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin (m + 1))
    (j : Fin (m + 2)) (hadjacent : j = i.castSucc ∨ j = i.succ)
    (y : Fin n → ℝ) (hy : y ∈ base) :
    projectionFiberSubdivisionEndpointGraphPoint lower upper j y ∈
      projectionFiberSubdivisionTile base lower upper i := by
  change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y
    (projectionFiberSubdivisionEndpoint lower upper j y) ∈ _
  rw [mem_projectionFiberSubdivisionTile_snoc_iff]
  refine ⟨hy, ?_, ?_⟩
  · rcases hadjacent with hleft | hright
    · rw [hleft]
    · rw [hright]
      have hmono := tileScaleInterpolation_monotone_of_le (m := m) (horder y hy)
      have hindex : i.castSucc ≤ i.succ := by
        apply Fin.le_iff_val_le_val.mpr
        simp
      simpa [projectionFiberSubdivisionEndpoint] using hmono hindex
  · rcases hadjacent with hleft | hright
    · rw [hleft]
      have hmono := tileScaleInterpolation_monotone_of_le (m := m) (horder y hy)
      have hindex : i.castSucc ≤ i.succ := by
        apply Fin.le_iff_val_le_val.mpr
        simp
      simpa [projectionFiberSubdivisionEndpoint] using hmono hindex
    · rw [hright]

/-- A pair-labelled common seam output is contained in the left incident strip output. The
projected face inclusion and the first small-tile factor provide the required base inclusion. -/
theorem fanSmallTilePairEndpointTaskPatch_subset_leftStrip {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (smallTile : ι → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (i j : ι)
    (endpoint : Fin (m + 2)) (strip : Fin (m + 1))
    (hface : IsExposedFaceOf G C)
    (hadjacent : endpoint = strip.castSucc ∨ endpoint = strip.succ)
    (horder : ∀ y ∈ euclideanProperConeBaseTile base C ∩ smallTile i,
      lower y ≤ upper y) :
    oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((G, Sum.inr (i, j)), .endpoint endpoint) ⊆
      oneBitFanFaceTaskPatch facePatch (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((C, Sum.inl i), .strip strip) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨y, hy, rfl⟩
  change y ∈ euclideanProperConeBaseTile base G ∩ (smallTile i ∩ smallTile j) at hy
  apply projectionFiberSubdivisionEndpointGraphPoint_mem_adjacentTile
    (euclideanProperConeBaseTile base C ∩ smallTile i) lower upper horder strip endpoint
    hadjacent y
  exact ⟨euclideanProperConeBaseTile_mono base
    (properCone_subset_of_isExposedFaceOf hface) hy.1, hy.2.1⟩

/-- The same common seam output lies in the right incident strip output. -/
theorem fanSmallTilePairEndpointTaskPatch_subset_rightStrip {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (smallTile : ι → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (i j : ι)
    (endpoint : Fin (m + 2)) (strip : Fin (m + 1))
    (hface : IsExposedFaceOf G C)
    (hadjacent : endpoint = strip.castSucc ∨ endpoint = strip.succ)
    (horder : ∀ y ∈ euclideanProperConeBaseTile base C ∩ smallTile j,
      lower y ≤ upper y) :
    oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((G, Sum.inr (i, j)), .endpoint endpoint) ⊆
      oneBitFanFaceTaskPatch facePatch (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((C, Sum.inl j), .strip strip) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨y, hy, rfl⟩
  change y ∈ euclideanProperConeBaseTile base G ∩ (smallTile i ∩ smallTile j) at hy
  apply projectionFiberSubdivisionEndpointGraphPoint_mem_adjacentTile
    (euclideanProperConeBaseTile base C ∩ smallTile j) lower upper horder strip endpoint
    hadjacent y
  exact ⟨euclideanProperConeBaseTile_mono base
    (properCone_subset_of_isExposedFaceOf hface) hy.1, hy.2.2⟩

/-- A fiber-endpoint dependency gives inclusion of the actual endpoint task patch in its incident
strip patch, provided projected face tiles are nested. -/
theorem oneBitFanFaceTaskPatch_mono_of_fiberEndpoint {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ))
    (baseTile : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (hbaseTile : ∀ {G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))},
      IsExposedFaceOf G C → ∀ k, baseTile (G, k) ⊆ baseTile (C, k))
    (G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (k : ι)
    (i : Fin (m + 1)) (j : Fin (m + 2)) (hface : IsExposedFaceOf G C)
    (hadjacent : j = i.castSucc ∨ j = i.succ)
    (horder : ∀ y ∈ baseTile (C, k), lower y ≤ upper y) :
    oneBitFanFaceTaskPatch facePatch baseTile lower upper ((G, k), .endpoint j) ⊆
      oneBitFanFaceTaskPatch facePatch baseTile lower upper ((C, k), .strip i) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨y, hy, rfl⟩
  exact projectionFiberSubdivisionEndpointGraphPoint_mem_adjacentTile
    (baseTile (C, k)) lower upper horder i j hadjacent y (hbaseTile hface k hy)

/-- Every edge of the well-founded task relation carries an inclusion between its concrete
geometric outputs. Face edges use projected-tile nesting; endpoint edges use the shared closed
fiber subdivision. -/
theorem oneBitFanFaceDependency.taskPatch_subset {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ))
    (baseTile : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (hbaseTile : ∀ {G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))},
      IsExposedFaceOf G C → ∀ k, baseTile (G, k) ⊆ baseTile (C, k))
    (horder : ∀ C k y, y ∈ baseTile (C, k) → lower y ≤ upper y)
    {predecessor task : OneBitFanFaceTask (EuclideanSpace ℝ (Fin n)) ι m}
    (hdep : OneBitFanFaceDependency predecessor task) :
    oneBitFanFaceTaskPatch facePatch baseTile lower upper predecessor ⊆
      oneBitFanFaceTaskPatch facePatch baseTile lower upper task := by
  cases hdep with
  | fanFace C G k i hface hne =>
      exact oneBitFanFaceTaskPatch_mono_of_commonFace facePatch baseTile lower upper
        hbaseTile G C k hface (.strip i)
  | fanFaceEndpoint C G k j hface hne =>
      exact oneBitFanFaceTaskPatch_mono_of_commonFace facePatch baseTile lower upper
        hbaseTile G C k hface (.endpoint j)
  | fiberEndpoint C G k i j hface hadjacent =>
      exact oneBitFanFaceTaskPatch_mono_of_fiberEndpoint facePatch baseTile lower upper
        hbaseTile G C k i j hface hadjacent (horder C k)

/-- Every edge in the mixed product-seam recursion is still an inclusion between the concrete
patches: inherited edges use the ordinary face/fiber proof, while pair-labelled seam edges use
the actual adjacent-strip endpoint containment. -/
theorem oneBitFanFaceSeamDependency.taskPatch_subset {n m : ℕ} {ι : Type*}
    (facePatch : Set (Fin (n + 1) → ℝ))
    (base : Set (Fin n → ℝ)) (smallTile : ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ C label y, y ∈ euclideanProperConeMixedTileBaseTile base smallTile
      (C, label) → lower y ≤ upper y)
    {predecessor task : OneBitFanFaceTask
      (EuclideanSpace ℝ (Fin n)) (Sum ι (ι × ι)) m}
    (hdep : OneBitFanFaceSeamDependency predecessor task) :
    oneBitFanFaceTaskPatch facePatch (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper predecessor ⊆
      oneBitFanFaceTaskPatch facePatch (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper task := by
  have hbaseTile : ∀ {G C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))},
      IsExposedFaceOf G C → ∀ label,
        euclideanProperConeMixedTileBaseTile base smallTile (G, label) ⊆
          euclideanProperConeMixedTileBaseTile base smallTile (C, label) := by
    intro G C hface label
    cases label with
    | inl i =>
        exact Set.inter_subset_inter
          (euclideanProperConeBaseTile_mono base
            (properCone_subset_of_isExposedFaceOf hface)) (fun _ hx => hx)
    | inr ij =>
        exact Set.inter_subset_inter
          (euclideanProperConeBaseTile_mono base
            (properCone_subset_of_isExposedFaceOf hface)) (fun _ hx => hx)
  cases hdep with
  | inherited hdep =>
      exact oneBitFanFaceDependency.taskPatch_subset facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile) lower upper
        hbaseTile (fun C label y hy => horder C label y hy) hdep
  | productSeamLeft C G i j k endpoint hface hadjacent =>
      exact fanSmallTilePairEndpointTaskPatch_subset_leftStrip facePatch base smallTile
        lower upper G C i j endpoint k hface hadjacent
        (fun y hy => horder C (Sum.inl i) y hy)
  | productSeamRight C G i j k endpoint hface hadjacent =>
      exact fanSmallTilePairEndpointTaskPatch_subset_rightStrip facePatch base smallTile
        lower upper G C i j endpoint k hface hadjacent
        (fun y hy => horder C (Sum.inl j) y hy)

/-- A compact one-bit cover is exactly covered by its face-task strip outputs whenever its base
labels are realized by the corresponding projected cone/small-tile patches. This connects the
recursive task geometry to the actual finite blueprint cover. -/
theorem compactOneBitFiberPatchCover_taskPatch_cover_of_baseTile_eq {n : ℕ}
    {τ ι : Type*} [Fintype τ]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : τ → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (smallTile : ι → Set (Fin n → ℝ))
    (encode : τ → ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι)
    (hbaseTile : ∀ p, baseTile p =
      euclideanProperConeBaseTile base (encode p).1 ∩ smallTile (encode p).2) :
    facePatch = ⋃ p : Σ q : τ, Fin (cover.tiling.subdivisionCount + 1),
      oneBitFanFaceTaskPatch facePatch
        (fun q => euclideanProperConeBaseTile base q.1 ∩ smallTile q.2)
        lower upper ((encode p.1, .strip p.2)) := by
  calc
    facePatch = ⋃ p : Σ q : τ, Fin (cover.tiling.subdivisionCount + 1),
        facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 :=
      cover.facePatch_eq_iUnion_tiles
    _ = ⋃ p : Σ q : τ, Fin (cover.tiling.subdivisionCount + 1),
        oneBitFanFaceTaskPatch facePatch
          (fun q => euclideanProperConeBaseTile base q.1 ∩ smallTile q.2)
          lower upper ((encode p.1, .strip p.2)) := by
      apply Set.iUnion_congr
      rintro ⟨q, i⟩
      rw [hbaseTile q]
      rfl

/-- Arrangement atlas specialization of `taskPatch_cover_of_baseTile_eq`: the actual compact
fan/small-tile cover is indexed by arrangement cells, and its pieces are exactly the corresponding
one-bit face-task outputs. -/
theorem CompactOneBitFiberPatchCover.arrangementTaskPatch_cover {n : ℕ} {ι : Type*}
    [Fintype ι] {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (smallTile : ι → Set (Fin n → ℝ))
    (cover : ZeroSeparatingInduction.CompactOneBitFiberPatchCover facePatch base
      (fun p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι =>
          euclideanHyperplaneArrangementBaseTile base F hFdual p.1 ∩ smallTile p.2)
      lower upper epsilon) :
    facePatch = ⋃ p : Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι,
        Fin (cover.tiling.subdivisionCount + 1),
      oneBitFanFaceTaskPatch facePatch
        (fun q : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) × ι =>
          euclideanProperConeBaseTile base q.1 ∩ smallTile q.2)
        lower upper ((p.1.1.1, p.1.2), .strip p.2) := by
  apply compactOneBitFiberPatchCover_taskPatch_cover_of_baseTile_eq
    cover smallTile (fun p => (p.1.1, p.2))
  intro p
  rfl

/-- A normal lying in an arrangement chamber labels the whole projected tile with a coarse fan
cell whose toric polar field points into the normal's half-space. The coordinate-space tile is
transported back to Euclidean coordinates only for its cone label; the inwardness statement is in
the inner-product space used by the toric differential inclusion. -/
theorem euclideanHyperplaneArrangementBaseTile_inward_normal_label {n : ℕ}
    (base : Set (Fin n → ℝ)) (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hF : IsPolyhedralFan F) (hFdual : HasDualFGCells F)
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (C.1 : Set _)) :
    ∃ D ∈ F,
      euclideanHyperplaneArrangementBaseTile base F hFdual C ⊆
        (EuclideanSpace.equiv (Fin n) ℝ) '' (D : Set (EuclideanSpace ℝ (Fin n))) ∧
      (coneDual (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ⊆
        {w | 0 ≤ ⟪v, w⟫_ℝ} := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨D, hD, hCD⟩ :=
    hyperplaneArrangementFamily_refines_of_dualFG hF hFdual C.1 C.2
  refine ⟨D, hD, ?_, ?_⟩
  · intro x hx
    change x ∈ e '' (e.symm '' base ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hCD hy.2, rfl⟩
  · exact coneDual_subset_dualHalfPlane_of_mem (hCD hv)

/-- The intersection of two coordinate-transported arrangement base tiles is cut from their
actual common fan face, with the exposed-face certificates and rank drops retained for the
lexicographic fill order. -/
theorem euclideanHyperplaneArrangementBaseTile_intersection {n : ℕ}
    (base : Set (Fin n → ℝ)) (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hFdual : HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)),
      euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
        euclideanHyperplaneArrangementBaseTile base F hFdual D =
          euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∧
      IsExposedFaceOf G C.1 ∧ IsExposedFaceOf G D.1 ∧
      (G ≠ C.1 → coneSpanRank G < coneSpanRank C.1) ∧
      (G ≠ D.1 → coneSpanRank G < coneSpanRank D.1) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  obtain ⟨G, hG, hcommon, hGC, hGD, hrankC, hrankD⟩ :=
    hyperplaneArrangement_commonFace_rank_decrease C.2 D.2
  have hmeet :
      (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) ∩
          (baseE ∩ (D.1 : Set (EuclideanSpace ℝ (Fin n)))) =
        baseE ∩ (G : Set (EuclideanSpace ℝ (Fin n)) ) := by
    ext x
    simp [hcommon, and_assoc, and_left_comm, and_comm]
  refine ⟨G, hG, ?_, hGC, hGD, hrankC, hrankD⟩
  change e '' (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) ∩
      e '' (baseE ∩ (D.1 : Set (EuclideanSpace ℝ (Fin n)))) =
    e '' (baseE ∩ (G : Set (EuclideanSpace ℝ (Fin n))))
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    have hba : b = a := e.injective hab
    subst b
    have hcommonMem : a ∈
        (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) ∩
          (baseE ∩ (D.1 : Set (EuclideanSpace ℝ (Fin n)))) := ⟨ha, hb⟩
    have hmeetMem := congrArg (fun s : Set (EuclideanSpace ℝ (Fin n)) => a ∈ s) hmeet
    have hGmem : a ∈ baseE ∩ (G : Set (EuclideanSpace ℝ (Fin n))) :=
      hmeetMem.mp hcommonMem
    exact ⟨a, hGmem, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have hmeetMem := congrArg (fun s : Set (EuclideanSpace ℝ (Fin n)) => a ∈ s) hmeet
    have hcommonMem := hmeetMem.mpr ha
    exact ⟨⟨a, hcommonMem.1, rfl⟩, a, hcommonMem.2, rfl⟩

/-- Craciun v3, §7.4.3: neighboring one-bit strips above arrangement tiles meet on the endpoint
graph over their actual common lower-dimensional arrangement face. The returned face label carries
its exposed-face rank certificates, giving the lexicographic fill a well-founded geometric
dependency. -/
theorem euclideanHyperplaneArrangementBaseTiles_adjacentStrip_seam {n : ℕ}
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (cover : CompactOneBitFiberPatchCover facePatch base
      (euclideanHyperplaneArrangementBaseTile base F hFdual) lower upper epsilon)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)})
    (horder : ∀ y ∈
      euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
        euclideanHyperplaneArrangementBaseTile base F hFdual D,
      lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)),
      IsExposedFaceOf G C.1 ∧ IsExposedFaceOf G D.1 ∧
      (G ≠ C.1 → coneSpanRank G < coneSpanRank C.1) ∧
      (G ≠ D.1 → coneSpanRank G < coneSpanRank D.1) ∧
      (C.1 ≠ D.1 → ProperExposedFaceDependency G C.1 ∨
        ProperExposedFaceDependency G D.1) ∧
      (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual C) lower upper k.castSucc) ∩
        (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual D) lower upper k.succ) =
      facePatch ∩ (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
          euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ := by
  obtain ⟨G, hG, hintersection, hGC, hGD, hrankC, hrankD⟩ :=
    euclideanHyperplaneArrangementBaseTile_intersection base F hFdual C D
  refine ⟨G, hG, hGC, hGD, hrankC, hrankD, ?_, ?_⟩
  · intro hCD
    by_cases hGC' : G = C.1
    · right
      constructor
      · simpa [hGC'] using hGD
      · intro hGD'
        apply hCD
        apply SetLike.coe_injective
        calc
          (C.1 : Set (EuclideanSpace ℝ (Fin n))) = G := by rw [hGC']
          _ = D.1 := congrArg (fun H : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) =>
            (H : Set (EuclideanSpace ℝ (Fin n)))) hGD'
    · left
      exact ⟨hGC, hGC'⟩
  · rw [← hintersection]
    exact cover.adjacent_base_tiles_share_seam C D horder k

/-- Every adjacent-strip seam in the arrangement cover is a strict dependency of both incident
strip tasks in the combined fan/one-bit face order. This also handles `C = D`: the endpoint graph
still has one less dimension than either interval strip. -/
theorem euclideanHyperplaneArrangementBaseTiles_adjacentStrip_seam_dependency
    {n : ℕ} {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (cover : CompactOneBitFiberPatchCover facePatch base
      (euclideanHyperplaneArrangementBaseTile base F hFdual) lower upper epsilon)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)})
    (horder : ∀ y ∈
      euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
        euclideanHyperplaneArrangementBaseTile base F hFdual D,
      lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)),
      IsExposedFaceOf G C.1 ∧ IsExposedFaceOf G D.1 ∧
      OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := Unit)
        (m := cover.tiling.subdivisionCount)
        ((G, ()), .endpoint k.succ.castSucc) ((C.1, ()), .strip k.castSucc) ∧
      OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := Unit)
        (m := cover.tiling.subdivisionCount)
        ((G, ()), .endpoint k.succ.castSucc) ((D.1, ()), .strip k.succ) ∧
      (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual C) lower upper k.castSucc) ∩
        (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual D) lower upper k.succ) =
      facePatch ∩ (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
          euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ := by
  obtain ⟨G, hG, hGC, hGD, _, _, _, hseam⟩ :=
    euclideanHyperplaneArrangementBaseTiles_adjacentStrip_seam F hFdual cover C D horder k
  have hindex : k.succ.castSucc = k.castSucc.succ := by
    apply Fin.ext
    simp
  refine ⟨G, hG, hGC, hGD, ?_, ?_, hseam⟩
  · exact OneBitFanFaceDependency.fiberEndpoint C.1 G () k.castSucc
      k.succ.castSucc hGC (Or.inr hindex)
  · exact OneBitFanFaceDependency.fiberEndpoint D.1 G () k.succ
      k.succ.castSucc hGD (Or.inl rfl)

/-- Craciun's one-bit fiber subdivision can be placed over the finite central arrangement of a
complete fan in Euclidean coordinates. This is the coordinate bridge between the fan-label
refinement and the projected-base tiles of §7.4.3: the tiles cover the original base, are compact
with disjoint interiors, and each retains a containing coarse-fan cell label. -/
theorem exists_compactOneBitFiberPatchCover_of_euclideanHyperplaneArrangement {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (hbaseCompact : IsCompact base)
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)))
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hF : IsPolyhedralFan F)
    (hFdual : HasDualFGCells F) :
    ∃ cover : CompactOneBitFiberPatchCover facePatch base
        (euclideanHyperplaneArrangementBaseTile base F hFdual) lower upper epsilon,
      ∀ C, ∃ D ∈ F,
        euclideanHyperplaneArrangementBaseTile base F hFdual C ⊆
          (EuclideanSpace.equiv (Fin n) ℝ) '' (D : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ k : Fin (cover.tiling.subdivisionCount + 1),
          (facePatch ∩ projectionFiberSubdivisionTile
            (euclideanHyperplaneArrangementBaseTile base F hFdual C) lower upper k).Nonempty →
          ∃ x, x ∈ facePatch ∩ projectionFiberSubdivisionTile
              (euclideanHyperplaneArrangementBaseTile base F hFdual C) lower upper k ∧
            forgetLastCoordinate n x ∈
              (EuclideanSpace.equiv (Fin n) ℝ) '' (D : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let fine := hyperplaneArrangementFamily (fanNormalSet F hFdual)
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  let baseTile := euclideanHyperplaneArrangementBaseTile base F hFdual
  have hfine : IsPolyhedralFan fine :=
    hyperplaneArrangementFamily_isPolyhedralFan (fanNormalSet F hFdual)
  have hbaseEcompact : IsCompact baseE := hbaseCompact.image e.symm.continuous
  have hpatch := compactSet_hyperplaneArrangement_patchCover baseE hbaseEcompact hF hFdual
  rcases hpatch with ⟨hcompactTile, hcoverE, hcoarseLabel, _, hinteriors⟩
  have hfineCovers (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ ⋃ C ∈ fine, (C : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hyperplaneArrangementFamily_covers (fanNormalSet F hFdual)]
    simp
  have hbaseCover : base = ⋃ C, baseTile C := by
    ext x
    constructor
    · intro hx
      have hy : e.symm x ∈ baseE := ⟨x, hx, rfl⟩
      have hy' : e.symm x ∈ ⋃ C ∈ fine, baseE ∩ (C : Set (EuclideanSpace ℝ (Fin n))) := by
        rcases Set.mem_iUnion.mp (hfineCovers (e.symm x)) with ⟨C, hC⟩
        rcases Set.mem_iUnion.mp hC with ⟨hC, hyC⟩
        exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC, ⟨hy, hyC⟩⟩⟩
      rcases Set.mem_iUnion.mp hy' with ⟨C, hC⟩
      rcases Set.mem_iUnion.mp hC with ⟨hC, hyC⟩
      refine Set.mem_iUnion.mpr ⟨⟨C, hC⟩, ?_⟩
      exact ⟨e.symm x, ⟨hy, hyC.2⟩, e.apply_symm_apply x⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨C, hxC⟩
      change x ∈ e '' (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) at hxC
      rcases hxC with ⟨y, hy, rfl⟩
      rcases hy.1 with ⟨z, hz, hzy⟩
      have heq : e y = z := by rw [← hzy, e.apply_symm_apply]
      rw [heq]
      exact hz
  have htileCompact : ∀ C, IsCompact (baseTile C) := by
    intro C
    change IsCompact (e '' (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))))
    exact (hcompactTile C.1 C.2).image e.continuous
  have htileInteriorsDisjoint : ∀ C D, C ≠ D →
      interior (baseTile C) ∩ interior (baseTile D) = ∅ := by
    intro C D hCD
    have hcones : C.1 ≠ D.1 := by
      intro hEq
      exact hCD (Subtype.ext hEq)
    let tileC : Set (EuclideanSpace ℝ (Fin n)) := baseE ∩ (C.1 : Set _)
    let tileD : Set (EuclideanSpace ℝ (Fin n)) := baseE ∩ (D.1 : Set _)
    have hCeq : baseTile C = e '' tileC := rfl
    have hDeq : baseTile D = e '' tileD := rfl
    have hCpre : e ⁻¹' (e '' tileC) = tileC := by
      ext y
      simp
    have hDpre : e ⁻¹' (e '' tileD) = tileD := by
      ext y
      simp
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [hCeq, hDeq] at hx
    have hyC : e.symm x ∈ interior tileC := by
      have hxpre : e.symm x ∈ e ⁻¹' interior (e '' tileC) := by
        change e (e.symm x) ∈ interior (e '' tileC)
        simpa using hx.1
      have := (preimage_interior_subset_interior_preimage (t := e '' tileC)
        e.continuous) hxpre
      simpa [hCpre] using this
    have hyD : e.symm x ∈ interior tileD := by
      have hxpre : e.symm x ∈ e ⁻¹' interior (e '' tileD) := by
        change e (e.symm x) ∈ interior (e '' tileD)
        simpa using hx.2
      have := (preimage_interior_subset_interior_preimage (t := e '' tileD)
        e.continuous) hxpre
      simpa [hDpre] using this
    have hy : e.symm x ∈ interior tileC ∩ interior tileD := ⟨hyC, hyD⟩
    have hdis := hinteriors C.1 C.2 D.1 D.2 hcones
    rw [hdis] at hy
    simpa using hy
  let cover := compactOneBitFiberPatchCover_of_compactBand
    facePatch hfaceCompact base baseTile lower upper epsilon hbaseCover htileCompact
    htileInteriorsDisjoint hlower hupper horder hepsilon hfaceBand
  refine ⟨cover, ?_⟩
  intro C
  obtain ⟨D, hD, hsubset⟩ := hcoarseLabel C.1 C.2
  have htileLabel : baseTile C ⊆ e '' (D : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    change x ∈ e '' (baseE ∩ (C.1 : Set (EuclideanSpace ℝ (Fin n)))) at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hsubset hy, rfl⟩
  refine ⟨D, hD, htileLabel, ?_⟩
  intro k hne
  obtain ⟨x, hx, hprojected⟩ :=
    cover.exists_restricted_tile_basepoint_incidence ⟨C, k⟩ hne
  exact ⟨x, hx, htileLabel hprojected⟩

/-- Intersect a small projected-patch cover with the central arrangement of a fan. The product
labels retain both properties needed by Craciun's next fill: each tile remains small enough for its
local wall chart, and its first coordinate names the actual fan cell whose common faces order the
recursive seam tasks. -/
noncomputable def exists_small_fan_labeledOneBitFiberPatchCover {n : ℕ} {ι : Type*} [Fintype ι]
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (smallTile : ι → Set (Fin n → ℝ))
    (hsmallCover : base = ⋃ i, smallTile i)
    (hsmallCompact : ∀ i, IsCompact (smallTile i))
    (hsmallDisjoint : ∀ i j, i ≠ j →
      interior (smallTile i) ∩ interior (smallTile j) = ∅)
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)))
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hF : IsPolyhedralFan F)
    (hFdual : HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}] :
    CompactOneBitFiberPatchCover facePatch base
      (fun p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι =>
          euclideanHyperplaneArrangementBaseTile base F hFdual p.1 ∩ smallTile p.2)
      lower upper epsilon := by
  classical
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let baseE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' base
  let fanTile := euclideanHyperplaneArrangementBaseTile base F hFdual
  let productTile : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι → Set (Fin n → ℝ) :=
    fun p => fanTile p.1 ∩ smallTile p.2
  have hfanCovers (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ ⋃ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
        (C : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hyperplaneArrangementFamily_covers (fanNormalSet F hFdual)]
    simp
  have hbaseCover : base = ⋃ p, productTile p := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp (hfanCovers (e.symm x)) with ⟨C, hCmem⟩
      rcases Set.mem_iUnion.mp hCmem with ⟨hC, hxC⟩
      rcases Set.mem_iUnion.mp (show x ∈ ⋃ i, smallTile i from by rw [← hsmallCover]; exact hx)
        with ⟨i, hxi⟩
      refine Set.mem_iUnion.mpr ⟨(⟨C, hC⟩, i), ?_⟩
      change x ∈ fanTile ⟨C, hC⟩ ∩ smallTile i
      refine ⟨?_, hxi⟩
      change x ∈ e '' (baseE ∩ (C : Set (EuclideanSpace ℝ (Fin n))))
      exact ⟨e.symm x, ⟨⟨x, hx, rfl⟩, hxC⟩, e.apply_symm_apply x⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
      rcases hp.1 with ⟨y, hy, hxy⟩
      rcases hy.1 with ⟨x', hx', hxy'⟩
      have hxy'' : e y = x' := by
        calc
          e y = e (e.symm x') := congrArg e hxy'.symm
          _ = x' := e.apply_symm_apply x'
      have hxEq : x = x' := hxy.symm.trans hxy''
      exact hxEq.symm ▸ hx'
  have hbaseCompact : IsCompact base := by
    rw [hsmallCover]
    exact isCompact_iUnion hsmallCompact
  have hbaseEcompact : IsCompact baseE := hbaseCompact.image e.symm.continuous
  have hpatch := compactSet_hyperplaneArrangement_patchCover baseE hbaseEcompact hF hFdual
  rcases hpatch with ⟨hcompactFanTile, _, _, _, hfanInteriors⟩
  have hproductCompact : ∀ p, IsCompact (productTile p) := by
    intro p
    exact ((hcompactFanTile p.1.1 p.1.2).image e.continuous).inter (hsmallCompact p.2)
  have hproductDisjoint : ∀ p q, p ≠ q →
      interior (productTile p) ∩ interior (productTile q) = ∅ := by
    intro p q hpq
    have hfanP : interior (productTile p) ⊆ interior (fanTile p.1) :=
      interior_mono Set.inter_subset_left
    have hfanQ : interior (productTile q) ⊆ interior (fanTile q.1) :=
      interior_mono Set.inter_subset_left
    by_cases hcells : p.1 = q.1
    · have hsmallne : p.2 ≠ q.2 := by
        intro heq
        apply hpq
        exact Prod.ext hcells heq
      have hs := hsmallDisjoint p.2 q.2 hsmallne
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hxsmall : x ∈ interior (smallTile p.2) ∩ interior (smallTile q.2) := by
        refine ⟨?_, ?_⟩
        · exact interior_mono Set.inter_subset_right hx.1
        · exact interior_mono Set.inter_subset_right hx.2
      rw [hs] at hxsmall
      exact hxsmall
    · have hconeNe : p.1.1 ≠ q.1.1 := by
        intro hEq
        apply hcells
        exact Subtype.ext hEq
      have hf := hfanInteriors p.1.1 p.1.2 q.1.1 q.1.2 hconeNe
      let tileP : Set (EuclideanSpace ℝ (Fin n)) := baseE ∩ (p.1.1 : Set _)
      let tileQ : Set (EuclideanSpace ℝ (Fin n)) := baseE ∩ (q.1.1 : Set _)
      have hpEq : fanTile p.1 = e '' tileP := rfl
      have hqEq : fanTile q.1 = e '' tileQ := rfl
      have hpPre : e ⁻¹' (e '' tileP) = tileP := by ext y; simp
      have hqPre : e ⁻¹' (e '' tileQ) = tileQ := by ext y; simp
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hyP : e.symm x ∈ interior tileP := by
        have hpre : e.symm x ∈ e ⁻¹' interior (e '' tileP) := by
          change e (e.symm x) ∈ interior (e '' tileP)
          simpa [hpEq] using hfanP hx.1
        have hpre' := (preimage_interior_subset_interior_preimage (t := e '' tileP)
          e.continuous) hpre
        simpa [hpPre] using hpre'
      have hyQ : e.symm x ∈ interior tileQ := by
        have hpre : e.symm x ∈ e ⁻¹' interior (e '' tileQ) := by
          change e (e.symm x) ∈ interior (e '' tileQ)
          simpa [hqEq] using hfanQ hx.2
        have hpre' := (preimage_interior_subset_interior_preimage (t := e '' tileQ)
          e.continuous) hpre
        simpa [hqPre] using hpre'
      have hboth : e.symm x ∈ interior tileP ∩ interior tileQ := ⟨hyP, hyQ⟩
      rw [hf] at hboth
      exact hboth
  exact compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base productTile
    lower upper epsilon hbaseCover hproductCompact hproductDisjoint hlower hupper horder
    hepsilon hfaceBand

/-- In the product small-patch/fan cover, adjacent fiber strips meet over the exact intersection
of the two small patches with their actual common fan face. The shared endpoint task is strictly
lower than both incident strip tasks in the combined well-founded face order. -/
theorem fanSmallProductTile_adjacentStrip_seam {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {smallTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ} (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hFdual : HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}]
    (cover : CompactOneBitFiberPatchCover facePatch base
      (fun p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι =>
          euclideanHyperplaneArrangementBaseTile base F hFdual p.1 ∩ smallTile p.2)
      lower upper epsilon)
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) (i j : ι)
    (k : Fin cover.tiling.subdivisionCount) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)),
      (C.1 ≠ D.1 → ProperExposedFaceDependency G C.1 ∨
        ProperExposedFaceDependency G D.1) ∧
      OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, i), .endpoint k.succ.castSucc)
          ((C.1, i), .strip k.castSucc) ∧
      OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, j), .endpoint k.succ.castSucc)
          ((D.1, j), .strip k.succ) ∧
      (C.1 ≠ G → OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, i), .endpoint k.succ.castSucc)
          ((C.1, i), .endpoint k.succ.castSucc)) ∧
      (D.1 ≠ G → OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, j), .endpoint k.succ.castSucc)
          ((D.1, j), .endpoint k.succ.castSucc)) ∧
      (C.1 ≠ G → OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, i), .strip k.castSucc)
          ((C.1, i), .strip k.castSucc)) ∧
      (D.1 ≠ G → OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι)
        (m := cover.tiling.subdivisionCount)
        ((G, j), .strip k.succ)
          ((D.1, j), .strip k.succ)) ∧
      ((euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i) ∩
        (euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j) =
          euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∩
            (smallTile i ∩ smallTile j)) ∧
      (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i)
          lower upper k.castSucc) ∩
        (facePatch ∩ projectionFiberSubdivisionTile
          (euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j)
          lower upper k.succ) =
      facePatch ∩ (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
          ((euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩) ∩
            (smallTile i ∩ smallTile j)) ∧
      (oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((C.1, Sum.inl i), .strip k.castSucc) ∩
       oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((D.1, Sum.inl j), .strip k.succ)) =
      oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((G, Sum.inr (i, j)), .endpoint k.succ.castSucc) ∧
      oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((G, Sum.inr (i, j)), .endpoint k.succ.castSucc) ⊆
       oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((C.1, Sum.inl i), .strip k.castSucc) ∧
      oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((G, Sum.inr (i, j)), .endpoint k.succ.castSucc) ⊆
       oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile)
        lower upper ((D.1, Sum.inl j), .strip k.succ) ∧
      OneBitFanFaceSeamDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, Sum.inr (i, j)), .endpoint k.succ.castSucc)
        ((C.1, Sum.inl i), .strip k.castSucc) ∧
      OneBitFanFaceSeamDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, Sum.inr (i, j)), .endpoint k.succ.castSucc)
        ((D.1, Sum.inl j), .strip k.succ) := by
  obtain ⟨G, hG, hfanMeet, hGC, hGD, _, _⟩ :=
    euclideanHyperplaneArrangementBaseTile_intersection base F hFdual C D
  have hdependency : C.1 ≠ D.1 →
      ProperExposedFaceDependency G C.1 ∨ ProperExposedFaceDependency G D.1 := by
    intro hCD
    by_cases hGC' : G = C.1
    · right
      constructor
      · simpa [hGC'] using hGD
      · intro hGD'
        apply hCD
        apply SetLike.coe_injective
        calc
          (C.1 : Set (EuclideanSpace ℝ (Fin n))) = G := by rw [hGC']
          _ = D.1 := congrArg (fun H : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) =>
            (H : Set (EuclideanSpace ℝ (Fin n)))) hGD'
    · exact Or.inl ⟨hGC, hGC'⟩
  have hbaseMeet :
      (euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i) ∩
          (euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j) =
        euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∩
          (smallTile i ∩ smallTile j) := by
    calc
      (euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i) ∩
          (euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j) =
        (euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
          euclideanHyperplaneArrangementBaseTile base F hFdual D) ∩
          (smallTile i ∩ smallTile j) := by
            ext y
            simp [and_assoc, and_left_comm, and_comm]
      _ = euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∩
          (smallTile i ∩ smallTile j) := by rw [hfanMeet]
  let p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι := (C, i)
  let q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)} × ι := (D, j)
  have hseam := cover.adjacent_base_tiles_share_seam p q
    (fun y hy => horder y (cover.baseTile_subset p hy.1)) k
  have hindex : k.succ.castSucc = k.castSucc.succ := by
    apply Fin.ext
    simp
  refine ⟨G, hG, hdependency, ?_, ?_, ?_, ?_, ?_, ?_, hbaseMeet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OneBitFanFaceDependency.fiberEndpoint C.1 G i k.castSucc
      k.succ.castSucc hGC (Or.inr hindex)
  · exact OneBitFanFaceDependency.fiberEndpoint D.1 G j k.succ
      k.succ.castSucc hGD (Or.inl rfl)
  · intro hCG
    exact OneBitFanFaceDependency.fanFaceEndpoint C.1 G i
      k.succ.castSucc hGC hCG.symm
  · intro hDG
    exact OneBitFanFaceDependency.fanFaceEndpoint D.1 G j
      k.succ.castSucc hGD hDG.symm
  · intro hCG
    exact OneBitFanFaceDependency.fanFace C.1 G i k.castSucc hGC hCG.symm
  · intro hDG
    exact OneBitFanFaceDependency.fanFace D.1 G j k.succ hGD hDG.symm
  · rw [← hbaseMeet]
    exact hseam
  · simpa [oneBitFanFaceTaskPatch, euclideanProperConeBaseTile,
      euclideanProperConeMixedTileBaseTile, euclideanHyperplaneArrangementBaseTile] using (show
        (facePatch ∩ projectionFiberSubdivisionTile
            (euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i)
            lower upper k.castSucc) ∩
          (facePatch ∩ projectionFiberSubdivisionTile
            (euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j)
            lower upper k.succ) =
        facePatch ∩ (fun y : Fin n → ℝ =>
          projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
            ((euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩) ∩
              (smallTile i ∩ smallTile j)) from by
          rw [← hbaseMeet]
          exact hseam)
  · exact fanSmallTilePairEndpointTaskPatch_subset_leftStrip facePatch base smallTile
      lower upper G C.1 i j k.succ.castSucc k.castSucc hGC (Or.inr hindex)
      (fun y hy => horder y (cover.baseTile_subset p hy))
  · exact fanSmallTilePairEndpointTaskPatch_subset_rightStrip facePatch base smallTile
      lower upper G D.1 i j k.succ.castSucc k.succ hGD (Or.inl rfl)
      (fun y hy => horder y (cover.baseTile_subset q hy))
  · exact OneBitFanFaceSeamDependency.productSeamLeft C.1 G i j
      k.castSucc k.succ.castSucc hGC (Or.inr hindex)
  · exact OneBitFanFaceSeamDependency.productSeamRight D.1 G i j
      k.succ k.succ.castSucc hGD (Or.inl rfl)

/-- The projected-fan version of the one-bit cover construction. Start with the fan one dimension
higher, take the finite arrangement refinement of its last-coordinate image family, and use that
refinement to label every compact projected tile by an actual projected coarse cone. This is the
fan-to-blueprint step needed when Craciun's lower-dimensional face subdivision is obtained by
projecting the next-dimensional fan. -/
theorem exists_compactOneBitFiberPatchCover_of_forgetLastFanImage {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (hbaseCompact : IsCompact base)
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)))
    (G : Fan (EuclideanSpace ℝ (Fin (n + 1)))) (hG : IsPolyhedralFan G)
    (hGdual : HasDualFGCells G) :
    ∃ H : Fan (EuclideanSpace ℝ (Fin n)), ∃ hH : IsPolyhedralFan H,
      ∃ hHdual : HasDualFGCells H,
      ∃ href : Refines H (linearImageFamily (forgetLastEuclidean n) G),
      ∃ cover : CompactOneBitFiberPatchCover facePatch base
          (euclideanHyperplaneArrangementBaseTile base H hHdual)
          lower upper epsilon,
        ∀ C, ∃ D ∈ linearImageFamily (forgetLastEuclidean n) G,
          euclideanHyperplaneArrangementBaseTile base H hHdual C ⊆
            (EuclideanSpace.equiv (Fin n) ℝ) '' (D : Set (EuclideanSpace ℝ (Fin n))) ∧
          ∀ k : Fin (cover.tiling.subdivisionCount + 1),
            (facePatch ∩ projectionFiberSubdivisionTile
              (euclideanHyperplaneArrangementBaseTile base H hHdual C)
              lower upper k).Nonempty →
            ∃ x, x ∈ facePatch ∩ projectionFiberSubdivisionTile
                (euclideanHyperplaneArrangementBaseTile base H hHdual C)
                lower upper k ∧
              forgetLastCoordinate n x ∈
                (EuclideanSpace.equiv (Fin n) ℝ) ''
                  (D : Set (EuclideanSpace ℝ (Fin n))) := by
  let image : Fan (EuclideanSpace ℝ (Fin n)) :=
    linearImageFamily (forgetLastEuclidean n) G
  have hImageDual : HasDualFGCells image :=
    linearImageFamily_forgetLast_hasDualFGCells G hGdual
  let H : Fan (EuclideanSpace ℝ (Fin n)) := hyperplaneArrangementFamily
    (fanNormalSet image hImageDual)
  have hH : IsPolyhedralFan H := hyperplaneArrangementFamily_isPolyhedralFan _
  have hHdual : HasDualFGCells H := hyperplaneArrangementFamily_hasDualFGCells _
  have href : Refines H image :=
    hyperplaneArrangementFamily_refines_of_covering_dualFG
      (linearImageFamily_forgetLastEuclidean_covers G hG) hImageDual
  obtain ⟨cover, htiles⟩ := exists_compactOneBitFiberPatchCover_of_euclideanHyperplaneArrangement
    facePatch hfaceCompact base hbaseCompact lower upper epsilon hlower hupper horder hepsilon
    hfaceBand H hH hHdual
  refine ⟨H, hH, hHdual, href, cover, ?_⟩
  intro C
  obtain ⟨D, hD, htile, hincidence⟩ := htiles C
  obtain ⟨K, hK, hDK⟩ := href D hD
  refine ⟨K, hK, ?_, ?_⟩
  · intro x hx
    rcases htile hx with ⟨y, hy, rfl⟩
    exact ⟨y, hDK hy, rfl⟩
  · intro k hne
    obtain ⟨x, hx, hy⟩ := hincidence k hne
    exact ⟨x, hx, by
      rcases hy with ⟨y, hyD, hxy⟩
      exact ⟨y, hDK hyD, hxy⟩⟩

/-- The arrangement from finite dual normals refines the family of one-coordinate projections of a
complete polyhedral fan. The image family need not satisfy the fan intersection axioms itself. -/
theorem hyperplaneArrangementFamily_refines_forgetLastImage {n : ℕ}
    (G : Fan (EuclideanSpace ℝ (Fin (n + 1)))) (hG : IsPolyhedralFan G)
    (hGdual : HasDualFGCells G) :
    Refines
      (hyperplaneArrangementFamily
        (fanNormalSet (linearImageFamily (forgetLastEuclidean n) G)
          (linearImageFamily_forgetLast_hasDualFGCells G hGdual)))
      (linearImageFamily (forgetLastEuclidean n) G) :=
  hyperplaneArrangementFamily_refines_of_covering_dualFG
    (linearImageFamily_forgetLastEuclidean_covers G hG)
    (linearImageFamily_forgetLast_hasDualFGCells G hGdual)

/-- Any surjective projection with fibers along one supplied kernel vector admits a complete
polyhedral fan refinement of its closed-cone image family. -/
theorem exists_polyhedral_fan_refinement_of_oneDimensional_projection
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E]
    [CompleteSpace F] [DecidableEq E] [DecidableEq F]
    (G : Fan E) (hG : IsPolyhedralFan G) (hGdual : HasDualFGCells G)
    (f : E →L[ℝ] F) (g : F →L[ℝ] E) (v : E)
    (hfg : ∀ y, f (g y) = y) (hv0 : f v = 0)
    (hdecomp : ∀ x, ∃ t : ℝ, x = g (f x) + t • v) :
    ∃ H : Fan F, IsPolyhedralFan H ∧ HasDualFGCells H ∧
      Refines H (linearImageFamily f G) := by
  have hf : Function.Surjective f := fun y => ⟨g y, hfg y⟩
  have hImageCover := linearImageFamily_covers_of_surjective hG f hf
  have hImageDual := linearImageFamily_hasDualFGCells_of_oneDimensionalFibers
    f g v hfg hv0 hdecomp G hGdual
  refine ⟨hyperplaneArrangementFamily (fanNormalSet (linearImageFamily f G) hImageDual),
    hyperplaneArrangementFamily_isPolyhedralFan _,
    hyperplaneArrangementFamily_hasDualFGCells _, ?_⟩
  exact hyperplaneArrangementFamily_refines_of_covering_dualFG hImageCover hImageDual

/-- A one-coordinate projected image family admits a complete polyhedral fan refinement whose
cells have finite dual representations. This supplies fan data for the projection step without
asserting that the raw image family is itself face-to-face. -/
theorem exists_polyhedral_fan_refinement_forgetLastImage {n : ℕ}
    (G : Fan (EuclideanSpace ℝ (Fin (n + 1)))) (hG : IsPolyhedralFan G)
    (hGdual : HasDualFGCells G) :
    ∃ H : Fan (EuclideanSpace ℝ (Fin n)), IsPolyhedralFan H ∧ HasDualFGCells H ∧
      Refines H (linearImageFamily (forgetLastEuclidean n) G) := by
  refine ⟨hyperplaneArrangementFamily
    (fanNormalSet (linearImageFamily (forgetLastEuclidean n) G)
      (linearImageFamily_forgetLast_hasDualFGCells G hGdual)), ?_, ?_, ?_⟩
  · exact hyperplaneArrangementFamily_isPolyhedralFan _
  · exact hyperplaneArrangementFamily_hasDualFGCells _
  · exact hyperplaneArrangementFamily_refines_forgetLastImage G hG hGdual


open scoped Pointwise in
/-- Negating a cone preserves dual finite generation: negate the finite set of half-space normals. -/
theorem negatedProperCone_hasDualFG [CompleteSpace E] (C : ProperCone ℝ E)
    (hC : (C : PointedCone ℝ E).DualFG (innerₗ E)) :
    (CRNT.negatedProperCone C : PointedCone ℝ E).DualFG (innerₗ E) := by
  classical
  obtain ⟨s, hs⟩ := hC
  refine ⟨s.image (fun v : E => -v), ?_⟩
  have himage : (s.image (fun v : E => -v) : Set E) = -(s : Set E) := by
    ext x
    simp
  rw [himage, PointedCone.dual_neg, hs]
  apply PointedCone.ext
  intro x
  simp [CRNT.negatedProperCone]

/-- Negating every cell of a fan preserves dual finite generation cellwise. -/
theorem negatedFan_hasDualFGCells [CompleteSpace E] (F : Fan E)
    (hF : HasDualFGCells F) : HasDualFGCells (CRNT.negatedFan F) := by
  classical
  intro C hC
  rw [CRNT.negatedFan, Finset.mem_image] at hC
  rcases hC with ⟨D, hD, rfl⟩
  exact negatedProperCone_hasDualFG D (hF D hD)

/-- Dual-finitely-generated cells provide the decomposition used for exposed-face closure. -/
theorem intersectionFamily_dualDecomposition [CompleteSpace E] {F G : Fan E}
    (hF : HasDualFGCells F) (hG : HasDualFGCells G) :
    HasIntersectionDualDecomposition F G := by
  intro C hC D hD a ha
  exact coneDual_intersection_decomp_of_dualFG (hF C hC) (hG D hD) ha

/-- The pairwise-intersection family is a polyhedral fan when both input fans have
dual-finitely-generated cells. -/
theorem intersectionFamily_isPolyhedralFan_of_dualFG [CompleteSpace E] {F G : Fan E}
    (hF : IsPolyhedralFan F) (hG : IsPolyhedralFan G)
    (hFdual : HasDualFGCells F) (hGdual : HasDualFGCells G) :
    IsPolyhedralFan (intersectionFamily F G) :=
  intersectionFamily_isPolyhedralFan hF hG (intersectionFamily_dualDecomposition hFdual hGdual)

/-- Pairwise intersections preserve dual finite generation of fan cells. This lets an iterated
common refinement keep the finite-inequality representation needed for the next exposed-face step. -/
theorem intersectionFamily_hasDualFGCells [CompleteSpace E] {F G : Fan E}
    (hFdual : HasDualFGCells F) (hGdual : HasDualFGCells G) :
    HasDualFGCells (intersectionFamily F G) := by
  classical
  intro K hK
  rcases Finset.mem_image.mp hK with ⟨⟨C, D⟩, hpair, rfl⟩
  rcases Finset.mem_product.mp hpair with ⟨hC, hD⟩
  exact PointedCone.DualFG.inf (hFdual C hC) (hGdual D hD)

/-- Iteratively intersect a finite list of fans with a starting fan. -/
noncomputable def iteratedIntersectionFamily [CompleteSpace E] (F : Fan E) : List (Fan E) → Fan E
  | [] => F
  | G :: rest => iteratedIntersectionFamily (intersectionFamily F G) rest

theorem refines_refl [CompleteSpace E] (F : Fan E) : Refines F F := by
  intro C hC
  exact ⟨C, hC, Set.Subset.rfl⟩

/-- Refinement is transitive: a cell contained in a fine cell is contained in its coarse cell. -/
theorem refines_trans [CompleteSpace E] {F G H : Fan E}
    (hFG : Refines F G) (hGH : Refines G H) : Refines F H := by
  intro C hC
  obtain ⟨D, hD, hsub₁⟩ := hFG C hC
  obtain ⟨K, hK, hsub₂⟩ := hGH D hD
  exact ⟨K, hK, hsub₁.trans hsub₂⟩

/-- The iterated intersection family refines its starting fan. -/
theorem iteratedIntersectionFamily_refines_base [CompleteSpace E]
    (F : Fan E) (Gs : List (Fan E)) :
    Refines (iteratedIntersectionFamily F Gs) F := by
  induction Gs generalizing F with
  | nil => exact refines_refl F
  | cons G Gs ih =>
      exact refines_trans (ih (intersectionFamily F G)) intersectionFamily_refines_left

/-- Every fan added to an iterated intersection family is also refined by the result. -/
theorem iteratedIntersectionFamily_refines_member [CompleteSpace E]
    (F : Fan E) (Gs : List (Fan E)) {G : Fan E} (hG : G ∈ Gs) :
    Refines (iteratedIntersectionFamily F Gs) G := by
  induction Gs generalizing F with
  | nil => simp at hG
  | cons H Gs ih =>
      rcases List.mem_cons.mp hG with hEq | hTail
      · subst G
        exact refines_trans
          (iteratedIntersectionFamily_refines_base (intersectionFamily F H) Gs)
          intersectionFamily_refines_right
      · exact ih (intersectionFamily F H) hTail

/-- If every input fan is a polyhedral fan with dual-finitely-generated cells, iterated pairwise
intersections form a polyhedral common refinement and retain dual finite generation cellwise. -/
theorem iteratedIntersectionFamily_isPolyhedralFan [CompleteSpace E]
    (F : Fan E) (Gs : List (Fan E))
    (hF : IsPolyhedralFan F) (hFdual : HasDualFGCells F)
    (hG : ∀ G ∈ Gs, IsPolyhedralFan G)
    (hGdual : ∀ G ∈ Gs, HasDualFGCells G) :
    IsPolyhedralFan (iteratedIntersectionFamily F Gs) ∧
      HasDualFGCells (iteratedIntersectionFamily F Gs) := by
  have hAux : ∀ (xs : List (Fan E)) (F : Fan E),
      IsPolyhedralFan F → HasDualFGCells F →
      (∀ G ∈ xs, IsPolyhedralFan G) → (∀ G ∈ xs, HasDualFGCells G) →
      IsPolyhedralFan (iteratedIntersectionFamily F xs) ∧
        HasDualFGCells (iteratedIntersectionFamily F xs) := by
    intro xs
    induction xs with
    | nil =>
        intro F hF hFdual _ _
        exact ⟨hF, hFdual⟩
    | cons G Gs ih =>
        intro F hF hFdual hGs hGsdual
        have hHead : IsPolyhedralFan (intersectionFamily F G) :=
          intersectionFamily_isPolyhedralFan_of_dualFG hF (hGs G (by simp)) hFdual
            (hGsdual G (by simp))
        have hHeadDual : HasDualFGCells (intersectionFamily F G) :=
          intersectionFamily_hasDualFGCells hFdual (hGsdual G (by simp))
        exact ih (intersectionFamily F G) hHead hHeadDual
          (fun H hH => hGs H (by simp [hH]))
          (fun H hH => hGsdual H (by simp [hH]))
  exact hAux Gs F hF hFdual hG hGdual

/-- **Admissibility transfers from fine to coarse.** If a finer cell `C'` is contained in a coarse
cell `C` and the normal `n` attracts toward `C'` (`n ∈ C'`), then `n` attracts toward `C`: the
attracting-direction condition is monotone under cell containment. This is why a surface faithful for
the refined fan is faithful for the coarse fan — its normals, admissible for the finer cells, are
admissible for the containing coarse cells. -/
theorem attractsToward_coarse_of_fine {n : E} {C C' : ProperCone ℝ E}
    (hsub : (C' : Set E) ⊆ (C : Set E)) (h : AttractsToward n C') : AttractsToward n C :=
  hsub h

/-- **The coarse field is inward for a fine-admissible normal.** If `n ∈ C'` with the finer cell
`C'` contained in the coarse cell `C`, then the coarse cell's toric-field polar `coneDual C` lies in
the region-side half-plane `{y | 0 ≤ ⟪n, y⟫_ℝ}`. The fine-fan surface's normal makes the coarse toric
field point into the region — the support side of faithfulness transferred from fine to coarse. -/
theorem coneDual_coarse_subset_halfPlane_of_fine_mem [CompleteSpace E] {n : E} {C C' : ProperCone ℝ E}
    (hsub : (C' : Set E) ⊆ (C : Set E)) (h : n ∈ (C' : Set E)) :
    (coneDual (C : Set E) : Set E) ⊆ {y : E | 0 ≤ ⟪n, y⟫_ℝ} :=
  coneDual_subset_dualHalfPlane_of_mem (hsub h)

/-- Craciun v3, §8: if a patch's full local ball stays inside a coarse fan cell and its normal
belongs to a refining cell contained there, the coarse toric differential inclusion points into
the normal's half-space. This composes the local field-to-polar bound with the refinement label. -/
theorem toricField_subset_halfPlane_of_refinement_cell [CompleteSpace E]
    {F : Fan E} (hFfaces : HasExposedCommonFaces F)
    {D C' : ProperCone ℝ E} (hD : D ∈ F)
    (hsub : (C' : Set E) ⊆ (D : Set E)) {n : E} (hn : n ∈ (C' : Set E))
    {x : E} {δ : ℝ}
    (hball : Metric.ball x δ ⊆ interior (D : Set E)) :
    (toricField F δ x : Set E) ⊆ {y | 0 ≤ ⟪n, y⟫_ℝ} := by
  exact (toricField_subset_coneDual_of_ball_inside_cell hFfaces hD hball).trans
    (coneDual_coarse_subset_halfPlane_of_fine_mem hsub hn)

/-- A compact refined patch contained in the interior of one coarse chamber has a single positive
radius on which the coarse toric field points into the half-space of every normal selected from
its refining cell. The uniform radius is the compact wall margin used in the piecewise construction. -/
theorem compact_patch_toricField_subset_halfPlane [CompleteSpace E]
    {F : Fan E} (hFfaces : HasExposedCommonFaces F)
    {D C' : ProperCone ℝ E} (hD : D ∈ F)
    (hsub : (C' : Set E) ⊆ (D : Set E)) {n : E} (hn : n ∈ (C' : Set E))
    {K : Set E} (hK : IsCompact K) (hKinterior : K ⊆ interior (D : Set E)) :
    ∃ δ > 0, ∀ x ∈ K,
      (toricField F δ x : Set E) ⊆ {y | 0 ≤ ⟪n, y⟫_ℝ} := by
  obtain ⟨δ, hδ, hball⟩ :=
    IsCompact.exists_pos_uniform_ball_subset hK isOpen_interior hKinterior
  exact ⟨δ, hδ, fun x hx =>
    toricField_subset_halfPlane_of_refinement_cell hFfaces hD hsub hn (hball x hx)⟩

/-- The general local inward-pointing bridge instantiated with the explicit arrangement fan from
Craciun v3, §8. The arrangement's exposed-common-face data is constructed above from its sign cells. -/
theorem hyperplaneArrangement_toricField_subset_halfPlane [CompleteSpace E] [DecidableEq E]
    (T : Finset E) {D : ProperCone ℝ E}
    (hD : D ∈ hyperplaneArrangementFamily T) {n : E} (hn : n ∈ (D : Set E))
    {x : E} {δ : ℝ}
    (hball : Metric.ball x δ ⊆ interior (D : Set E)) :
    (toricField (hyperplaneArrangementFamily T) δ x : Set E) ⊆
      {y | 0 ≤ ⟪n, y⟫_ℝ} := by
  exact toricField_subset_halfPlane_of_refinement_cell
    (hyperplaneArrangementFamily_hasExposedCommonFaces T) hD Set.Subset.rfl hn hball

/-- **Admissibility for a refinement cell gives a coarse cell.** Packaged over `Refines`: if `n`
attracts toward a cell `C'` of the refinement `F'`, then `n` attracts toward some cell `C` of the
coarse fan `F`. The faithful-transfer at the fan level. -/
theorem exists_coarse_cell_of_refines [CompleteSpace E] {F' F : Fan E} (href : Refines F' F)
    {C' : ProperCone ℝ E} (hC' : C' ∈ F') {n : E} (h : AttractsToward n C') :
    ∃ C ∈ F, AttractsToward n C := by
  obtain ⟨C, hCF, hsub⟩ := href C' hC'
  exact ⟨C, hCF, attractsToward_coarse_of_fine hsub h⟩

/-- **Conditional normal feasibility.** Given an explicitly indexed family of fewer than
`finrank ℝ E` attracting-direction constraints for a patch, a nonzero surface normal orthogonal to
all of them exists. The general-dimensional construction must still prove that its local patches
have such a constraint family. -/
theorem exists_patch_normal_of_card_lt_finrank [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E)
    (hcard : Fintype.card ι < Module.finrank ℝ E) :
    ∃ n : E, n ≠ 0 ∧ ∀ i, ⟪v i, n⟫_ℝ = 0 :=
  exists_orthogonal_normal_of_card_lt_finrank v hcard

/-- Compatibility name for `exists_patch_normal_of_card_lt_finrank`. The cardinality bound is
an explicit hypothesis; constructing a refinement with that bound is a separate obligation. -/
@[deprecated exists_patch_normal_of_card_lt_finrank (since := "2026-11-03")]
alias refined_patch_normal_exists := exists_patch_normal_of_card_lt_finrank

/-- Craciun v3, §7.4.3 and §8 Step 1: the bounded normalized projective source is cut by the
lower-dimensional central-arrangement cells. The last coordinate is the fiber coordinate; the
arrangement label is pulled back from the projected base. -/
noncomputable def craciunProjectiveArrangementTile {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ craciunProjectiveDomain ∧ x 0 = 1 ∧ (∀ i, x i ≤ upper i) ∧
    (EuclideanSpace.equiv (Fin n) ℝ).symm (forgetLastCoordinate n x) ∈ C.1}

theorem craciunProjectiveArrangementTile_nonnegative {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ craciunProjectiveArrangementTile upper T C) : ∀ i, 0 ≤ x i := by
  intro i
  exact le_trans (by norm_num) (hx.1.1 i)

theorem craciunProjectiveArrangementTile_anchor {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ craciunProjectiveArrangementTile upper T C) : x 0 = 1 := hx.2.1

theorem craciunProjectiveArrangementTile_nonzero {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ craciunProjectiveArrangementTile upper T C) : x ≠ 0 := by
  intro hzero
  have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
  rw [craciunProjectiveArrangementTile_anchor upper T C hx] at hcoord
  norm_num at hcoord

/-- The normalized projective slice inside a finite blue box is compact. Its inequalities are
closed, while the coordinate box supplies the finite upper bound absent from `D^P_n` itself. -/
theorem isCompact_craciunProjectiveNormalizedBox {n : ℕ} [NeZero n]
    (upper : Fin n → ℝ) :
    IsCompact {x : Fin n → ℝ | x ∈ craciunProjectiveDomain ∧ x 0 = 1 ∧
      ∀ i, x i ≤ upper i} := by
  let coordBox : Set (Fin n → ℝ) := Set.univ.pi (fun i => Set.Icc (1 : ℝ) (upper i))
  have hbox : IsCompact coordBox := isCompact_univ_pi fun i => isCompact_Icc
  have hclosed : IsClosed {x : Fin n → ℝ | x ∈ craciunProjectiveDomain ∧ x 0 = 1 ∧
      ∀ i, x i ≤ upper i} := by
    have heq : IsClosed {x : Fin n → ℝ | x 0 = 1} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hup : IsClosed {x : Fin n → ℝ | ∀ i, x i ≤ upper i} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
    exact isClosed_craciunProjectiveDomain.inter (heq.inter hup)
  apply IsCompact.of_isClosed_subset hbox hclosed
  intro x hx
  change x ∈ Set.univ.pi (fun i => Set.Icc (1 : ℝ) (upper i))
  rw [Set.mem_univ_pi]
  intro i
  rw [Set.mem_Icc]
  exact ⟨hx.1.1 i, hx.2.2 i⟩

/-- Every arrangement-labeled projective tile is compact, since a `ProperCone` is closed and the
normalized blue-box slice is compact. -/
theorem isCompact_craciunProjectiveArrangementTile {n : ℕ}
    (upper : Fin (n + 1) → ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) :
    IsCompact (craciunProjectiveArrangementTile upper T C) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let base : Set (Fin (n + 1) → ℝ) := {x | x ∈ craciunProjectiveDomain ∧ x 0 = 1 ∧
    ∀ i, x i ≤ upper i}
  have hbase : IsCompact base := isCompact_craciunProjectiveNormalizedBox upper
  have hpre : IsClosed {x : Fin (n + 1) → ℝ | e.symm (forgetLastCoordinate n x) ∈ C.1} :=
    C.1.isClosed.preimage
      (e.symm.continuous.comp (forgetLastCoordinate n).continuous_of_finiteDimensional)
  have htile : craciunProjectiveArrangementTile upper T C =
      base ∩ {x | e.symm (forgetLastCoordinate n x) ∈ C.1} := by
    ext x
    simp [craciunProjectiveArrangementTile, base, e, and_assoc, and_left_comm, and_comm]
  rw [htile]
  exact hbase.inter_right hpre

/-- The arrangement tiles cover the bounded normalized projective slice. This instantiates the
projective-diagram input used by the radial blue-box construction from §8 Step 1. -/
theorem craciunProjectiveArrangementTiles_cover {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (x : Fin (n + 1) → ℝ) (hx : x ∈ craciunProjectiveDomain) (hanchor : x 0 = 1)
    (hupper : ∀ i, x i ≤ upper i) :
    x ∈ ⋃ C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}, craciunProjectiveArrangementTile upper T C := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcover := hyperplaneArrangementFamily_covers T
  have hz : e.symm (forgetLastCoordinate n x) ∈
      ⋃ C ∈ hyperplaneArrangementFamily T, (C : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hcover]
    simp
  rcases Set.mem_iUnion.mp hz with ⟨C, hC⟩
  rcases Set.mem_iUnion.mp hC with ⟨hCF, hxC⟩
  exact Set.mem_iUnion.mpr ⟨⟨C, hCF⟩, hx, hanchor, hupper, hxC⟩

/-- Intersecting two projective tiles gives precisely the tile over their common arrangement face.
The exposed-face and rank-drop witnesses are retained for the lexicographic recursive fill order
in Craciun v3, §7.4.3. -/
theorem craciunProjectiveArrangementTile_intersection {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily T),
      craciunProjectiveArrangementTile upper T C ∩
        craciunProjectiveArrangementTile upper T D =
          craciunProjectiveArrangementTile upper T ⟨G, hG⟩ ∧
      IsExposedFaceOf G C.1 ∧ IsExposedFaceOf G D.1 ∧
      (G ≠ C.1 → coneSpanRank G < coneSpanRank C.1) ∧
      (G ≠ D.1 → coneSpanRank G < coneSpanRank D.1) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨G, hG, hcommon, hGC, hGD, hrankC, hrankD⟩ :=
    hyperplaneArrangement_commonFace_rank_decrease C.2 D.2
  have hcone (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ G ↔ x ∈ C.1 ∧ x ∈ D.1 := by
    change x ∈ (G : Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [hcommon]
    simp
  refine ⟨G, hG, ?_, hGC, hGD, hrankC, hrankD⟩
  ext x
  constructor
  · rintro ⟨⟨hdomain, hanchor, hbound, hC⟩, ⟨_, _, _, hD⟩⟩
    exact ⟨hdomain, hanchor, hbound, (hcone (e.symm (forgetLastCoordinate n x))).mpr ⟨hC, hD⟩⟩
  · rintro ⟨hdomain, hanchor, hbound, hG⟩
    have hCD := (hcone (e.symm (forgetLastCoordinate n x))).mp hG
    exact ⟨⟨hdomain, hanchor, hbound, hCD.1⟩, ⟨hdomain, hanchor, hbound, hCD.2⟩⟩

/-- Craciun's finite arrangement diagram supplies the compact radial cover required at the next
projective induction stage. This removes the previously abstract diagram-cover input for a bounded
normalized slice; the coordinate upper bounds are precisely the blue-box restriction. -/
theorem craciunProjectiveArrangement_radialCover {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (hupperPositive : ∀ i, 0 < upper i) :
    IsCompact (⋃ C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T},
      radialBoxDiagramTile (craciunProjectiveArrangementTile upper T C) upper
        (fun x hx => craciunProjectiveArrangementTile_nonnegative upper T C hx)
        (fun x hx => craciunProjectiveArrangementTile_nonzero upper T C hx) hupperPositive ∩
        craciunProjectiveDomain) ∧
    (∀ p, p ∈ craciunProjectiveDomain → (∀ i, p i ≤ upper i) →
      p ∈ ⋃ C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ hyperplaneArrangementFamily T},
        radialBoxDiagramTile (craciunProjectiveArrangementTile upper T C) upper
          (fun x hx => craciunProjectiveArrangementTile_nonnegative upper T C hx)
          (fun x hx => craciunProjectiveArrangementTile_nonzero upper T C hx) hupperPositive ∩
          craciunProjectiveDomain) := by
  classical
  let I := {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
    C ∈ hyperplaneArrangementFamily T}
  letI : Fintype I := Finset.fintypeCoeSort (hyperplaneArrangementFamily T)
  exact isCompact_and_covers_projectiveRadialTiles
    (fun C : I => craciunProjectiveArrangementTile upper T C) upper
    (fun C x hx => craciunProjectiveArrangementTile_nonnegative upper T C hx)
    (fun C x hx => craciunProjectiveArrangementTile_anchor upper T C hx)
    (fun C => isCompact_craciunProjectiveArrangementTile upper T C)
    hupperPositive
    (fun x hx hanchor hbound => craciunProjectiveArrangementTiles_cover upper T x hx hanchor hbound)

/-- Ray lifting preserves the lower-dimensional arrangement label after projection. This is the
projected-basepoint invariant needed to pass an upper tile back to its lower-dimensional face. -/
theorem craciunProjectiveArrangementTile_radialProjection_subset {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (hupper : ∀ i, 0 < upper i)
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) :
    forgetLastCoordinate n ''
      (radialBoxDiagramTile (craciunProjectiveArrangementTile upper T C) upper
        (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
        (fun x hx hzero => by
          have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
          rw [hx.2.1] at hcoord
          norm_num at hcoord)
        hupper ∩ craciunProjectiveDomain) ⊆
      (EuclideanSpace.equiv (Fin n) ℝ) '' (C.1 : Set (EuclideanSpace ℝ (Fin n))) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  rintro y ⟨p, ⟨hpTile, _⟩, rfl⟩
  rcases (mem_radialBoxDiagramTile_iff_exists_source_ray
      (craciunProjectiveArrangementTile upper T C) upper
      (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
      (fun x hx hzero => by
        have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
        rw [hx.2.1] at hcoord
        norm_num at hcoord) hupper).1 hpTile with
    ⟨x, hx, s, hs, hpx, _⟩
  have hproject : e.symm (forgetLastCoordinate n p) =
      s • e.symm (forgetLastCoordinate n x) := by
    rw [hpx, (forgetLastCoordinate n).map_smul, map_smul]
  have hsC : s • e.symm (forgetLastCoordinate n x) ∈ C.1 :=
    C.1.smul_mem hx.2.2.2 hs
  refine ⟨e.symm (forgetLastCoordinate n p), ?_, ?_⟩
  · rw [hproject]
    exact hsC
  exact e.apply_symm_apply _

/-- Transfer a projective arrangement tile's radial points to a containing cell of the original
fan. If the tile's chamber contains a candidate surface normal, the containing fan cell's toric
polar field points into that normal's half-space. This is the inwardness interface needed after
the combinatorial projective subdivision (Craciun v3, §8 Steps 1–2). -/
theorem craciunProjectiveArrangementTile_fanInwardLabel {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hF : IsPolyhedralFan F) (hFdual : HasDualFGCells F)
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ C.1) :
    ∃ D ∈ F,
      forgetLastCoordinate n ''
        (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
          (fanNormalSet F hFdual) C) upper
          (fun x hx i => craciunProjectiveArrangementTile_nonnegative
            upper (fanNormalSet F hFdual) C hx i)
          (fun x hx => craciunProjectiveArrangementTile_nonzero
            upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) ⊆
        (EuclideanSpace.equiv (Fin n) ℝ) '' (D : Set (EuclideanSpace ℝ (Fin n))) ∧
      (coneDual (D : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) ⊆ {w | 0 ≤ ⟪v, w⟫_ℝ} := by
  obtain ⟨D, hD, hCD⟩ :=
    hyperplaneArrangementFamily_refines_of_dualFG hF hFdual C.1 C.2
  refine ⟨D, hD, ?_, coneDual_subset_dualHalfPlane_of_mem (hCD hv)⟩
  intro y hy
  have hCtile := craciunProjectiveArrangementTile_radialProjection_subset
    upper (fanNormalSet F hFdual) hupper C hy
  rcases hCtile with ⟨x, hx, rfl⟩
  exact ⟨x, hCD hx, rfl⟩

/-- Every clipped radial point carries a concrete fan inwardness certificate. Its projected
coordinate itself is the candidate normal: the projective tile places that point in an arrangement
chamber, and finite-dual refinement supplies an original fan cell whose polar points into it. -/
theorem craciunProjectiveArrangementRadialPoint_fanInwardLabel {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hF : IsPolyhedralFan F)
    (hFdual : HasDualFGCells F)
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)})
    {p : Fin (n + 1) → ℝ}
    (hp : p ∈ radialBoxDiagramTile
      (craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) C) upper
        (fun x hx i => craciunProjectiveArrangementTile_nonnegative
          upper (fanNormalSet F hFdual) C hx i)
        (fun x hx => craciunProjectiveArrangementTile_nonzero
          upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) :
    ∃ v : EuclideanSpace ℝ (Fin n), ∃ D ∈ F,
      (EuclideanSpace.equiv (Fin n) ℝ).symm (forgetLastCoordinate n p) = v ∧
      v ∈ C.1 ∧
      (coneDual (D : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) ⊆ {w | 0 ≤ ⟪v, w⟫_ℝ} := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hprojectionSubset := craciunProjectiveArrangementTile_radialProjection_subset
    upper (fanNormalSet F hFdual) hupper C
  have hprojection := hprojectionSubset ⟨p, hp, rfl⟩
  rcases hprojection with ⟨v, hv, hpv⟩
  obtain ⟨D, hD, _, hpolar⟩ :=
    craciunProjectiveArrangementTile_fanInwardLabel upper hupper F hF hFdual C hv
  have hnormal : e.symm (forgetLastCoordinate n p) = v := by
    calc
      e.symm (forgetLastCoordinate n p) = e.symm (e v) := congrArg e.symm hpv.symm
      _ = v := e.symm_apply_apply v
  exact ⟨v, D, hD, hnormal, hv, hpolar⟩

/-- A radial overlap between two distinct projective arrangement tiles has its ray source in the
exact common arrangement face and therefore projects into that face. The face label, both exposed-
face certificates, and both strict rank drops are retained so the lower-dimensional overlap is a
proper recursive task. -/
theorem craciunProjectiveArrangementRadialOverlap_commonFace {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) (hne : C ≠ D) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)),
      IsExposedFaceOf G C.1 ∧ IsExposedFaceOf G D.1 ∧
      (G ≠ C.1 → coneSpanRank G < coneSpanRank C.1) ∧
      (G ≠ D.1 → coneSpanRank G < coneSpanRank D.1) ∧
      (G ≠ C.1 ∨ G ≠ D.1) ∧
      (∀ p, p ∈
        (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) C) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) C hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) ∩
          (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) D) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) D hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) D hx) hupper ∩ craciunProjectiveDomain) →
        ∃ x, x ∈ craciunProjectiveArrangementTile upper
        (fanNormalSet F hFdual) ⟨G, hG⟩ ∧ ∃ s : ℝ, 0 ≤ s ∧ p = s • x) ∧
      IsCompact
        ((radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) C) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) C hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) ∩
          (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) D) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) D hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) D hx) hupper ∩ craciunProjectiveDomain)) ∧
      IsCompact (forgetLastCoordinate n ''
        ((radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) C) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) C hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) ∩
          (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) D) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) D hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) D hx) hupper ∩ craciunProjectiveDomain))) ∧
      forgetLastCoordinate n ''
        ((radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) C) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) C hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain) ∩
          (radialBoxDiagramTile (craciunProjectiveArrangementTile upper
            (fanNormalSet F hFdual) D) upper
            (fun x hx i => craciunProjectiveArrangementTile_nonnegative
              upper (fanNormalSet F hFdual) D hx i)
            (fun x hx => craciunProjectiveArrangementTile_nonzero
              upper (fanNormalSet F hFdual) D hx) hupper ∩ craciunProjectiveDomain)) ⊆
        (EuclideanSpace.equiv (Fin n) ℝ) '' (G : Set (EuclideanSpace ℝ (Fin n))) := by
  let tileC := craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) C
  let tileD := craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) D
  obtain ⟨G, hG, htileFace, hGC, hGD, hrankC, hrankD⟩ :=
    craciunProjectiveArrangementTile_intersection upper (fanNormalSet F hFdual) C D
  let tileG := craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) ⟨G, hG⟩
  let nonnegC : ∀ x, x ∈ tileC → ∀ i, 0 ≤ x i := by
    intro x hx i
    exact craciunProjectiveArrangementTile_nonnegative upper (fanNormalSet F hFdual) C hx i
  let nonzeroC : ∀ x, x ∈ tileC → x ≠ 0 := by
    intro x hx
    exact craciunProjectiveArrangementTile_nonzero upper (fanNormalSet F hFdual) C hx
  let anchorC : ∀ x, x ∈ tileC → x 0 = 1 := by
    intro x hx
    exact craciunProjectiveArrangementTile_anchor upper (fanNormalSet F hFdual) C hx
  let nonnegD : ∀ x, x ∈ tileD → ∀ i, 0 ≤ x i := by
    intro x hx i
    exact craciunProjectiveArrangementTile_nonnegative upper (fanNormalSet F hFdual) D hx i
  let nonzeroD : ∀ x, x ∈ tileD → x ≠ 0 := by
    intro x hx
    exact craciunProjectiveArrangementTile_nonzero upper (fanNormalSet F hFdual) D hx
  let anchorD : ∀ x, x ∈ tileD → x 0 = 1 := by
    intro x hx
    exact craciunProjectiveArrangementTile_anchor upper (fanNormalSet F hFdual) D hx
  let nonnegG : ∀ x, x ∈ tileG → ∀ i, 0 ≤ x i := by
    intro x hx i
    exact craciunProjectiveArrangementTile_nonnegative upper (fanNormalSet F hFdual) ⟨G, hG⟩ hx i
  let nonzeroG : ∀ x, x ∈ tileG → x ≠ 0 := by
    intro x hx
    exact craciunProjectiveArrangementTile_nonzero upper (fanNormalSet F hFdual) ⟨G, hG⟩ hx
  have hclip := radialBoxDiagramTile_intersection_clip_eq tileC tileD upper 0
    craciunProjectiveDomain nonnegC nonzeroC anchorC nonnegD nonzeroD anchorD hupper
    craciunProjectiveDomain_origin_not_mem
  have hproper : G ≠ C.1 ∨ G ≠ D.1 := by
    by_cases hGCeq : G = C.1
    · right
      intro hGDeq
      exact hne (Subtype.ext (hGCeq.symm.trans hGDeq))
    · exact Or.inl hGCeq
  have hsource : ∀ p, p ∈
      (radialBoxDiagramTile tileC upper nonnegC nonzeroC hupper ∩ craciunProjectiveDomain) ∩
        (radialBoxDiagramTile tileD upper nonnegD nonzeroD hupper ∩ craciunProjectiveDomain) →
      ∃ x, x ∈ tileG ∧ ∃ s : ℝ, 0 ≤ s ∧ p = s • x := by
    intro p hp
    have hpBoth : p ∈
        (radialBoxDiagramTile tileC upper nonnegC nonzeroC hupper ∩ craciunProjectiveDomain) ∩
          (radialBoxDiagramTile tileD upper nonnegD nonzeroD hupper ∩ craciunProjectiveDomain) := hp
    have hpCommon := (congrArg (fun s => p ∈ s) hclip).mp hpBoth
    rcases (mem_radialBoxDiagramTile_iff_exists_source_ray (tileC ∩ tileD) upper
        (fun x hx i => nonnegC x hx.1 i) (fun x hx => nonzeroC x hx.1) hupper).1
        hpCommon.1 with ⟨x, hx, s, hs, hpx, _⟩
    have hxG : x ∈ tileG := by
      have hfaceAt := congrArg (fun S => x ∈ S) htileFace
      exact hfaceAt.mp hx
    exact ⟨x, hxG, s, hs, hpx⟩
  have hcompactC := isCompact_radialBoxDiagramTile_projectiveDomain tileC upper 0
    nonnegC nonzeroC anchorC hupper
      (isCompact_craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) C)
  have hcompactD := isCompact_radialBoxDiagramTile_projectiveDomain tileD upper 0
    nonnegD nonzeroD anchorD hupper
      (isCompact_craciunProjectiveArrangementTile upper (fanNormalSet F hFdual) D)
  have hcompactOverlap : IsCompact
      ((radialBoxDiagramTile tileC upper nonnegC nonzeroC hupper ∩ craciunProjectiveDomain) ∩
        (radialBoxDiagramTile tileD upper nonnegD nonzeroD hupper ∩ craciunProjectiveDomain)) :=
    hcompactC.inter hcompactD
  refine ⟨G, hG, hGC, hGD, hrankC, hrankD, hproper, hsource, hcompactOverlap, ?_, ?_⟩
  · exact hcompactOverlap.image
      (forgetLastCoordinate n).continuous_of_finiteDimensional
  · intro y hy
    rcases hy with ⟨p, ⟨⟨hpC, hdomain⟩, ⟨hpD, _⟩⟩, rfl⟩
    obtain ⟨x, hxG, s, hs, hpx⟩ := hsource p ⟨⟨hpC, hdomain⟩, ⟨hpD, hdomain⟩⟩
    have hpBox := radialBoxDiagramTile_subset_box tileC upper nonnegC nonzeroC hupper hpC
    have hpG := radialBoxDiagramTile_contains_of_ray_in_box tileG upper nonnegG nonzeroG hupper
      hxG hs hpx (fun i => (hpBox i).2)
    have hsubsetG := craciunProjectiveArrangementTile_radialProjection_subset
      upper (fanNormalSet F hFdual) hupper ⟨G, hG⟩
    exact hsubsetG ⟨p, ⟨hpG, hdomain⟩, rfl⟩

/-- The radial blue-box tile clipped to Craciun's ordered projective domain. -/
noncomputable def craciunProjectiveArrangementRadialPatch {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (C : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) :
    Set (Fin (n + 1) → ℝ) :=
  radialBoxDiagramTile (craciunProjectiveArrangementTile upper
    (fanNormalSet F hFdual) C) upper
    (fun x hx i => craciunProjectiveArrangementTile_nonnegative
      upper (fanNormalSet F hFdual) C hx i)
    (fun x hx => craciunProjectiveArrangementTile_nonzero
      upper (fanNormalSet F hFdual) C hx) hupper ∩ craciunProjectiveDomain

/-- The clipped overlap of two radial arrangement patches; its compactness permits restriction of
the one-bit fiber atlas before passing this shared face to the recursive fill. -/
noncomputable def craciunProjectiveArrangementRadialOverlapPatch {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) :
    Set (Fin (n + 1) → ℝ) :=
  craciunProjectiveArrangementRadialPatch upper hupper F hFdual C ∩
    craciunProjectiveArrangementRadialPatch upper hupper F hFdual D

/-- The face-recursion witness supplies compactness of the actual clipped radial overlap, so that
the overlap can be used as a closed restriction domain for the neighboring one-bit patches. -/
theorem craciunProjectiveArrangementRadialOverlapPatch_isCompact {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (hupper : ∀ i, 0 < upper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual)}) (hne : C ≠ D) :
    IsCompact (craciunProjectiveArrangementRadialOverlapPatch upper hupper F hFdual C D) := by
  obtain ⟨_, _, _, _, _, _, _, _, hcompact, _, _⟩ :=
    craciunProjectiveArrangementRadialOverlap_commonFace upper hupper F hFdual C D hne
  simpa [craciunProjectiveArrangementRadialOverlapPatch,
    craciunProjectiveArrangementRadialPatch] using hcompact

/-- Distinct projective arrangement tiles have disjoint projected interiors after radial lifting.
The result follows because each projection stays in its closed cone and the arrangement cone
interiors are disjoint. -/
theorem craciunProjectiveArrangementTiles_projectedInteriorsDisjoint {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (hupper : ∀ i, 0 < upper i)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ hyperplaneArrangementFamily T}) (hne : C ≠ D) :
    interior (forgetLastCoordinate n ''
      (radialBoxDiagramTile (craciunProjectiveArrangementTile upper T C) upper
        (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
        (fun x hx hzero => by
          have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
          rw [hx.2.1] at hcoord
          norm_num at hcoord)
        hupper ∩ craciunProjectiveDomain)) ∩
    interior (forgetLastCoordinate n ''
      (radialBoxDiagramTile (craciunProjectiveArrangementTile upper T D) upper
        (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
        (fun x hx hzero => by
          have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
          rw [hx.2.1] at hcoord
          norm_num at hcoord)
        hupper ∩ craciunProjectiveDomain)) = ∅ := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcone : interior (C.1 : Set (EuclideanSpace ℝ (Fin n))) ∩
      interior (D.1 : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
    hyperplaneArrangementFamily_interiors_disjoint C.2 D.2 (by
      intro h
      exact hne (Subtype.ext h))
  have hCsub : forgetLastCoordinate n ''
      (radialBoxDiagramTile (craciunProjectiveArrangementTile upper T C) upper
        (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
        (fun x hx hzero => by
          have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
          rw [hx.2.1] at hcoord
          norm_num at hcoord)
        hupper ∩ craciunProjectiveDomain) ⊆ e '' (C.1 : Set _) :=
    craciunProjectiveArrangementTile_radialProjection_subset upper T hupper C
  have hDsub : forgetLastCoordinate n ''
      (radialBoxDiagramTile (craciunProjectiveArrangementTile upper T D) upper
        (fun x hx i => le_trans (by norm_num) (hx.1.1 i))
        (fun x hx hzero => by
          have hcoord : x 0 = 0 := congrArg (fun f => f 0) hzero
          rw [hx.2.1] at hcoord
          norm_num at hcoord)
        hupper ∩ craciunProjectiveDomain) ⊆ e '' (D.1 : Set _) :=
    craciunProjectiveArrangementTile_radialProjection_subset upper T hupper D
  have hCpre : e ⁻¹' (e '' (C.1 : Set (EuclideanSpace ℝ (Fin n)))) = C.1 := by
    ext x
    simp
  have hDpre : e ⁻¹' (e '' (D.1 : Set (EuclideanSpace ℝ (Fin n)))) = D.1 := by
    ext x
    simp
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro hy
  have hyC : y ∈ interior (e '' (C.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
    interior_mono hCsub hy.1
  have hyD : y ∈ interior (e '' (D.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
    interior_mono hDsub hy.2
  have hpreC := preimage_interior_subset_interior_preimage
    (t := e '' (C.1 : Set (EuclideanSpace ℝ (Fin n)))) e.continuous
    (show e.symm y ∈ e ⁻¹' interior (e '' (C.1 : Set _)) by simpa using hyC)
  have hpreD := preimage_interior_subset_interior_preimage
    (t := e '' (D.1 : Set (EuclideanSpace ℝ (Fin n)))) e.continuous
    (show e.symm y ∈ e ⁻¹' interior (e '' (D.1 : Set _)) by simpa using hyD)
  have hcontr : e.symm y ∈ interior (C.1 : Set _) ∩ interior (D.1 : Set _) := by
    simpa [hCpre, hDpre] using And.intro hpreC hpreD
  rw [hcone] at hcontr
  exact hcontr

/-- Feed the concrete projective arrangement into Craciun's one-bit fiber refinement. The result
retains parent arrangement labels while subdividing each projected tile into compact pieces small
enough for local wall-chart selection (§7.4.3 Case 1.2). -/
noncomputable def craciunProjectiveArrangement_smallPatchCover {n : ℕ}
    (upper : Fin (n + 1) → ℝ) (T : Finset (EuclideanSpace ℝ (Fin n)))
    (epsilon eta : ℝ) (hupperPositive : ∀ i, 0 < upper i)
    (hepsilon : 0 < epsilon) (heta : 0 < eta) := by
  classical
  let I := {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
    C ∈ hyperplaneArrangementFamily T}
  letI : Fintype I := Finset.fintypeCoeSort (hyperplaneArrangementFamily T)
  exact compactProjectiveRadialFamily_smallPatchCover_refiningDiagramTiles
    (fun C : I => craciunProjectiveArrangementTile upper T C) upper epsilon eta
    (fun C x hx => craciunProjectiveArrangementTile_nonnegative upper T C hx)
    (fun C x hx => craciunProjectiveArrangementTile_nonzero upper T C hx)
    (fun C x hx => craciunProjectiveArrangementTile_anchor upper T C hx)
    (fun C => isCompact_craciunProjectiveArrangementTile upper T C)
    hupperPositive hepsilon heta
    (fun x hx hanchor hbound => craciunProjectiveArrangementTiles_cover upper T x hx hanchor hbound)
    (fun C D hne => craciunProjectiveArrangementTiles_projectedInteriorsDisjoint
      upper T hupperPositive C D hne)

end FanRefinement

end CRNT
namespace CRNT
namespace FanRefinement

open ZeroSeparatingInduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

inductive FiniteOverlapDependency {q m : ℕ} :
    OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m →
      OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m → Prop
  | inherited {a b : OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m}
      (hdep : OneBitFanFaceSeamDependency (E := E) a b) :
      FiniteOverlapDependency a b
  | baseLeft (C : ProperCone ℝ E) (i j : Fin q) (cell : OneBitFiberCell m)
      (hij : i.val < j.val) :
      FiniteOverlapDependency ((C, Sum.inr (i, j)), cell) ((C, Sum.inl i), cell)
  | baseRight (C : ProperCone ℝ E) (i j : Fin q) (cell : OneBitFiberCell m)
      (hij : i.val < j.val) :
      FiniteOverlapDependency ((C, Sum.inr (i, j)), cell) ((C, Sum.inl j), cell)

def finiteSeamLabelRank {q : ℕ} : Sum (Fin q) (Fin q × Fin q) → ℕ
  | .inl i => 2 * i.val + 1
  | .inr (i, j) => 2 * min i.val j.val

noncomputable def finiteSeamTaskRank {q m : ℕ}
    (a : OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m) : ℕ :=
  (2 * q + 1) * oneBitFanFaceTaskRank a + finiteSeamLabelRank a.1.2

theorem finiteSeamLabelRank_lt_bound {q : ℕ}
    (label : Sum (Fin q) (Fin q × Fin q)) :
    finiteSeamLabelRank label < 2 * q + 1 := by
  cases label with
  | inl i => simp [finiteSeamLabelRank]
  | inr pair =>
      rcases pair with ⟨i, j⟩
      simp [finiteSeamLabelRank]

theorem finiteSeamRank_lt_of_geoRank_lt {q m : ℕ}
    {a b : OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m}
    (hgeo : oneBitFanFaceTaskRank a < oneBitFanFaceTaskRank b) :
    finiteSeamTaskRank a < finiteSeamTaskRank b := by
  have ha := finiteSeamLabelRank_lt_bound a.1.2
  have hb := finiteSeamLabelRank_lt_bound b.1.2
  calc
    (2 * q + 1) * oneBitFanFaceTaskRank a + finiteSeamLabelRank a.1.2 <
        (2 * q + 1) * oneBitFanFaceTaskRank a + (2 * q + 1) :=
      Nat.add_lt_add_left ha _
    _ = (2 * q + 1) * (oneBitFanFaceTaskRank a + 1) := by simp [Nat.mul_add]
    _ ≤ (2 * q + 1) * oneBitFanFaceTaskRank b :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hgeo)
    _ ≤ (2 * q + 1) * oneBitFanFaceTaskRank b + finiteSeamLabelRank b.1.2 :=
      Nat.le_add_right _ _

theorem finiteOverlapDependency_wellFounded [FiniteDimensional ℝ E]
    {q m : ℕ} : WellFounded (FiniteOverlapDependency (E := E) (q := q) (m := m)) := by
  have hmeasure : WellFounded (fun a b : OneBitFanFaceTask E
      (Sum (Fin q) (Fin q × Fin q)) m => finiteSeamTaskRank a < finiteSeamTaskRank b) :=
    InvImage.wf finiteSeamTaskRank (Nat.lt_wfRel).2
  apply hmeasure.mono
  intro a b hab
  cases hab with
  | inherited hdep =>
      have hgeo : oneBitFanFaceTaskRank a < oneBitFanFaceTaskRank b := by
        cases hdep with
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
      exact finiteSeamRank_lt_of_geoRank_lt hgeo
  | baseLeft C i j cell hij =>
      have hlabels : finiteSeamLabelRank (Sum.inr (i, j)) < finiteSeamLabelRank (Sum.inl i) := by
        change 2 * min i.val j.val < 2 * i.val + 1
        rw [Nat.min_eq_left (Nat.le_of_lt hij)]
        omega
      have hbase : oneBitFanFaceTaskRank
          (E := E) (ι := Sum (Fin q) (Fin q × Fin q)) (m := m)
          ((C, Sum.inr (i, j)), cell) = oneBitFanFaceTaskRank
          (E := E) (ι := Sum (Fin q) (Fin q × Fin q)) (m := m)
          ((C, Sum.inl i), cell) := rfl
      unfold finiteSeamTaskRank
      rw [hbase]
      exact Nat.add_lt_add_left hlabels _
  | baseRight C i j cell hij =>
      have hlabels : finiteSeamLabelRank (Sum.inr (i, j)) < finiteSeamLabelRank (Sum.inl j) := by
        change 2 * min i.val j.val < 2 * j.val + 1
        rw [Nat.min_eq_left (Nat.le_of_lt hij)]
        omega
      have hbase : oneBitFanFaceTaskRank
          (E := E) (ι := Sum (Fin q) (Fin q × Fin q)) (m := m)
          ((C, Sum.inr (i, j)), cell) = oneBitFanFaceTaskRank
          (E := E) (ι := Sum (Fin q) (Fin q × Fin q)) (m := m)
          ((C, Sum.inl j), cell) := rfl
      unfold finiteSeamTaskRank
      rw [hbase]
      exact Nat.add_lt_add_left hlabels _

noncomputable def finiteOverlapDependency_recursion [FiniteDimensional ℝ E]
    {q m : ℕ}
    {P : OneBitFanFaceTask E (Sum (Fin q) (Fin q × Fin q)) m → Sort v}
    (step : ∀ task, (∀ predecessor,
      FiniteOverlapDependency (E := E) (q := q) (m := m) predecessor task → P predecessor) →
        P task) :
    ∀ task, P task :=
  (finiteOverlapDependency_wellFounded (E := E) (q := q) (m := m)).fix step

theorem finiteOverlapDependency_taskPatch_subset {n m q : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (smallTile : Fin q → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ C label y, y ∈ euclideanProperConeMixedTileBaseTile base smallTile
      (C, label) → lower y ≤ upper y)
    {predecessor task : OneBitFanFaceTask (EuclideanSpace ℝ (Fin n))
      (Sum (Fin q) (Fin q × Fin q)) m}
    (hdep : FiniteOverlapDependency (E := EuclideanSpace ℝ (Fin n)) predecessor task) :
    oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile) lower upper predecessor ⊆
      oneBitFanFaceTaskPatch facePatch
        (euclideanProperConeMixedTileBaseTile base smallTile) lower upper task := by
  cases hdep with
  | inherited hdep =>
      exact oneBitFanFaceSeamDependency.taskPatch_subset facePatch base smallTile lower upper
        horder hdep
  | baseLeft C i j cell hij =>
      have hbase : euclideanProperConeMixedTileBaseTile base smallTile
          (C, Sum.inr (i, j)) ⊆
          euclideanProperConeMixedTileBaseTile base smallTile (C, Sum.inl i) := by
        intro y hy
        change y ∈ euclideanProperConeBaseTile base C ∩ (smallTile i ∩ smallTile j) at hy
        change y ∈ euclideanProperConeBaseTile base C ∩ smallTile i
        exact ⟨hy.1, hy.2.1⟩
      cases cell with
      | strip k =>
          intro x hx
          exact ⟨hx.1, projectionFiberSubdivisionTile_mono hbase lower upper k hx.2⟩
      | endpoint k =>
          intro x hx
          exact ⟨hx.1, Set.image_mono hbase hx.2⟩
  | baseRight C i j cell hij =>
      have hbase : euclideanProperConeMixedTileBaseTile base smallTile
          (C, Sum.inr (i, j)) ⊆
          euclideanProperConeMixedTileBaseTile base smallTile (C, Sum.inl j) := by
        intro y hy
        change y ∈ euclideanProperConeBaseTile base C ∩ (smallTile i ∩ smallTile j) at hy
        change y ∈ euclideanProperConeBaseTile base C ∩ smallTile j
        exact ⟨hy.1, hy.2.2⟩
      cases cell with
      | strip k =>
          intro x hx
          exact ⟨hx.1, projectionFiberSubdivisionTile_mono hbase lower upper k hx.2⟩
      | endpoint k =>
          intro x hx
          exact ⟨hx.1, Set.image_mono hbase hx.2⟩

theorem compactSmallBaseTiling_boundary_overlap_tasks_at {n m : ℕ}
    {base : Set (Fin n → ℝ)} {eta : ℝ}
    (T : ZeroSeparatingInduction.CompactSmallBaseTiling base eta)
    {i : Fin T.count} {x : Fin n → ℝ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (cell : OneBitFiberCell m)
    (hxb : x ∈ interior base) (hxi : x ∈ T.tile i)
    (hxnot : x ∉ interior (T.tile i)) :
    ∃ j : Fin T.count, j ≠ i ∧ x ∈ T.tile i ∩ T.tile j ∧
      ((FiniteOverlapDependency
          ((C, Sum.inr (i, j)), cell) ((C, Sum.inl i), cell) ∧
        FiniteOverlapDependency
          ((C, Sum.inr (i, j)), cell) ((C, Sum.inl j), cell)) ∨
       (FiniteOverlapDependency
          ((C, Sum.inr (j, i)), cell) ((C, Sum.inl i), cell) ∧
        FiniteOverlapDependency
          ((C, Sum.inr (j, i)), cell) ((C, Sum.inl j), cell))) := by
  obtain ⟨j, hji, hxj⟩ := T.boundary_incident_tile hxb hxnot
  refine ⟨j, hji, ⟨hxi, hxj⟩, ?_⟩
  by_cases horder : i.val < j.val
  · left
    exact ⟨FiniteOverlapDependency.baseLeft C i j cell horder,
      FiniteOverlapDependency.baseRight C i j cell horder⟩
  · right
    have hvalNe : i.val ≠ j.val := by
      intro hval
      exact hji (Fin.ext hval.symm)
    have hrev : j.val < i.val := by omega
    exact ⟨FiniteOverlapDependency.baseRight C j i cell hrev,
      FiniteOverlapDependency.baseLeft C j i cell hrev⟩
end FanRefinement
end CRNT
namespace CRNT
namespace FanRefinement

open ZeroSeparatingInduction

theorem CompactSmallBaseTiling.boundary_overlap_patch_at {n m : ℕ}
    {base : Set (Fin n → ℝ)} {eta : ℝ}
    (T : CompactSmallBaseTiling base eta)
    (facePatch : Set (Fin (n + 1) → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ C label y, y ∈ euclideanProperConeMixedTileBaseTile base T.tile
      (C, label) → lower y ≤ upper y)
    {i : Fin T.count} {x : Fin (n + 1) → ℝ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (cell : OneBitFiberCell m)
    (hx : x ∈ oneBitFanFaceTaskPatch facePatch
      (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
      ((C, Sum.inl i), cell))
    (hyInterior : forgetLastCoordinate n x ∈ interior base)
    (hyNotInterior : forgetLastCoordinate n x ∉ interior (T.tile i)) :
    ∃ j : Fin T.count, j ≠ i ∧
      forgetLastCoordinate n x ∈ T.tile i ∩ T.tile j ∧
      ((FiniteOverlapDependency
          ((C, Sum.inr (i, j)), cell) ((C, Sum.inl i), cell) ∧
        FiniteOverlapDependency
          ((C, Sum.inr (i, j)), cell) ((C, Sum.inl j), cell) ∧
        oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inr (i, j)), cell) ⊆
        oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inl i), cell) ∧
        x ∈ oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inr (i, j)), cell)) ∨
       (FiniteOverlapDependency
          ((C, Sum.inr (j, i)), cell) ((C, Sum.inl i), cell) ∧
        FiniteOverlapDependency
          ((C, Sum.inr (j, i)), cell) ((C, Sum.inl j), cell) ∧
        oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inr (j, i)), cell) ⊆
        oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inl i), cell) ∧
        x ∈ oneBitFanFaceTaskPatch facePatch
          (euclideanProperConeMixedTileBaseTile base T.tile) lower upper
          ((C, Sum.inr (j, i)), cell))) := by
  cases cell with
  | strip k =>
      have hxface : x ∈ facePatch := hx.1
      have hstrip : (let y := forgetLastCoordinate n x;
          y ∈ euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inl i) ∧
            projectionFiberSubdivisionEndpoint lower upper k.castSucc y ≤ x (Fin.last n) ∧
              x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper k.succ y) := by
        have hxstrip := hx.2
        change (let y := forgetLastCoordinate n x;
          y ∈ euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inl i) ∧
            projectionFiberSubdivisionEndpoint lower upper k.castSucc y ≤ x (Fin.last n) ∧
              x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper k.succ y)
          at hxstrip
        exact hxstrip
      have hbase : forgetLastCoordinate n x ∈
          euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inl i) := hstrip.1
      change forgetLastCoordinate n x ∈ euclideanProperConeBaseTile base C ∩ T.tile i at hbase
      have hcone : forgetLastCoordinate n x ∈ euclideanProperConeBaseTile base C := hbase.1
      obtain ⟨j, hji, htiles, hdeps⟩ := compactSmallBaseTiling_boundary_overlap_tasks_at
        T C (.strip k)
        hyInterior hbase.2 hyNotInterior
      refine ⟨j, hji, htiles, ?_⟩
      rcases hdeps with hdeps | hdeps
      · left
        refine ⟨hdeps.1, hdeps.2, ?_, ?_⟩
        · exact finiteOverlapDependency_taskPatch_subset facePatch base T.tile lower upper
            horder hdeps.1
        refine ⟨hxface, ?_⟩
        change (let y := forgetLastCoordinate n x;
          y ∈ euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inr (i, j)) ∧
            projectionFiberSubdivisionEndpoint lower upper k.castSucc y ≤ x (Fin.last n) ∧
              x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper k.succ y)
        have hpairBase : forgetLastCoordinate n x ∈
            euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inr (i, j)) := by
          change forgetLastCoordinate n x ∈
            euclideanProperConeBaseTile base C ∩ (T.tile i ∩ T.tile j)
          exact ⟨hcone, htiles.1, htiles.2⟩
        exact ⟨hpairBase, hstrip.2.1, hstrip.2.2⟩
      · right
        refine ⟨hdeps.1, hdeps.2, ?_, ?_⟩
        · exact finiteOverlapDependency_taskPatch_subset facePatch base T.tile lower upper
            horder hdeps.1
        refine ⟨hxface, ?_⟩
        change (let y := forgetLastCoordinate n x;
          y ∈ euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inr (j, i)) ∧
            projectionFiberSubdivisionEndpoint lower upper k.castSucc y ≤ x (Fin.last n) ∧
              x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper k.succ y)
        have hpairBase : forgetLastCoordinate n x ∈
            euclideanProperConeMixedTileBaseTile base T.tile (C, Sum.inr (j, i)) := by
          change forgetLastCoordinate n x ∈
            euclideanProperConeBaseTile base C ∩ (T.tile j ∩ T.tile i)
          exact ⟨hcone, htiles.2, htiles.1⟩
        exact ⟨hpairBase, hstrip.2.1, hstrip.2.2⟩
  | endpoint e =>
      have hxface : x ∈ facePatch := hx.1
      rcases hx.2 with ⟨y, hybase, rfl⟩
      have hyInterior' : y ∈ interior base := by
        simpa [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate] using hyInterior
      have hyNotInterior' : y ∉ interior (T.tile i) := by
        simpa [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate] using hyNotInterior
      change y ∈ euclideanProperConeBaseTile base C ∩ T.tile i at hybase
      have hcone : y ∈ euclideanProperConeBaseTile base C := hybase.1
      obtain ⟨j, hji, htiles, hdeps⟩ := compactSmallBaseTiling_boundary_overlap_tasks_at
        T C (.endpoint e)
        hyInterior' hybase.2 hyNotInterior'
      refine ⟨j, hji, ?_, ?_⟩
      · simpa [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate] using htiles
      rcases hdeps with hdeps | hdeps
      · left
        refine ⟨hdeps.1, hdeps.2, ?_, ?_⟩
        · exact finiteOverlapDependency_taskPatch_subset facePatch base T.tile lower upper
            horder hdeps.1
        refine ⟨hxface, ?_⟩
        exact ⟨y, by
          change y ∈ euclideanProperConeBaseTile base C ∩ (T.tile i ∩ T.tile j)
          exact ⟨hcone, htiles.1, htiles.2⟩, rfl⟩
      · right
        refine ⟨hdeps.1, hdeps.2, ?_, ?_⟩
        · exact finiteOverlapDependency_taskPatch_subset facePatch base T.tile lower upper
            horder hdeps.1
        refine ⟨hxface, ?_⟩
        exact ⟨y, by
          change y ∈ euclideanProperConeBaseTile base C ∩ (T.tile j ∩ T.tile i)
          exact ⟨hcone, htiles.2, htiles.1⟩, rfl⟩

end FanRefinement
end CRNT
