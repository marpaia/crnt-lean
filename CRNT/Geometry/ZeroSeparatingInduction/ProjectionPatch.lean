import CRNT.Geometry.ZeroSeparatingInduction.FiberSubdivision

namespace CRNT

namespace ZeroSeparatingInduction

open scoped Pointwise
open scoped InnerProductSpace
open ZeroSeparatingCurve2D

private def projectionFiberSubdivisionVerticalPath {n : ℕ}
    (y : Fin n → ℝ) (z : ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc y (z + t)

private theorem continuous_projectionFiberSubdivisionVerticalPath {n : ℕ}
    (y : Fin n → ℝ) (z : ℝ) :
    Continuous (projectionFiberSubdivisionVerticalPath y z) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | cast j =>
      simp only [projectionFiberSubdivisionVerticalPath, Fin.snoc_castSucc]
      exact continuous_const
  | last =>
      simp only [projectionFiberSubdivisionVerticalPath, Fin.snoc_last]
      exact continuous_const.add continuous_id

/-- Every point in the ambient interior of a closed fiber strip lies strictly between its
vertical endpoints. Perturbing only the last coordinate in either direction would otherwise leave
the strip while remaining in every neighborhood of the point. -/
theorem interior_projectionFiberSubdivisionTile_subset_fiberInteriorTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (i : Fin (m + 1)) (x : Fin (n + 1) → ℝ)
    (hx : x ∈ interior (projectionFiberSubdivisionTile base lower upper i)) :
    x ∈ projectionFiberSubdivisionFiberInteriorTile base lower upper i := by
  let y := forgetLastCoordinate n x
  let z := x (Fin.last n)
  have hxy : Fin.snoc y z = x := by
    ext j
    cases j using Fin.lastCases with
    | cast k => simp [y, z, forgetLastCoordinate, Fin.snoc_castSucc]
    | last => simp [y, z, Fin.snoc_last]
  have hz : Fin.snoc y z ∈ interior
      (projectionFiberSubdivisionTile base lower upper i) := by
    simpa [hxy] using hx
  have hpreopen : IsOpen {t : ℝ | projectionFiberSubdivisionVerticalPath y z t ∈
      interior (projectionFiberSubdivisionTile base lower upper i)} :=
    isOpen_interior.preimage (continuous_projectionFiberSubdivisionVerticalPath y z)
  have hzero : (0 : ℝ) ∈ {t : ℝ | projectionFiberSubdivisionVerticalPath y z t ∈
      interior (projectionFiberSubdivisionTile base lower upper i)} := by
    simpa [projectionFiberSubdivisionVerticalPath] using hz
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hpreopen) 0 hzero
  have hcoords := (mem_projectionFiberSubdivisionTile_snoc_iff base lower upper i y z).mp
    (by simpa [hxy] using (interior_subset hx))
  have hlowstrict : projectionFiberSubdivisionEndpoint lower upper i.castSucc y < z := by
    by_contra hnot
    have heq : projectionFiberSubdivisionEndpoint lower upper i.castSucc y = z := by linarith
    let t : ℝ := -r / 2
    have hdist : dist t 0 < r := by
      rw [dist_eq_norm, Real.norm_eq_abs]
      dsimp [t]
      simp only [sub_zero]
      rw [abs_of_neg (by linarith : -r / 2 < 0)]
      linarith
    have htm : t ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball] using hdist
    have hpathmem := hball htm
    have htile : projectionFiberSubdivisionVerticalPath y z t ∈
        projectionFiberSubdivisionTile base lower upper i := interior_subset hpathmem
    have hperturbed :=
      (mem_projectionFiberSubdivisionTile_snoc_iff base lower upper i y (z + t)).mp
        (by simpa [projectionFiberSubdivisionVerticalPath] using htile)
    have hbound := hperturbed.2.1
    dsimp [t] at hbound
    linarith
  have hupstrict : z < projectionFiberSubdivisionEndpoint lower upper i.succ y := by
    by_contra hnot
    have heq : z = projectionFiberSubdivisionEndpoint lower upper i.succ y := by linarith
    let t : ℝ := r / 2
    have hdist : dist t 0 < r := by
      rw [dist_eq_norm, Real.norm_eq_abs]
      dsimp [t]
      simp only [sub_zero]
      rw [abs_of_pos (by linarith : 0 < r / 2)]
      linarith
    have htm : t ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball] using hdist
    have hpathmem := hball htm
    have htile : projectionFiberSubdivisionVerticalPath y z t ∈
        projectionFiberSubdivisionTile base lower upper i := interior_subset hpathmem
    have hperturbed :=
      (mem_projectionFiberSubdivisionTile_snoc_iff base lower upper i y (z + t)).mp
        (by simpa [projectionFiberSubdivisionVerticalPath] using htile)
    have hbound := hperturbed.2.2
    dsimp [t] at hbound
    linarith
  exact (mem_projectionFiberSubdivisionFiberInteriorTile_iff base lower upper i x).2
    ⟨by simpa [y] using hcoords.1,
      by simpa [y, z] using hlowstrict,
      by simpa [y, z] using hupstrict⟩

/-- Distinct fiber subdivision tiles have disjoint ordinary ambient interiors. This upgrades the
fiberwise interval separation to the full-dimensional interior condition used by the blueprint. -/
theorem disjoint_projectionFiberSubdivisionTile_ambientInteriors {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (i j : Fin (m + 1)) (hij : i ≠ j) :
    interior (projectionFiberSubdivisionTile base lower upper i) ∩
      interior (projectionFiberSubdivisionTile base lower upper j) = ∅ := by
  have hfiber := disjoint_projectionFiberSubdivisionFiberInteriorTiles
    base lower upper horder i j hij
  ext x
  constructor
  · rintro ⟨hxi, hxj⟩
    have hmem : x ∈ projectionFiberSubdivisionFiberInteriorTile base lower upper i ∩
        projectionFiberSubdivisionFiberInteriorTile base lower upper j :=
      ⟨interior_projectionFiberSubdivisionTile_subset_fiberInteriorTile
          base lower upper i x hxi,
        interior_projectionFiberSubdivisionTile_subset_fiberInteriorTile
          base lower upper j x hxj⟩
    rw [hfiber] at hmem
    simpa using hmem
  · simp

/-- The point on a subdivision seam above `y`, obtained by lifting the shared endpoint into the
next-dimensional coordinate space. -/
noncomputable def projectionFiberSubdivisionEndpointGraphPoint {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 2)) (y : Fin n → ℝ) :
    Fin (n + 1) → ℝ := Fin.snoc y (projectionFiberSubdivisionEndpoint lower upper i y)

/-- The endpoint graph varies continuously with its projected point. -/
theorem continuous_projectionFiberSubdivisionEndpointGraphPoint {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 2))
    (hlower : Continuous lower) (hupper : Continuous upper) :
    Continuous (projectionFiberSubdivisionEndpointGraphPoint lower upper i) := by
  apply continuous_pi
  intro j
  cases j using Fin.lastCases with
  | cast k =>
      simp only [projectionFiberSubdivisionEndpointGraphPoint, Fin.snoc_castSucc]
      exact continuous_apply k
  | last =>
      simp only [projectionFiberSubdivisionEndpointGraphPoint, Fin.snoc_last]
      exact continuous_projectionFiberSubdivisionEndpoint lower upper i hlower hupper

/-- Adjacent closed strips meet exactly on the graph of their common subdivision endpoint. -/
theorem projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin m) :
    projectionFiberSubdivisionTile base lower upper i.castSucc ∩
      projectionFiberSubdivisionTile base lower upper i.succ =
    (fun y : Fin n → ℝ =>
      projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y) '' base := by
  ext x
  constructor
  · rintro ⟨hxleft, hxright⟩
    let y := forgetLastCoordinate n x
    let z := x (Fin.last n)
    have hxy : Fin.snoc y z = x := by
      ext j
      cases j using Fin.lastCases with
      | cast k => simp [y, z, forgetLastCoordinate, Fin.snoc_castSucc]
      | last => simp [y, z, Fin.snoc_last]
    have hleft := (mem_projectionFiberSubdivisionTile_snoc_iff
      base lower upper i.castSucc y z).mp (by simpa [hxy] using hxleft)
    have hright := (mem_projectionFiberSubdivisionTile_snoc_iff
      base lower upper i.succ y z).mp (by simpa [hxy] using hxright)
    have hindex : i.castSucc.succ = i.succ.castSucc := by
      ext
      simp
    have hz : z = projectionFiberSubdivisionEndpoint lower upper i.succ.castSucc y := by
      apply le_antisymm
      · calc
          z ≤ projectionFiberSubdivisionEndpoint lower upper i.castSucc.succ y := hleft.2.2
          _ = projectionFiberSubdivisionEndpoint lower upper i.succ.castSucc y := by rw [hindex]
      · exact hright.2.1
    refine ⟨y, hleft.1, ?_⟩
    calc
      Fin.snoc y (projectionFiberSubdivisionEndpoint lower upper i.succ.castSucc y) =
          Fin.snoc y z := by rw [hz]
      _ = x := hxy
  · rintro ⟨y, hy, hxy⟩
    subst x
    have hmono := tileScaleInterpolation_monotone_of_le (m := m) (horder y hy)
    have hindex : i.castSucc.succ = i.succ.castSucc := by
      ext
      simp
    constructor
    · apply (mem_projectionFiberSubdivisionTile_snoc_iff
        base lower upper i.castSucc y _).2
      refine ⟨hy, ?_, ?_⟩
      · exact hmono (Fin.castSucc_le_succ (i.castSucc))
      · calc
          projectionFiberSubdivisionEndpoint lower upper i.succ.castSucc y =
              projectionFiberSubdivisionEndpoint lower upper i.castSucc.succ y := by rw [← hindex]
          _ ≤ projectionFiberSubdivisionEndpoint lower upper i.castSucc.succ y := le_rfl
    · apply (mem_projectionFiberSubdivisionTile_snoc_iff
        base lower upper i.succ y _).2
      refine ⟨hy, le_rfl, ?_⟩
      exact hmono (Fin.castSucc_le_succ i.succ)

/-- The shared seam of two adjacent strips projects onto the whole lower-dimensional base.
This is the projection compatibility for neighboring tiles in Craciun v3, §7.4.3, Step 2. -/
theorem projectionFiberSubdivisionAdjacentSeam_projects_onto_base {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin m) :
    forgetLastCoordinate n ''
      (projectionFiberSubdivisionTile base lower upper i.castSucc ∩
        projectionFiberSubdivisionTile base lower upper i.succ) = base := by
  rw [projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph base lower upper horder i]
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, hproj⟩
    have hproj' : forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc z) = z := by
      simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]
    rw [hproj'] at hproj
    simpa [hproj] using hz
  · intro hy
    refine ⟨projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y,
      ⟨y, hy, rfl⟩, ?_⟩
    simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]

/-- Two fiber strips with the same index over different projected base tiles agree exactly over
the intersection of those bases. The vertical interpolation is global, so restriction to an old
face commutes with the one-bit strip construction. -/
theorem projectionFiberSubdivisionTiles_intersection_eq_over_base_intersection {n m : ℕ}
    (base₁ base₂ : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (i j : Fin (m + 1)) :
    projectionFiberSubdivisionTile base₁ lower upper i ∩
        projectionFiberSubdivisionTile base₂ lower upper j =
      projectionFiberSubdivisionTile (base₁ ∩ base₂) lower upper i ∩
        projectionFiberSubdivisionTile (base₁ ∩ base₂) lower upper j := by
  ext x
  simp only [projectionFiberSubdivisionTile, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto

/-- Across two old projected faces, neighboring one-bit strips meet on the same endpoint graph
over their common projected face. This is the overlap compatibility for applying Case 1.2 on
multiple adjacent lower-dimensional patches. -/
theorem projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph_over_base_intersection
    {n m : ℕ} (base₁ base₂ : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base₁ ∩ base₂, lower y ≤ upper y) (i : Fin m) :
    projectionFiberSubdivisionTile base₁ lower upper i.castSucc ∩
        projectionFiberSubdivisionTile base₂ lower upper i.succ =
      (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y) ''
          (base₁ ∩ base₂) := by
  rw [projectionFiberSubdivisionTiles_intersection_eq_over_base_intersection
    base₁ base₂ lower upper i.castSucc i.succ]
  exact projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph
    (base₁ ∩ base₂) lower upper horder i

/-- Neighboring one-bit fiber strips above two Craciun radial boundary tiles meet exactly on the
common normalized source tile and the shared fiber endpoint graph. This combines the §8 Step 1
projective radial seam with the §7.4.3 Case 1.2 common strip subdivision. -/
theorem radialBoundaryTiles_adjacentFiberStrips_seam_eq {n m : ℕ}
    (tileA tileB : Set (Fin (n + 1) → ℝ)) (boxUpper : Fin (n + 1) → ℝ)
    (hA_nonnegative : ∀ x ∈ tileA, ∀ i, 0 ≤ x i)
    (hA_nonzero : ∀ x ∈ tileA, x ≠ 0)
    (hA_anchor : ∀ x ∈ tileA, x 0 = 1)
    (hB_nonnegative : ∀ x ∈ tileB, ∀ i, 0 ≤ x i)
    (hB_nonzero : ∀ x ∈ tileB, x ≠ 0)
    (hB_anchor : ∀ x ∈ tileB, x 0 = 1)
    (hboxUpper : ∀ i, 0 < boxUpper i)
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (k : Fin m) :
    ((radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
        craciunProjectiveDomain) ∩
      projectionFiberSubdivisionTile base lower upper k.castSucc) ∩
      ((radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.succ) =
      (radialBoxDiagramTile (tileA ∩ tileB) boxUpper
        (fun x hx i => hA_nonnegative x hx.1 i)
        (fun x hx => hA_nonzero x hx.1) hboxUpper ∩ craciunProjectiveDomain) ∩
        (fun y : Fin n → ℝ =>
          projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) '' base := by
  have hradial := radialBoxDiagramTile_projectiveDomain_intersection_eq tileA tileB boxUpper 0
    hA_nonnegative hA_nonzero hA_anchor hB_nonnegative hB_nonzero hB_anchor hboxUpper
  have hfiber := projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph
    base lower upper horder k
  ext p
  constructor
  · intro hp
    have hpRadial : p ∈
        (radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        (radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) := ⟨hp.1.1, hp.2.1⟩
    have hpFiber : p ∈
        projectionFiberSubdivisionTile base lower upper k.castSucc ∩
          projectionFiberSubdivisionTile base lower upper k.succ :=
      ⟨hp.1.2, hp.2.2⟩
    rw [hradial] at hpRadial
    rw [hfiber] at hpFiber
    exact ⟨hpRadial, hpFiber⟩
  · intro hp
    have hpRadial : p ∈
        (radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        (radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) := by
      rw [hradial]
      exact hp.1
    have hpFiber : p ∈
        projectionFiberSubdivisionTile base lower upper k.castSucc ∩
          projectionFiberSubdivisionTile base lower upper k.succ := by
      rw [hfiber]
      exact hp.2
    exact ⟨⟨hpRadial.1, hpFiber.1⟩, ⟨hpRadial.2, hpFiber.2⟩⟩

/-- Every shared point of neighboring strips over clipped radial tiles has an endpoint-graph
basepoint in their projected base, and its normalized projective source lies in the common lower
diagram tile. This is the projected-basepoint/tile-to-face incidence passed to the next induction
stage (Craciun v3, §§7.4.3 and 8). -/
theorem exists_radialBoundaryTiles_adjacentFiberStrips_projected_incidence {n m : ℕ}
    (tileA tileB : Set (Fin (n + 1) → ℝ)) (boxUpper : Fin (n + 1) → ℝ)
    (hA_nonnegative : ∀ x ∈ tileA, ∀ i, 0 ≤ x i)
    (hA_nonzero : ∀ x ∈ tileA, x ≠ 0)
    (hA_anchor : ∀ x ∈ tileA, x 0 = 1)
    (hB_nonnegative : ∀ x ∈ tileB, ∀ i, 0 ≤ x i)
    (hB_nonzero : ∀ x ∈ tileB, x ≠ 0)
    (hB_anchor : ∀ x ∈ tileB, x 0 = 1)
    (hboxUpper : ∀ i, 0 < boxUpper i)
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (k : Fin m)
    {p : Fin (n + 1) → ℝ}
    (hp : p ∈
      ((radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.castSucc) ∩
      ((radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.succ)) :
    ∃ y, y ∈ base ∧
      projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
        radialBoxDiagramTile (tileA ∩ tileB) boxUpper
          (fun x hx i => hA_nonnegative x hx.1 i)
          (fun x hx => hA_nonzero x hx.1) hboxUpper ∩ craciunProjectiveDomain ∧
      forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) = y ∧
      (fun i =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y i /
          projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y 0) ∈
        tileA ∩ tileB := by
  have hseam := radialBoundaryTiles_adjacentFiberStrips_seam_eq
    tileA tileB boxUpper hA_nonnegative hA_nonzero hA_anchor
    hB_nonnegative hB_nonzero hB_anchor hboxUpper base lower upper horder k
  rw [hseam] at hp
  rcases hp with ⟨hpRadial, hpGraph⟩
  rcases hpGraph with ⟨y, hy, rfl⟩
  refine ⟨y, hy, hpRadial, ?_, ?_⟩
  · simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]
  · exact (mem_radialBoxDiagramTile_projectiveDomain_iff (tileA ∩ tileB) boxUpper
      (fun x hx i => hA_nonnegative x hx.1 i)
      (fun x hx => hA_nonzero x hx.1)
      (fun x hx => hA_anchor x hx.1) hboxUpper).mp hpRadial |>.2.2

/-- The projection of the full adjacent-strip overlap is exactly the set of lower basepoints whose
shared endpoint satisfies the projective-domain, blue-box, and common-source-tile conditions.
This exact image identity is the lower-dimensional seam patch passed to the next stage of
Craciun's construction (§§7.4.3 and 8). -/
theorem radialBoundaryTiles_adjacentFiberStrips_projected_seam_eq {n m : ℕ}
    (tileA tileB : Set (Fin (n + 1) → ℝ)) (boxUpper : Fin (n + 1) → ℝ)
    (hA_nonnegative : ∀ x ∈ tileA, ∀ i, 0 ≤ x i)
    (hA_nonzero : ∀ x ∈ tileA, x ≠ 0)
    (hA_anchor : ∀ x ∈ tileA, x 0 = 1)
    (hB_nonnegative : ∀ x ∈ tileB, ∀ i, 0 ≤ x i)
    (hB_nonzero : ∀ x ∈ tileB, x ≠ 0)
    (hB_anchor : ∀ x ∈ tileB, x 0 = 1)
    (hboxUpper : ∀ i, 0 < boxUpper i)
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (k : Fin m) :
    forgetLastCoordinate n ''
      (((radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.castSucc) ∩
      ((radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.succ)) =
      {y | y ∈ base ∧
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
          craciunProjectiveDomain ∧
        (∀ i, projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y i ≤
          boxUpper i) ∧
        (fun i =>
          projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y i /
            projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y 0) ∈
          tileA ∩ tileB} := by
  rw [radialBoundaryTiles_adjacentFiberStrips_seam_eq
    tileA tileB boxUpper hA_nonnegative hA_nonzero hA_anchor
    hB_nonnegative hB_nonzero hB_anchor hboxUpper base lower upper horder k]
  ext y
  constructor
  · rintro ⟨p, ⟨hpRadial, hpGraph⟩, hproject⟩
    rcases hpGraph with ⟨z, hz, rfl⟩
    have hforget : forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc z) = z := by
      simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]
    rw [hforget] at hproject
    subst y
    have hconditions := (mem_radialBoxDiagramTile_projectiveDomain_iff (tileA ∩ tileB)
      boxUpper (fun x hx i => hA_nonnegative x hx.1 i)
      (fun x hx => hA_nonzero x hx.1)
      (fun x hx => hA_anchor x hx.1) hboxUpper).mp hpRadial
    exact ⟨hz, hconditions.1, hconditions.2.1, hconditions.2.2⟩
  · rintro ⟨hy, hdomain, hbox, hsource⟩
    have hRadial := (mem_radialBoxDiagramTile_projectiveDomain_iff (tileA ∩ tileB)
      boxUpper (fun x hx i => hA_nonnegative x hx.1 i)
      (fun x hx => hA_nonzero x hx.1)
      (fun x hx => hA_anchor x hx.1) hboxUpper).mpr
        ⟨hdomain, hbox, hsource⟩
    refine ⟨projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y,
      ⟨hRadial, ⟨y, hy, rfl⟩⟩, ?_⟩
    simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]

/-- A shared endpoint seam is compact over a compact projected base when its boundary graphs are
continuous. -/
theorem isCompact_projectionFiberSubdivisionAdjacentSeam {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (i : Fin m) :
    IsCompact ((fun y : Fin n → ℝ =>
      projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y) '' base) := by
  exact hbase.image (continuous_projectionFiberSubdivisionEndpointGraphPoint
    lower upper i.succ.castSucc hlower hupper)

/-- The lower-dimensional patch obtained by projecting the common seam of adjacent restricted
radial tiles is compact. It is the intersection of a compact common-source radial tile and the
compact shared endpoint graph, so it can be passed to the next finite face refinement. -/
theorem isCompact_radialBoundaryTiles_adjacentFiberStrips_projected_seam {n m : ℕ}
    (tileA tileB : Set (Fin (n + 1) → ℝ)) (boxUpper : Fin (n + 1) → ℝ)
    (hA_nonnegative : ∀ x ∈ tileA, ∀ i, 0 ≤ x i)
    (hA_nonzero : ∀ x ∈ tileA, x ≠ 0)
    (hA_anchor : ∀ x ∈ tileA, x 0 = 1)
    (hB_nonnegative : ∀ x ∈ tileB, ∀ i, 0 ≤ x i)
    (hB_nonzero : ∀ x ∈ tileB, x ≠ 0)
    (hB_anchor : ∀ x ∈ tileB, x 0 = 1)
    (hboxUpper : ∀ i, 0 < boxUpper i)
    (hA_compact : IsCompact tileA) (hB_compact : IsCompact tileB)
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase_compact : IsCompact base) (hlower : Continuous lower)
    (hupper : Continuous upper) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (k : Fin m) :
    IsCompact (forgetLastCoordinate n ''
      (((radialBoxDiagramTile tileA boxUpper hA_nonnegative hA_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.castSucc) ∩
      ((radialBoxDiagramTile tileB boxUpper hB_nonnegative hB_nonzero hboxUpper ∩
          craciunProjectiveDomain) ∩
        projectionFiberSubdivisionTile base lower upper k.succ))) := by
  have hcommon_source : IsCompact (tileA ∩ tileB) := hA_compact.inter hB_compact
  have hcommon_radial := isCompact_radialBoxDiagramTile_projectiveDomain
    (tileA ∩ tileB) boxUpper 0
    (fun x hx i => hA_nonnegative x hx.1 i)
    (fun x hx => hA_nonzero x hx.1)
    (fun x hx => hA_anchor x hx.1) hboxUpper hcommon_source
  have hendpoint := isCompact_projectionFiberSubdivisionAdjacentSeam
    base lower upper hbase_compact hlower hupper k
  have hseam := radialBoundaryTiles_adjacentFiberStrips_seam_eq
    tileA tileB boxUpper hA_nonnegative hA_nonzero hA_anchor
    hB_nonnegative hB_nonzero hB_anchor hboxUpper base lower upper
    horder k
  rw [hseam]
  exact (hcommon_radial.inter hendpoint).image
    (forgetLastCoordinate n).continuous_of_finiteDimensional

/-- A certificate for the bounded Case 1.2 refinement: finitely many compact strips cover the
filled fiber band, each strip projects onto the whole lower-dimensional base, and each vertical
fiber width is at most `epsilon`. -/
structure CompactProjectionFiberTiling {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ) where
  /-- The number of equal strips in each fiber is `subdivisionCount + 1`. -/
  subdivisionCount : ℕ
  /-- A continuous center graph selects one point in every vertical fiber of each strip. -/
  tile_center : ∀ i : Fin (subdivisionCount + 1), (Fin n → ℝ) → ℝ
  /-- The selected representative is the midpoint of its equal-width fiber strip, so it cannot
  lie on a shared endpoint seam when the parent fiber has positive height. -/
  tile_center_eq_midpoint : ∀ i y,
    tile_center i y = projectionFiberSubdivisionCenter lower upper i y
  tile_center_continuous : ∀ i, Continuous (tile_center i)
  tile_center_mem : ∀ i y, y ∈ base →
    Fin.snoc y (tile_center i y) ∈
      projectionFiberSubdivisionTile base lower upper i
  /-- The graph of the selected center representatives projects onto the entire base of each
  strip. This retains the projected-basepoint invariant in the tiling certificate. -/
  tile_center_graph_incidence : ∀ i : Fin (subdivisionCount + 1),
    projectionFiberSubdivisionCenterGraph base tile_center i ⊆
        projectionFiberSubdivisionTile base lower upper i ∧
      forgetLastCoordinate n '' projectionFiberSubdivisionCenterGraph base tile_center i = base
  /-- Interiors along the subdivided coordinate do not overlap; closed tiles may meet at seams. -/
  fiber_interiors_disjoint : ∀ i j, i ≠ j →
    projectionFiberSubdivisionFiberInteriorTile (m := subdivisionCount) base lower upper i ∩
      projectionFiberSubdivisionFiberInteriorTile (m := subdivisionCount) base lower upper j =
        ∅
  /-- The ordinary ambient interiors of distinct closed strip tiles are disjoint. -/
  ambient_interiors_disjoint : ∀ i j, i ≠ j →
    interior (projectionFiberSubdivisionTile (m := subdivisionCount) base lower upper i) ∩
      interior (projectionFiberSubdivisionTile (m := subdivisionCount) base lower upper j) = ∅
  /-- Adjacent closed strips meet exactly on the continuous graph of their shared endpoint. -/
  adjacent_tiles_intersect_in_endpointGraph : ∀ i : Fin subdivisionCount,
    projectionFiberSubdivisionTile base lower upper i.castSucc ∩
      projectionFiberSubdivisionTile base lower upper i.succ =
    (fun y : Fin n → ℝ =>
      projectionFiberSubdivisionEndpointGraphPoint (m := subdivisionCount) lower upper
        i.succ.castSucc y) '' base
  /-- The shared seam projects onto the full lower-dimensional base. -/
  adjacent_seam_projects : ∀ i : Fin subdivisionCount,
    forgetLastCoordinate n ''
      (projectionFiberSubdivisionTile base lower upper i.castSucc ∩
        projectionFiberSubdivisionTile base lower upper i.succ) = base
  /-- Each shared endpoint graph is compact when the base is compact. -/
  adjacent_seams_compact : ∀ i : Fin subdivisionCount,
    IsCompact ((fun y : Fin n → ℝ =>
      projectionFiberSubdivisionEndpointGraphPoint (m := subdivisionCount) lower upper
        i.succ.castSucc y) '' base)
  /-- The subtiles exactly cover the filled band. -/
  tiles_cover :
    projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)) =
      ⋃ i : Fin (subdivisionCount + 1),
        projectionFiberSubdivisionTile base lower upper i
  /-- Compactness of every subtile, for later extraction of finite local chart covers. -/
  tile_compact : ∀ i : Fin (subdivisionCount + 1),
    IsCompact (projectionFiberSubdivisionTile base lower upper i)
  /-- Every subtile retains the full projection of its parent tile. -/
  tile_projects : ∀ i : Fin (subdivisionCount + 1),
    forgetLastCoordinate n '' projectionFiberSubdivisionTile base lower upper i = base
  /-- Uniform upper bound on the last-coordinate width of every subtile. -/
  fiber_width_le : ∀ (i : Fin (subdivisionCount + 1)) (y : Fin n → ℝ), y ∈ base →
    projectionFiberSubdivisionEndpoint lower upper i.succ y -
      projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ epsilon

/-- The actual center chosen by the compact tiling lies in the interior of its strip above an
interior projected basepoint whenever the fiber has positive height. -/
theorem CompactProjectionFiberTiling.tile_center_mem_interior
    {n : ℕ} {base : Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (tiling : CompactProjectionFiberTiling base lower upper epsilon)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (i : Fin (tiling.subdivisionCount + 1)) {y : Fin n → ℝ}
    (hy : y ∈ interior base) :
    Fin.snoc y (tiling.tile_center i y) ∈
      interior (projectionFiberSubdivisionTile base lower upper i) := by
  rw [tiling.tile_center_eq_midpoint]
  exact projectionFiberSubdivisionCenter_mem_interior_tile base lower upper
    hlower hupper horderStrict i y hy

/-- A compact tiling's midpoint representative cannot belong to a different closed strip over
the same projected point when the parent fiber has positive height. -/
theorem CompactProjectionFiberTiling.tile_center_not_mem_otherTile
    {n : ℕ} {base : Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (tiling : CompactProjectionFiberTiling base lower upper epsilon)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (i j : Fin (tiling.subdivisionCount + 1)) (hij : i ≠ j)
    {y : Fin n → ℝ} (hy : y ∈ base) :
    Fin.snoc y (tiling.tile_center i y) ∉
      projectionFiberSubdivisionTile base lower upper j := by
  rw [tiling.tile_center_eq_midpoint]
  exact projectionFiberSubdivisionCenter_not_mem_otherTile base lower upper
    horderStrict i j hij hy

/-- Restricting adjacent strips to an existing face patch preserves the exact endpoint-graph
overlap. This is the seam compatibility needed when the lower-dimensional face is cut by the
one-bit refinement. -/
theorem CompactProjectionFiberTiling.restricted_adjacent_intersection_eq_seam
    {n : ℕ} {base : Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (tiling : CompactProjectionFiberTiling base lower upper epsilon)
    (facePatch : Set (Fin (n + 1) → ℝ)) (i : Fin tiling.subdivisionCount) :
    (facePatch ∩ projectionFiberSubdivisionTile base lower upper i.castSucc) ∩
        (facePatch ∩ projectionFiberSubdivisionTile base lower upper i.succ) =
      facePatch ∩ (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y) '' base := by
  ext x
  have htiles := tiling.adjacent_tiles_intersect_in_endpointGraph i
  have htilesAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) htiles
  simp only [Set.mem_inter_iff] at htilesAt ⊢
  tauto

/-- The projection of a restricted shared seam consists exactly of the old face's projected
basepoints whose endpoint lift belongs to that face. This records the lower-dimensional incidence
without incorrectly claiming that a face-restricted seam projects onto the whole parent base. -/
theorem CompactProjectionFiberTiling.forget_restricted_seam_eq_endpoint_preimage
    {n : ℕ} {base : Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (tiling : CompactProjectionFiberTiling base lower upper epsilon)
    (facePatch : Set (Fin (n + 1) → ℝ)) (i : Fin tiling.subdivisionCount) :
    forgetLastCoordinate n ''
        (facePatch ∩ (fun y : Fin n → ℝ =>
          projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y) '' base) =
      {y | y ∈ base ∧ projectionFiberSubdivisionEndpointGraphPoint
        lower upper i.succ.castSucc y ∈ facePatch} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxface, hxgraph⟩, rfl⟩
    rcases hxgraph with ⟨z, hz, rfl⟩
    have hproj : forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc z) = z := by
      simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]
    rw [hproj]
    exact ⟨hz, hxface⟩
  · intro hy
    refine ⟨projectionFiberSubdivisionEndpointGraphPoint lower upper i.succ.castSucc y,
      ⟨hy.2, ?_⟩, ?_⟩
    · exact ⟨y, hy.1, rfl⟩
    · simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]

/-- Compactness of the projected base supplies a uniform bound on the continuous fiber heights.
Consequently, every positive target width admits a compact finite tiling with exact coverage and
surjective tile projections. -/
noncomputable def compactProjectionFiberTiling_of_compactBase {n : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon) :
    CompactProjectionFiberTiling base lower upper epsilon := by
  classical
  have hwidthCompact : IsCompact ((fun y => upper y - lower y) '' base) :=
    hbase.image (hupper.sub hlower)
  have hwidthBdd : BddAbove ((fun y => upper y - lower y) '' base) :=
    hwidthCompact.bddAbove
  let b : ℝ := Classical.choose hwidthBdd
  have hb := Classical.choose_spec hwidthBdd
  let height := max b 0
  have hheight : 0 ≤ height := le_max_right _ _
  have hwidth : ∀ y ∈ base, upper y - lower y ≤ height := by
    intro y hy
    have hbound : upper y - lower y ≤ b :=
      hb (Set.mem_image_of_mem (fun y => upper y - lower y) hy)
    exact hbound.trans (le_max_left _ _)
  have hmExists := exists_uniform_projectionFiberSubdivision
    base lower upper hheight hwidth hepsilon
  let m : ℕ := Classical.choose hmExists
  have hm : ∀ y ∈ base, ∀ i : Fin (m + 1),
      projectionFiberSubdivisionEndpoint lower upper i.succ y -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ epsilon := by
    simpa [m] using (Classical.choose_spec hmExists)
  refine {
    subdivisionCount := m
    tile_center := fun i y => projectionFiberSubdivisionCenter lower upper i y
    tile_center_eq_midpoint := by intro i y; rfl
    tile_center_continuous := fun i =>
      continuous_projectionFiberSubdivisionCenter lower upper i hlower hupper
    tile_center_mem := by
      intro i y hy
      exact projectionFiberSubdivisionCenter_mem_tile base lower upper horder i y hy
    tile_center_graph_incidence := by
      intro i
      exact projectionFiberSubdivisionCenterGraph_incidence base lower upper
        (fun i y => projectionFiberSubdivisionCenter lower upper i y)
        (by
          intro i y hy
          exact projectionFiberSubdivisionCenter_mem_tile base lower upper horder i y hy) i
    fiber_interiors_disjoint := by
      intro i j hij
      exact disjoint_projectionFiberSubdivisionFiberInteriorTiles
        base lower upper horder i j hij
    ambient_interiors_disjoint := by
      intro i j hij
      exact disjoint_projectionFiberSubdivisionTile_ambientInteriors
        base lower upper horder i j hij
    adjacent_tiles_intersect_in_endpointGraph := by
      intro i
      exact projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph
        base lower upper horder i
    adjacent_seam_projects := by
      intro i
      exact projectionFiberSubdivisionAdjacentSeam_projects_onto_base
        base lower upper horder i
    adjacent_seams_compact := by
      intro i
      exact isCompact_projectionFiberSubdivisionAdjacentSeam
        base lower upper hbase hlower hupper i
    tiles_cover := projectionFiberBand_bounded_eq_iUnion_subdivisionTiles
      base lower upper horder
    tile_compact := fun i =>
      isCompact_projectionFiberSubdivisionTile base lower upper hbase hlower hupper horder i
    tile_projects := fun i =>
      projectionFiberSubdivisionTile_projects_onto_base base lower upper horder i
    fiber_width_le := by
      intro i y hy
      exact hm y hy i
  }

/-- A compact face patch contained in a bounded one-bit fiber band, together with the finite
compact pieces obtained by restricting the strip tiling to that patch. This is the local Case 1.2
blueprint output: the patch and all its intersections with the new tiles are retained explicitly. -/
structure CompactOneBitFiberBlueprintRefinement {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ) where
  /-- The generated compact tiling of the filled parent band. -/
  tiling : CompactProjectionFiberTiling base lower upper epsilon
  /-- The original face patch is exactly covered by its intersections with the strip tiles. -/
  facePatch_eq_iUnion_tiles :
    facePatch = ⋃ i : Fin (tiling.subdivisionCount + 1),
      facePatch ∩ projectionFiberSubdivisionTile base lower upper i
  /-- Every restricted face piece is compact, ready for finite local-chart extraction. -/
  facePatch_tile_compact : ∀ i : Fin (tiling.subdivisionCount + 1),
    IsCompact (facePatch ∩ projectionFiberSubdivisionTile base lower upper i)

/-- Construct the compact one-bit blueprint refinement from a compact projected base, continuous
bounded boundary graphs, and a compact face patch already known to lie in their filled band. The
finite covering and compactness of every restricted patch are derived from the equal strip tiling. -/
noncomputable def compactOneBitFiberBlueprintRefinement_of_compactBand {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfacePatchCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (epsilon : ℝ) (hbase : IsCompact base) (hlower : Continuous lower)
    (hupper : Continuous upper) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hepsilon : 0 < epsilon)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y))) :
    CompactOneBitFiberBlueprintRefinement facePatch base lower upper epsilon := by
  let tiling := compactProjectionFiberTiling_of_compactBase
    base lower upper epsilon hbase hlower hupper horder hepsilon
  refine ⟨tiling, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hxBand := hfaceBand hx
      rw [tiling.tiles_cover] at hxBand
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxBand
      exact Set.mem_iUnion.mpr ⟨i, ⟨hx, hi⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
  · intro i
    exact hfacePatchCompact.inter (tiling.tile_compact i)

/-- The compact restricted radial boundary family from Craciun v3, §8 Step 1 admits one shared
one-bit fiber subdivision. We use its coordinate projection as the base and the last blue-box
coordinate as a constant upper graph; every radial tile lies in this band. The shared subdivision
is the common strip structure needed before assigning and gluing lower-dimensional face data. -/
noncomputable def compactProjectiveRadialFamily_fiberRefinement {n : ℕ} {ι : Type*}
    [Fintype ι]
    (diagramTile : ι → Set (Fin (n + 1) → ℝ)) (upper : Fin (n + 1) → ℝ)
    (epsilon : ℝ)
    (hdiagramNonnegative : ∀ k x, x ∈ diagramTile k → ∀ i, 0 ≤ x i)
    (hdiagramNonzero : ∀ k x, x ∈ diagramTile k → x ≠ 0)
    (hdiagramAnchor : ∀ k x, x ∈ diagramTile k → x 0 = 1)
    (hdiagramCompact : ∀ k, IsCompact (diagramTile k))
    (hupper : ∀ i, 0 < upper i) (hepsilon : 0 < epsilon)
    (hdiagramCoversNormalizedDomain : ∀ x,
      x ∈ craciunProjectiveDomain → x 0 = 1 → (∀ i, x i ≤ upper i) → x ∈ ⋃ k, diagramTile k) :
    Σ base : Set (Fin n → ℝ),
      CompactOneBitFiberBlueprintRefinement
        (⋃ k, radialBoxDiagramTile (diagramTile k) upper
          (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain)
        base (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon := by
  let facePatch : Set (Fin (n + 1) → ℝ) :=
    ⋃ k, radialBoxDiagramTile (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain
  have hfaceCompact : IsCompact facePatch :=
    (isCompact_and_covers_projectiveRadialTiles diagramTile upper hdiagramNonnegative
      hdiagramAnchor hdiagramCompact hupper hdiagramCoversNormalizedDomain).1
  let base : Set (Fin n → ℝ) := forgetLastCoordinate n '' facePatch
  have hprojection : Continuous (forgetLastCoordinate n) :=
    (forgetLastCoordinate n).continuous_of_finiteDimensional
  have hbaseCompact : IsCompact base := by
    exact hfaceCompact.image hprojection
  have hupperPositive : 0 < upper (Fin.last n) := hupper (Fin.last n)
  have hband : facePatch ⊆ projectionFiberBand base
      (fun _ => some (0 : ℝ)) (fun _ => some (upper (Fin.last n))) := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hbox := radialBoxDiagramTile_subset_box (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper hk.1
    apply (mem_projectionFiberBand_bounded_iff base (fun _ => 0)
      (fun _ => upper (Fin.last n)) x).2
    refine ⟨⟨x, hx, rfl⟩, ?_, ?_⟩
    · exact (hbox (Fin.last n)).1
    · exact (hbox (Fin.last n)).2
  refine ⟨base, ?_⟩
  exact compactOneBitFiberBlueprintRefinement_of_compactBand facePatch hfaceCompact base
    (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon hbaseCompact continuous_const
    continuous_const (fun y hy => le_of_lt hupperPositive) hepsilon hband

/-- A finite family of lower-dimensional base tiles refined by one shared fiber subdivision. Using
one global tiling is essential: adjacent lower-dimensional patches then use identical endpoint
graphs on their overlaps, so the higher-dimensional pieces glue along the same seams. -/
structure CompactOneBitFiberPatchCover {n : ℕ} {ι : Type*} [Fintype ι]
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (baseTile : ι → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (epsilon : ℝ) where
  /-- One compact strip tiling over the union base supplies a common subdivision count and common
  endpoint graphs to every lower-dimensional patch. -/
  tiling : CompactProjectionFiberTiling base lower upper epsilon
  /-- Every lower-dimensional base tile is contained in the parent base. -/
  baseTile_subset : ∀ i, baseTile i ⊆ base
  /-- The projected base tiles have disjoint ordinary interiors. -/
  baseTile_interiors_disjoint : ∀ i j, i ≠ j →
    interior (baseTile i) ∩ interior (baseTile j) = ∅
  /-- Adjacent strips above any two projected base tiles meet on their shared endpoint graph over
  the overlap of those bases. This is the seam-compatibility invariant passed to the next
  induction stage. -/
  baseTile_adjacent_seam : ∀ i j,
    (∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y) →
    ∀ k : Fin tiling.subdivisionCount,
      (facePatch ∩ projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) ∩
          (facePatch ∩ projectionFiberSubdivisionTile (baseTile j) lower upper k.succ) =
        facePatch ∩ (fun y : Fin n → ℝ =>
          projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
            (baseTile i ∩ baseTile j)
  /-- For arbitrary strip indices, the overlap of two lifted lower-dimensional patches is exactly
  the common face patch over the intersection of their projected bases. This includes degenerate
  fibers, where even nonadjacent closed strips may meet. -/
  baseTile_strip_overlap : ∀ i j (k l : Fin (tiling.subdivisionCount + 1)),
    (facePatch ∩ projectionFiberSubdivisionTile (baseTile i) lower upper k) ∩
        (facePatch ∩ projectionFiberSubdivisionTile (baseTile j) lower upper l) =
      facePatch ∩ (projectionFiberSubdivisionTile (baseTile i ∩ baseTile j) lower upper k ∩
        projectionFiberSubdivisionTile (baseTile i ∩ baseTile j) lower upper l)
  /-- The face patch is exactly covered by its intersections with all generated strips. -/
  facePatch_eq_iUnion_tiles :
    facePatch = ⋃ p : Σ i : ι, Fin (tiling.subdivisionCount + 1),
      facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2
  /-- Every restricted face piece is compact. -/
  facePatch_tile_compact : ∀ p : Σ i : ι, Fin (tiling.subdivisionCount + 1),
    IsCompact (facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2)
  /-- All refined face patches have pairwise disjoint ordinary ambient interiors. -/
  facePatch_tile_interiors_disjoint : ∀ p q : Σ i : ι,
      Fin (tiling.subdivisionCount + 1), p ≠ q →
    interior (facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2) ∩
      interior (facePatch ∩ projectionFiberSubdivisionTile (baseTile q.1) lower upper q.2) = ∅

/-- The midpoint representatives of a refined one-bit patch project onto the interior of its
lower-dimensional base tile and lie in the ambient interior of the corresponding lifted strip.
This is the concrete tile-to-face incidence for the Case 1.2 refinement when its fiber is
nondegenerate. -/
theorem CompactOneBitFiberPatchCover.centerGraph_interior_incidence
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) :
    projectionFiberSubdivisionCenterGraph (interior (baseTile p.1))
        (fun _ y => cover.tiling.tile_center p.2 y) p.2 ⊆
        interior (projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2) ∧
      forgetLastCoordinate n ''
        projectionFiberSubdivisionCenterGraph (interior (baseTile p.1))
          (fun _ y => cover.tiling.tile_center p.2 y) p.2 = interior (baseTile p.1) := by
  constructor
  · rintro x ⟨y, hy, rfl⟩
    change Fin.snoc y (cover.tiling.tile_center p.2 y) ∈
      interior (projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2)
    rw [cover.tiling.tile_center_eq_midpoint]
    exact projectionFiberSubdivisionCenter_mem_interior_tile (baseTile p.1) lower upper
      hlower hupper (fun y hy => horderStrict y (cover.baseTile_subset p.1 hy)) p.2 y hy
  · ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, hproj⟩
      have hproj' : forgetLastCoordinate n (Fin.snoc z (cover.tiling.tile_center p.2 z)) = z := by
        simp [forgetLastCoordinate]
      rw [hproj'] at hproj
      simpa [hproj] using hz
    · intro hy
      refine ⟨Fin.snoc y (cover.tiling.tile_center p.2 y), ?_, ?_⟩
      · exact ⟨y, hy, rfl⟩
      · simp [forgetLastCoordinate]

/-- When the Case 1.2 parent patch is the full bounded fiber band, each selected midpoint lies
in its restricted chart patch. This is the membership bridge that lets a wall label proved on the
whole patch apply at the Craciun tile basepoint. -/
theorem CompactOneBitFiberPatchCover.center_lift_mem_band_patch
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (hfaceEq : facePatch =
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)))
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    {y : Fin n → ℝ} (hy : y ∈ baseTile p.1) :
    Fin.snoc y (cover.tiling.tile_center p.2 y) ∈
      facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 := by
  have hbase : y ∈ base := cover.baseTile_subset p.1 hy
  have hcenterMem := cover.tiling.tile_center_mem p.2 y hbase
  constructor
  · have hband : Fin.snoc y (cover.tiling.tile_center p.2 y) ∈
        projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)) :=
      projectionFiberSubdivisionTile_subset_band base lower upper horder p.2 hcenterMem
    exact hfaceEq.symm ▸ hband
  · apply (mem_projectionFiberSubdivisionTile_snoc_iff
      (baseTile p.1) lower upper p.2 y (cover.tiling.tile_center p.2 y)).2
    have hcoords := (mem_projectionFiberSubdivisionTile_snoc_iff
      base lower upper p.2 y (cover.tiling.tile_center p.2 y)).mp hcenterMem
    exact ⟨hy, hcoords.2.1, hcoords.2.2⟩

/-- Craciun v3, §7.4.3, Step 2: every nonempty restricted tile has an actual basepoint on the
face patch, and its coordinate projection lies in the corresponding lower-dimensional tile. This
is the incidence datum for arbitrary restricted patches; it does not presume that the face patch
fills the parent band or that the midpoint graph lies on the face. -/
theorem CompactOneBitFiberPatchCover.exists_restricted_tile_basepoint_incidence
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    (hne : (facePatch ∩ projectionFiberSubdivisionTile
      (baseTile p.1) lower upper p.2).Nonempty) :
    ∃ x, x ∈ facePatch ∩ projectionFiberSubdivisionTile
      (baseTile p.1) lower upper p.2 ∧
      forgetLastCoordinate n x ∈ baseTile p.1 := by
  obtain ⟨x, hx⟩ := hne
  have htile := hx.2
  have hprojected : forgetLastCoordinate n x ∈ baseTile p.1 := by
    change (let y := forgetLastCoordinate n x
      y ∈ baseTile p.1 ∧ projectionFiberSubdivisionEndpoint lower upper p.2.castSucc y ≤
        x (Fin.last n) ∧ x (Fin.last n) ≤
          projectionFiberSubdivisionEndpoint lower upper p.2.succ y) at htile
    exact htile.1
  exact ⟨x, hx, hprojected⟩

/-- The midpoint representative of one strip cannot lie in any different closed strip over the
same restricted lower-dimensional base tile. The only overlaps left between those refined patches
are therefore the endpoint seams identified by the adjacent-tile compatibility theorem. -/
theorem CompactOneBitFiberPatchCover.center_lift_not_mem_other_strip
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (i : ι) (j k : Fin (cover.tiling.subdivisionCount + 1)) (hjk : j ≠ k)
    {y : Fin n → ℝ} (hy : y ∈ baseTile i) :
    Fin.snoc y (cover.tiling.tile_center j y) ∉
      projectionFiberSubdivisionTile (baseTile i) lower upper k := by
  intro hmem
  have hparent := cover.tiling.tile_center_not_mem_otherTile horderStrict j k hjk
    (cover.baseTile_subset i hy)
  exact hparent ((projectionFiberSubdivisionTile_mono (cover.baseTile_subset i)
    lower upper k) hmem)

/-- Each restricted patch in a compact one-bit cover inherits a projected scale which controls its
ambient diameter. This packages the fiber-width certificate with uniform continuity of the strip
endpoint; it is the estimate needed before assigning one fixed local wall to a refined patch. -/
theorem CompactOneBitFiberPatchCover.restrictedTile_diameter_control
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (hbaseTileCompact : ∀ i, IsCompact (baseTile i))
    (hlower : Continuous lower) (hupper : Continuous upper)
    (δ tolerance : ℝ) (htolerance : 0 < tolerance)
    (hbudget : epsilon + tolerance < δ) (hδ : 0 < δ) :
    ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∃ η : ℝ, 0 < η ∧ η < δ ∧
        ∀ x y,
          x ∈ facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 →
          y ∈ facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 →
          dist (forgetLastCoordinate n x) (forgetLastCoordinate n y) < η → dist x y < δ := by
  intro p
  obtain ⟨η, hη, hηδ, hdiam⟩ := exists_projectionFiberSubdivisionTile_modulus_of_compactBase
    (baseTile p.1) lower upper (hbaseTileCompact p.1) hlower hupper
    epsilon tolerance δ htolerance p.2
    (by
      intro z hz
      exact cover.tiling.fiber_width_le p.2 z (cover.baseTile_subset p.1 hz)) hbudget hδ
  refine ⟨η, hη, hηδ, ?_⟩
  intro x y hx hy hprojected
  exact hdiam x y hx.2 hy.2 hprojected

/-- Neighboring one-bit strips above two lower-dimensional tiles meet on the endpoint graph over
their common projected face. The shared count makes this seam canonical even when the lower tiles
were assembled independently. -/
theorem CompactOneBitFiberPatchCover.adjacent_base_tiles_share_seam
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (i j : ι) (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    (facePatch ∩ projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) ∩
        (facePatch ∩ projectionFiberSubdivisionTile (baseTile j) lower upper k.succ) =
      facePatch ∩ (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
          (baseTile i ∩ baseTile j) := by
  exact cover.baseTile_adjacent_seam i j horder k

/-- The shared endpoint seam of two neighboring restricted patches is compact. This packages
the geometric overlap from Craciun v3, §7.4.3 with the compact tile certificates, so a wall
margin on both incident tiles can be made uniform on their common seam before the pieces are
glued. -/
theorem CompactOneBitFiberPatchCover.adjacent_base_tiles_shared_seam_compact
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    IsCompact (facePatch ∩ (fun y : Fin n → ℝ =>
      projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
        (baseTile i ∩ baseTile j)) := by
  rw [← cover.adjacent_base_tiles_share_seam i j horder k]
  exact (cover.facePatch_tile_compact ⟨i, k.castSucc⟩).inter
    (cover.facePatch_tile_compact ⟨j, k.succ⟩)

/-- Lift a finite compact cover of a projected base with pairwise disjoint interiors to a finite
cover of a compact face patch in a bounded fiber band. A single subdivision over the full base
guarantees exact coverage, compactness, pairwise ambient-interior disjointness, and aligned seams. -/
noncomputable def compactOneBitFiberPatchCover_of_compactBand {n : ℕ} {ι : Type*}
    [Fintype ι] (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (baseTile : ι → Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hbaseCover : base = ⋃ i, baseTile i)
    (hbaseTileCompact : ∀ i, IsCompact (baseTile i))
    (hbaseTileInteriorsDisjoint : ∀ i j, i ≠ j →
      interior (baseTile i) ∩ interior (baseTile j) = ∅)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hepsilon : 0 < epsilon)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y))) :
    CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon := by
  classical
  have hbaseCompact : IsCompact base := by
    rw [hbaseCover]
    exact isCompact_iUnion hbaseTileCompact
  let htileBase : ∀ i, baseTile i ⊆ base := by
    intro i y hy
    rw [hbaseCover]
    exact Set.mem_iUnion.mpr ⟨i, hy⟩
  let tiling := compactProjectionFiberTiling_of_compactBase
    base lower upper epsilon hbaseCompact hlower hupper horder hepsilon
  refine ⟨tiling, htileBase, hbaseTileInteriorsDisjoint, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j horderIJ k
    ext x
    have htiles := projectionFiberSubdivisionAdjacentTiles_intersection_eq_graph_over_base_intersection
      (baseTile i) (baseTile j) lower upper horderIJ k
    have htilesAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) htiles
    simp only [Set.mem_inter_iff] at htilesAt ⊢
    tauto
  · intro i j k l
    ext x
    have htiles := projectionFiberSubdivisionTiles_intersection_eq_over_base_intersection
      (baseTile i) (baseTile j) lower upper k l
    have htilesAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) htiles
    simp only [Set.mem_inter_iff] at htilesAt ⊢
    tauto
  · ext x
    constructor
    · intro hx
      have hxBand := hfaceBand hx
      obtain ⟨hybase, hlow, hhigh⟩ :=
        (mem_projectionFiberBand_bounded_iff base lower upper x).mp hxBand
      rw [hbaseCover] at hybase
      obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hybase
      have hxLocal : x ∈ projectionFiberBand (baseTile i)
          (fun y => some (lower y)) (fun y => some (upper y)) := by
        apply (mem_projectionFiberBand_bounded_iff (baseTile i) lower upper x).2
        exact ⟨hy, hlow, hhigh⟩
      rw [projectionFiberBand_bounded_eq_iUnion_subdivisionTiles
        (m := tiling.subdivisionCount) (baseTile i) lower upper
        (fun y hy => horder y (htileBase i hy))] at hxLocal
      obtain ⟨j, htile⟩ := Set.mem_iUnion.mp hxLocal
      exact Set.mem_iUnion.mpr ⟨⟨i, j⟩, ⟨hx, htile⟩⟩
    · intro hx
      obtain ⟨p, hpatch, _⟩ := Set.mem_iUnion.mp hx
      exact hpatch
  · intro p
    exact hfaceCompact.inter (isCompact_projectionFiberSubdivisionTile
      (baseTile p.1) lower upper (hbaseTileCompact p.1) hlower hupper
      (fun y hy => horder y (htileBase p.1 hy)) p.2)
  · intro p q hpq
    rcases p with ⟨i, k⟩
    rcases q with ⟨j, ℓ⟩
    have hpatch_i :
        interior (facePatch ∩ projectionFiberSubdivisionTile (baseTile i) lower upper k) ⊆
          interior (projectionFiberSubdivisionTile (baseTile i) lower upper k) :=
      interior_mono Set.inter_subset_right
    have hpatch_j :
        interior (facePatch ∩ projectionFiberSubdivisionTile (baseTile j) lower upper ℓ) ⊆
          interior (projectionFiberSubdivisionTile (baseTile j) lower upper ℓ) :=
      interior_mono Set.inter_subset_right
    have htiles :
        interior (projectionFiberSubdivisionTile (baseTile i) lower upper k) ∩
          interior (projectionFiberSubdivisionTile (baseTile j) lower upper ℓ) = ∅ := by
      by_cases hij : i = j
      · subst j
        have hkl : k ≠ ℓ := by
          intro hkl
          apply hpq
          cases hkl
          rfl
        exact disjoint_projectionFiberSubdivisionTile_ambientInteriors
          (baseTile i) lower upper (fun y hy => horder y (htileBase i hy)) k ℓ hkl
      · exact disjoint_projectionFiberSubdivisionTile_ambientInteriors_of_disjoint_baseInteriors
          (baseTile i) (baseTile j) lower upper
          (fun y hy => horder y (htileBase i hy))
          (fun y hy => horder y (htileBase j hy)) k ℓ
          (hbaseTileInteriorsDisjoint i j hij)
    ext x
    constructor
    · intro hx
      have htilemem : x ∈
          interior (projectionFiberSubdivisionTile (baseTile i) lower upper k) ∩
            interior (projectionFiberSubdivisionTile (baseTile j) lower upper ℓ) :=
        ⟨hpatch_i hx.1, hpatch_j hx.2⟩
      rw [htiles] at htilemem
      simpa using htilemem
    · simp

/-- Consume the common §7.3 scale and the lifted Case 1.1 graph sections to construct compact
Case 1.2 bands for a finite directed family of one-bit boundary pairs. Each band expands outward
by the selected common tube radius, so it contains the restricted radius-tubes around both
inherited boundary graphs, not only their center sections. The common projected base is tiled by
intersections of the two inherited base covers, and the returned `CompactOneBitFiberPatchCover`
retains compactness, exact coverage, pairwise interior disjointness, and seam identities. -/
theorem CompactZeroBitFiberPatchCover.exists_common_scale_and_oneBit_fills
    {n : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]
    (face : ι → Set (Fin (n + 1) → ℝ))
    (base : ι → Set (Fin n → ℝ))
    (tiles : ι → τ → Set (Fin n → ℝ))
    (margin faceRadius : ι → ℝ)
    (cover : ∀ i, CompactZeroBitFiberPatchCover (face i) (base i) (tiles i)
      (margin i) (faceRadius i))
    (neighborhood : ι → ι → Set (Fin (n + 1) → ℝ))
    (hOpen : ∀ i j, i ≠ j → IsOpen (neighborhood i j))
    (hFace : ∀ i j, i ≠ j → face i ∩ face j ⊆ neighborhood i j)
    (oneBitBoundary : ι → ι → Prop)
    (hOneBitDifferent : ∀ i j, oneBitBoundary i j → i ≠ j)
    (hcenterOrder : ∀ i j, oneBitBoundary i j → ∀ y ∈ base i ∩ base j,
      (cover i).center y ≤ (cover j).center y)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ extension : ι → C(Fin n → ℝ, ℝ),
      (∀ i y, y ∈ base i → extension i y = (cover i).center y) ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
        (∀ i j, i ≠ j →
          zeroBitPreBlueprintNeighborhood (face i) (base i)
              (fun p => if p = criticalFacetBinaryWord n then radius else 0)
              (criticalFacetBinaryWord n) ∩
            zeroBitPreBlueprintNeighborhood (face j) (base j)
              (fun p => if p = criticalFacetBinaryWord n then radius else 0)
              (criticalFacetBinaryWord n) ⊆ neighborhood i j) ∧
        (∀ i j, oneBitBoundary i j →
          ∃ refinement : CompactOneBitFiberPatchCover
              (projectionFiberBand (base i ∩ base j)
                (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)))
              (base i ∩ base j)
              (fun p : τ × τ => tiles i p.1 ∩ tiles j p.2)
              (fun y => extension i y - radius) (fun y => extension j y + radius) radius,
            face i ∩ {x | forgetLastCoordinate n x ∈ base j} ⊆
              projectionFiberBand (base i ∩ base j)
                (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
            face j ∩ {x | forgetLastCoordinate n x ∈ base i} ⊆
              projectionFiberBand (base i ∩ base j)
                (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
            projectionFiberTube (base i ∩ base j) (extension i) radius ⊆
              projectionFiberBand (base i ∩ base j)
                (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
            projectionFiberTube (base i ∩ base j) (extension j) radius ⊆
              projectionFiberBand (base i ∩ base j)
                (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius))) := by
  classical
  let extension : ι → C(Fin n → ℝ, ℝ) := fun i =>
    Classical.choose (cover i).exists_continuous_center_extension
  have hextension : ∀ i y, y ∈ base i → extension i y = (cover i).center y := by
    intro i y hy
    exact Classical.choose_spec (cover i).exists_continuous_center_extension y hy
  obtain ⟨radius, hradius, hcapRadius, hscale⟩ :=
    CompactZeroBitFiberPatchCover.exists_common_criticalFacet_scale
      face base tiles margin faceRadius cover neighborhood hOpen hFace cap hcap
  refine ⟨extension, hextension, radius, hradius, hcapRadius, hscale, ?_⟩
  intro i j hboundary
  have hij := hOneBitDifferent i j hboundary
  let basePair := base i ∩ base j
  let lower : (Fin n → ℝ) → ℝ := fun y => extension i y - radius
  let upper : (Fin n → ℝ) → ℝ := fun y => extension j y + radius
  let band := projectionFiberBand basePair (fun y => some (lower y))
    (fun y => some (upper y))
  have hbasePair : IsCompact basePair :=
    (cover i).base_isCompact.inter (cover j).base_isCompact
  have hcenterOrderExt : ∀ y ∈ basePair, extension i y ≤ extension j y := by
    intro y hy
    rw [hextension i y hy.1, hextension j y hy.2]
    exact hcenterOrder i j hboundary y hy
  have horder : ∀ y ∈ basePair, lower y ≤ upper y := by
    intro y hy
    change extension i y - radius ≤ extension j y + radius
    have hcenter := hcenterOrderExt y hy
    linarith [hradius.le]
  have hlowerContinuous : Continuous lower := by
    change Continuous (fun y => extension i y - radius)
    exact (extension i).continuous.sub continuous_const
  have hupperContinuous : Continuous upper := by
    change Continuous (fun y => extension j y + radius)
    exact (extension j).continuous.add continuous_const
  have hbandCompact : IsCompact band :=
    isCompact_projectionFiberBand_bounded basePair lower upper hbasePair
      hlowerContinuous hupperContinuous horder
  let baseTile : τ × τ → Set (Fin n → ℝ) := fun p => tiles i p.1 ∩ tiles j p.2
  have hbaseCover : basePair = ⋃ p : τ × τ, baseTile p := by
    change base i ∩ base j = ⋃ p : τ × τ, tiles i p.1 ∩ tiles j p.2
    rw [(cover i).baseTile_cover, (cover j).baseTile_cover]
    ext y
    simp [Set.mem_iUnion, and_assoc, and_left_comm, and_comm]
  have hbaseTileCompact : ∀ p, IsCompact (baseTile p) := by
    intro p
    have hleftTile : IsCompact (tiles i p.1) := by
      rw [← (cover i).tile_tube_projects p.1]
      exact (cover i).tile_tube_compact p.1 |>.image
        (forgetLastCoordinate n).continuous_of_finiteDimensional
    have hrightTile : IsCompact (tiles j p.2) := by
      rw [← (cover j).tile_tube_projects p.2]
      exact (cover j).tile_tube_compact p.2 |>.image
        (forgetLastCoordinate n).continuous_of_finiteDimensional
    exact hleftTile.inter hrightTile
  have hbaseTileInteriorsDisjoint : ∀ p q, p ≠ q →
      interior (baseTile p) ∩ interior (baseTile q) = ∅ := by
    intro p q hpq
    by_cases hfirst : p.1 = q.1
    · have hsecond : p.2 ≠ q.2 := by
        intro hsecond
        apply hpq
        exact Prod.ext hfirst hsecond
      have hdisjoint := (cover j).baseTile_interiors_disjoint p.2 q.2 hsecond
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyBase : y ∈ interior (tiles j p.2) ∩ interior (tiles j q.2) :=
        ⟨interior_mono Set.inter_subset_right hy.1,
          interior_mono Set.inter_subset_right hy.2⟩
      rw [hdisjoint] at hyBase
      exact hyBase
    · have hdisjoint := (cover i).baseTile_interiors_disjoint p.1 q.1 hfirst
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyBase : y ∈ interior (tiles i p.1) ∩ interior (tiles i q.1) :=
        ⟨interior_mono Set.inter_subset_left hy.1,
          interior_mono Set.inter_subset_left hy.2⟩
      rw [hdisjoint] at hyBase
      exact hyBase
  let refinement := compactOneBitFiberPatchCover_of_compactBand
    band hbandCompact basePair baseTile lower upper radius hbaseCover hbaseTileCompact
    hbaseTileInteriorsDisjoint hlowerContinuous hupperContinuous horder
    hradius Set.Subset.rfl
  have hleft : face i ∩ {x | forgetLastCoordinate n x ∈ base j} ⊆ band := by
    intro x hx
    let y := forgetLastCoordinate n x
    have hyi : y ∈ base i := by
      exact (mem_projectionFiberTube_iff (base i) (cover i).center (faceRadius i) x).mp
        ((cover i).facePatch_subset_tube hx.1) |>.1
    have hyj : y ∈ base j := hx.2
    have hcenterEq : extension i y = x (Fin.last n) := by
      calc
        extension i y = (cover i).center y := hextension i y hyi
        _ = x (Fin.last n) := by
          simpa [y] using (cover i).center_graph_on_face x hx.1
    have hcenterOrderAt := hcenterOrderExt y ⟨hyi, hyj⟩
    apply (mem_projectionFiberBand_bounded_iff basePair lower upper x).2
    refine ⟨⟨hyi, hyj⟩, ?_, ?_⟩
    · change extension i y - radius ≤ x (Fin.last n)
      rw [hcenterEq]
      linarith [hradius.le]
    · change x (Fin.last n) ≤ extension j y + radius
      rw [← hcenterEq]
      linarith
  have hright : face j ∩ {x | forgetLastCoordinate n x ∈ base i} ⊆ band := by
    intro x hx
    let y := forgetLastCoordinate n x
    have hyi : y ∈ base i := hx.2
    have hyj : y ∈ base j := by
      exact (mem_projectionFiberTube_iff (base j) (cover j).center (faceRadius j) x).mp
        ((cover j).facePatch_subset_tube hx.1) |>.1
    have hcenterEq : extension j y = x (Fin.last n) := by
      calc
        extension j y = (cover j).center y := hextension j y hyj
        _ = x (Fin.last n) := by
          simpa [y] using (cover j).center_graph_on_face x hx.1
    have hcenterOrderAt := hcenterOrderExt y ⟨hyi, hyj⟩
    apply (mem_projectionFiberBand_bounded_iff basePair lower upper x).2
    refine ⟨⟨hyi, hyj⟩, ?_, ?_⟩
    · change extension i y - radius ≤ x (Fin.last n)
      rw [← hcenterEq]
      linarith
    · change x (Fin.last n) ≤ extension j y + radius
      rw [hcenterEq]
      linarith [hradius.le]
  have hleftTube : projectionFiberTube basePair (extension i) radius ⊆ band := by
    intro x hx
    obtain ⟨hy, hwidth⟩ := (mem_projectionFiberTube_iff basePair (extension i) radius x).mp hx
    let y := forgetLastCoordinate n x
    have hcenterOrderAt : extension i y ≤ extension j y := hcenterOrderExt y hy
    apply (mem_projectionFiberBand_bounded_iff basePair lower upper x).2
    refine ⟨hy, ?_, ?_⟩
    · change extension i y - radius ≤ x (Fin.last n)
      have hwidth' := abs_le.mp hwidth
      linarith
    · change x (Fin.last n) ≤ extension j y + radius
      have hwidth' := abs_le.mp hwidth
      linarith
  have hrightTube : projectionFiberTube basePair (extension j) radius ⊆ band := by
    intro x hx
    obtain ⟨hy, hwidth⟩ := (mem_projectionFiberTube_iff basePair (extension j) radius x).mp hx
    let y := forgetLastCoordinate n x
    have hcenterOrderAt : extension i y ≤ extension j y := hcenterOrderExt y hy
    apply (mem_projectionFiberBand_bounded_iff basePair lower upper x).2
    refine ⟨hy, ?_, ?_⟩
    · change extension i y - radius ≤ x (Fin.last n)
      have hwidth' := abs_le.mp hwidth
      linarith
    · change x (Fin.last n) ≤ extension j y + radius
      have hwidth' := abs_le.mp hwidth
      linarith
  exact ⟨refinement, hleft, hright, hleftTube, hrightTube⟩


/-- The §7.4.3 graph-level one-bit fill can be chosen below every inherited positive face scale
by the single multiplicative factor that works on all binary last-zero chains.  Consequently each
equal strip subdivision produced by the returned compact fill is also below that same fraction of
every incident face scale. -/
theorem CompactZeroBitFiberPatchCover.exists_common_scale_and_oneBit_fills_along_binary_chains
    {n : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]
    (face : ι → Set (Fin (n + 1) → ℝ))
    (base : ι → Set (Fin n → ℝ))
    (tiles : ι → τ → Set (Fin n → ℝ))
    (margin faceRadius : ι → ℝ)
    (cover : ∀ i, CompactZeroBitFiberPatchCover (face i) (base i) (tiles i)
      (margin i) (faceRadius i))
    (hfaceRadius : ∀ i, 0 < faceRadius i)
    (neighborhood : ι → ι → Set (Fin (n + 1) → ℝ))
    (hOpen : ∀ i j, i ≠ j → IsOpen (neighborhood i j))
    (hFace : ∀ i j, i ≠ j → face i ∩ face j ⊆ neighborhood i j)
    (oneBitBoundary : ι → ι → Prop)
    (hOneBitDifferent : ∀ i j, oneBitBoundary i j → i ≠ j)
    (hcenterOrder : ∀ i j, oneBitBoundary i j → ∀ y ∈ base i ∩ base j,
      (cover i).center y ≤ (cover j).center y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∃ extension : ι → C(Fin n → ℝ, ℝ),
        (∀ i y, y ∈ base i → extension i y = (cover i).center y) ∧
        ∃ radius : ℝ, 0 < radius ∧
          (∀ i, radius < ρ * faceRadius i) ∧
          (∀ i j, i ≠ j →
            zeroBitPreBlueprintNeighborhood (face i) (base i)
                (fun p => if p = criticalFacetBinaryWord n then radius else 0)
                (criticalFacetBinaryWord n) ∩
              zeroBitPreBlueprintNeighborhood (face j) (base j)
                (fun p => if p = criticalFacetBinaryWord n then radius else 0)
                (criticalFacetBinaryWord n) ⊆ neighborhood i j) ∧
          (∀ i j, oneBitBoundary i j →
            ∃ refinement : CompactOneBitFiberPatchCover
                (projectionFiberBand (base i ∩ base j)
                  (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)))
                (base i ∩ base j)
                (fun p : τ × τ => tiles i p.1 ∩ tiles j p.2)
                (fun y => extension i y - radius) (fun y => extension j y + radius) radius,
              face i ∩ {x | forgetLastCoordinate n x ∈ base j} ⊆
                projectionFiberBand (base i ∩ base j)
                  (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
              face j ∩ {x | forgetLastCoordinate n x ∈ base i} ⊆
                projectionFiberBand (base i ∩ base j)
                  (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
              projectionFiberTube (base i ∩ base j) (extension i) radius ⊆
                projectionFiberBand (base i ∩ base j)
                  (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
              projectionFiberTube (base i ∩ base j) (extension j) radius ⊆
                projectionFiberBand (base i ∩ base j)
                  (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
              ∀ (k : Fin (refinement.tiling.subdivisionCount + 1))
                (y : Fin n → ℝ),
                y ∈ base i ∩ base j →
                  projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                      ρ * faceRadius i ∧
                  projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                      ρ * faceRadius j) := by
  classical
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨ρ, hρpos, hρlt, _hordinary, _hallOnes⟩ :=
    exists_uniform_coherentBinaryWordTileScale_separation (n := n + 1) hq0 hq1
  have hfloor : ∃ scale : ℝ, 0 < scale ∧ ∀ i, scale ≤ faceRadius i := by
    by_cases hι : Nonempty ι
    · let values : Finset ℝ := Finset.univ.image faceRadius
      have hvalues : values.Nonempty := by
        obtain ⟨i⟩ := hι
        exact ⟨faceRadius i,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      let scale : ℝ := values.min' hvalues
      have hmem : scale ∈ values := by
        exact Finset.min'_mem values hvalues
      obtain ⟨i, _hi, hvalue⟩ := Finset.mem_image.mp hmem
      refine ⟨scale, ?_, ?_⟩
      · rw [← hvalue]
        exact hfaceRadius i
      · intro j
        exact Finset.min'_le values (faceRadius j)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    · exact ⟨1, by norm_num, fun i => (hι ⟨i⟩).elim⟩
  obtain ⟨scale, hscalePos, hscaleLe⟩ := hfloor
  have hcap : 0 < ρ * scale := mul_pos hρpos hscalePos
  obtain ⟨extension, hextension, radius, hradius, hradiusCap, hconstraints, hfills⟩ :=
    CompactZeroBitFiberPatchCover.exists_common_scale_and_oneBit_fills
      face base tiles margin faceRadius cover neighborhood hOpen hFace oneBitBoundary
      hOneBitDifferent hcenterOrder (ρ * scale) hcap
  refine ⟨ρ, hρpos, hρlt, extension, hextension, radius, hradius, ?_, hconstraints, ?_⟩
  · intro i
    calc
      radius < ρ * scale := hradiusCap
      _ ≤ ρ * faceRadius i := mul_le_mul_of_nonneg_left (hscaleLe i) hρpos.le
  · intro i j hboundary
    obtain ⟨refinement, hleft, hright, hleftTube, hrightTube⟩ := hfills i j hboundary
    refine ⟨refinement, hleft, hright, hleftTube, hrightTube, ?_⟩
    intro k y hy
    constructor
    · calc
        projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
            projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
              radius := refinement.tiling.fiber_width_le k y hy
        _ < ρ * faceRadius i := by
          calc
            radius < ρ * scale := hradiusCap
            _ ≤ ρ * faceRadius i :=
              mul_le_mul_of_nonneg_left (hscaleLe i) hρpos.le
    · calc
        projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
            projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
              radius := refinement.tiling.fiber_width_le k y hy
        _ < ρ * faceRadius j := by
          calc
            radius < ρ * scale := hradiusCap
            _ ≤ ρ * faceRadius j :=
              mul_le_mul_of_nonneg_left (hscaleLe j) hρpos.le



/-- Consume the arbitrary-word common ratio in the finite Case 1.1/1.2 construction. For every
zero-ending word, the selected graph tube fits inside its full Craciun pre-blueprint; all tube
overlaps remain inside inherited face neighborhoods, and the same radius drives the compatible
Case 1.2 strip fills with the binary-chain width bound. -/
theorem CompactZeroBitFiberPatchCover.exists_common_scale_and_oneBit_fills_for_craciun_words
    {n : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]
    (face : ι → Set (Fin (n + 1) → ℝ))
    (base : ι → Set (Fin n → ℝ))
    (tiles : ι → τ → Set (Fin n → ℝ))
    (margin faceRadius : ι → ℝ)
    (cover : ∀ i, CompactZeroBitFiberPatchCover (face i) (base i) (tiles i)
      (margin i) (faceRadius i))
    (hfaceRadius : ∀ i, 0 < faceRadius i)
    (word : ι → List Bool)
    (hwordLength : ∀ i, (word i).length ≤ n + 1)
    (hwordLast : ∀ i, (word i).getLast? = some false)
    (neighborhood : ι → ι → Set (Fin (n + 1) → ℝ))
    (hOpen : ∀ i j, i ≠ j → IsOpen (neighborhood i j))
    (hFace : ∀ i j, i ≠ j → face i ∩ face j ⊆ neighborhood i j)
    (oneBitBoundary : ι → ι → Prop)
    (hOneBitDifferent : ∀ i j, oneBitBoundary i j → i ≠ j)
    (hcenterOrder : ∀ i j, oneBitBoundary i j → ∀ y ∈ base i ∩ base j,
      (cover i).center y ≤ (cover j).center y)
    (oneBitWord : {p : ι × ι // oneBitBoundary p.1 p.2} → List Bool)
    (hOneBitWordLength : ∀ p, (oneBitWord p).length ≤ n + 1)
    (hOneBitWordLast : ∀ p, (oneBitWord p).getLast? = some true) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        ∃ extension : ι → C(Fin n → ℝ, ℝ),
          (∀ i y, y ∈ base i → extension i y = (cover i).center y) ∧
          ∃ radius : ℝ, 0 < radius ∧
            (∀ i, radius < ρ * faceRadius i) ∧
            (∀ i, radius < craciunBinaryWordEpsilon (n + 1) q (word i)) ∧
            (∀ p, radius < coherentBinaryWordTileScale (n + 1) q (oneBitWord p)
              (hOneBitWordLength p)) ∧
            (∀ i,
              projectionFiberTube (base i) (extension i) radius ⊆
                zeroBitPreBlueprintNeighborhood (face i) (base i)
                  (craciunBinaryWordEpsilon (n + 1) q) (word i)) ∧
            (∀ i j, i ≠ j →
              zeroBitPreBlueprintNeighborhood (face i) (base i)
                  (craciunBinaryWordEpsilon (n + 1) q) (word i) ∩
                zeroBitPreBlueprintNeighborhood (face j) (base j)
                  (craciunBinaryWordEpsilon (n + 1) q) (word j) ⊆ neighborhood i j) ∧
            (∀ i j, i ≠ j →
              projectionFiberTube (base i) (extension i) radius ∩
                projectionFiberTube (base j) (extension j) radius ⊆ neighborhood i j) ∧
            (∀ i j (hboundary : oneBitBoundary i j),
              ∃ refinement : CompactOneBitFiberPatchCover
                  (projectionFiberBand (base i ∩ base j)
                    (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)))
                  (base i ∩ base j)
                  (fun p : τ × τ => tiles i p.1 ∩ tiles j p.2)
                  (fun y => extension i y - radius) (fun y => extension j y + radius) radius,
                face i ∩ {x | forgetLastCoordinate n x ∈ base j} ⊆
                  projectionFiberBand (base i ∩ base j)
                    (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
                face j ∩ {x | forgetLastCoordinate n x ∈ base i} ⊆
                  projectionFiberBand (base i ∩ base j)
                    (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
                projectionFiberTube (base i ∩ base j) (extension i) radius ⊆
                  projectionFiberBand (base i ∩ base j)
                    (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
                projectionFiberTube (base i ∩ base j) (extension j) radius ⊆
                  projectionFiberBand (base i ∩ base j)
                    (fun y => some (extension i y - radius)) (fun y => some (extension j y + radius)) ∧
                ∀ (k : Fin (refinement.tiling.subdivisionCount + 1))
                  (y : Fin n → ℝ),
                  y ∈ base i ∩ base j →
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                        ρ * faceRadius i ∧
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                        ρ * faceRadius j ∧
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                        craciunBinaryWordEpsilon (n + 1) q (word i) ∧
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                        craciunBinaryWordEpsilon (n + 1) q (word j) ∧
                    projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y <
                        coherentBinaryWordTileScale (n + 1) q
                          (oneBitWord ⟨(i, j), hboundary⟩)
                          (hOneBitWordLength ⟨(i, j), hboundary⟩)) := by
  classical
  have hqCap : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨q, hq, hqone, _hqcap, hpreOverlap⟩ :=
    CompactZeroBitFiberPatchCover.exists_common_craciunRatio_scale
      face base tiles margin faceRadius cover word neighborhood hOpen hFace
      (1 / 2) hqCap
  have hwordWidth : ∀ i, 0 < craciunBinaryWordEpsilon (n + 1) q (word i) := by
    intro i
    exact craciunBinaryWordEpsilon_pos_of_getLast_false hq (word i)
      (hwordLength i) (hwordLast i)
  have htildeWidth : ∀ p, 0 < coherentBinaryWordTileScale (n + 1) q
      (oneBitWord p) (hOneBitWordLength p) := by
    intro p
    exact coherentBinaryWordTileScale_pos_of_getLast_true hq hqone
      (oneBitWord p) (hOneBitWordLength p) (hOneBitWordLast p)
  have htildeFloor : ∃ floor : ℝ, 0 < floor ∧
      ∀ p, floor ≤ coherentBinaryWordTileScale (n + 1) q
        (oneBitWord p) (hOneBitWordLength p) := by
    by_cases hpairs : Nonempty {p : ι × ι // oneBitBoundary p.1 p.2}
    · let widths : Finset ℝ := Finset.univ.image
        (fun p : {p : ι × ι // oneBitBoundary p.1 p.2} =>
          coherentBinaryWordTileScale (n + 1) q (oneBitWord p) (hOneBitWordLength p))
      have hwidths : widths.Nonempty := by
        obtain ⟨p⟩ := hpairs
        exact ⟨coherentBinaryWordTileScale (n + 1) q (oneBitWord p)
            (hOneBitWordLength p),
          Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
      let floor := widths.min' hwidths
      have hfloorMem : floor ∈ widths := Finset.min'_mem widths hwidths
      obtain ⟨p, _, hfloorEq⟩ := Finset.mem_image.mp hfloorMem
      refine ⟨floor, ?_, ?_⟩
      · rw [← hfloorEq]
        exact htildeWidth p
      · intro p
        exact Finset.min'_le widths
          (coherentBinaryWordTileScale (n + 1) q (oneBitWord p)
            (hOneBitWordLength p))
          (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    · exact ⟨1, by norm_num, fun p => (hpairs ⟨p⟩).elim⟩
  obtain ⟨tildeFloor, htildeFloorPos, htildeFloorLe⟩ := htildeFloor
  have hprofileFloor : ∃ floor : ℝ, 0 < floor ∧
      ∀ i, floor ≤ craciunBinaryWordEpsilon (n + 1) q (word i) := by
    by_cases hι : Nonempty ι
    · let widths : Finset ℝ := Finset.univ.image
        (fun i => craciunBinaryWordEpsilon (n + 1) q (word i))
      have hwidths : widths.Nonempty := by
        obtain ⟨i⟩ := hι
        exact ⟨craciunBinaryWordEpsilon (n + 1) q (word i),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      let floor := widths.min' hwidths
      have hfloorMem : floor ∈ widths := Finset.min'_mem widths hwidths
      obtain ⟨i₀, _, hfloorEq⟩ := Finset.mem_image.mp hfloorMem
      refine ⟨floor, ?_, ?_⟩
      · rw [← hfloorEq]
        exact hwordWidth i₀
      · intro i
        exact Finset.min'_le widths
          (craciunBinaryWordEpsilon (n + 1) q (word i))
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact ⟨1, by norm_num, fun i => (hι ⟨i⟩).elim⟩
  obtain ⟨profileFloor, hprofileFloorPos, hprofileFloorLe⟩ := hprofileFloor
  obtain ⟨ρ, hρ, hρone, _hordinary, _hallOnes⟩ :=
    exists_uniform_coherentBinaryWordTileScale_separation (n := n + 1) hq hqone
  have hfaceFloor : ∃ scale : ℝ, 0 < scale ∧ ∀ i, scale ≤ faceRadius i := by
    by_cases hι : Nonempty ι
    · let values : Finset ℝ := Finset.univ.image faceRadius
      have hvalues : values.Nonempty := by
        obtain ⟨i⟩ := hι
        exact ⟨faceRadius i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      let scale := values.min' hvalues
      have hscaleMem : scale ∈ values := Finset.min'_mem values hvalues
      obtain ⟨i₀, _, hscaleEq⟩ := Finset.mem_image.mp hscaleMem
      refine ⟨scale, ?_, ?_⟩
      · rw [← hscaleEq]
        exact hfaceRadius i₀
      · intro i
        exact Finset.min'_le values (faceRadius i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact ⟨1, by norm_num, fun i => (hι ⟨i⟩).elim⟩
  obtain ⟨scale, hscalePos, hscaleLe⟩ := hfaceFloor
  let fillCap := min (min (ρ * scale) profileFloor) tildeFloor
  have hfillCap : 0 < fillCap :=
    lt_min (lt_min (mul_pos hρ hscalePos) hprofileFloorPos) htildeFloorPos
  obtain ⟨extension, hextension, radius, hradius, hradiusCap, _hcritical, hfills⟩ :=
    CompactZeroBitFiberPatchCover.exists_common_scale_and_oneBit_fills
      face base tiles margin faceRadius cover neighborhood hOpen hFace oneBitBoundary
      hOneBitDifferent hcenterOrder fillCap hfillCap
  have hradiusFace : ∀ i, radius < ρ * faceRadius i := by
    intro i
    calc
      radius < fillCap := hradiusCap
      _ ≤ min (ρ * scale) profileFloor := min_le_left _ _
      _ ≤ ρ * scale := min_le_left _ _
      _ ≤ ρ * faceRadius i := mul_le_mul_of_nonneg_left (hscaleLe i) hρ.le
  have hradiusWord : ∀ i,
      radius < craciunBinaryWordEpsilon (n + 1) q (word i) := by
    intro i
    calc
      radius < fillCap := hradiusCap
      _ ≤ min (ρ * scale) profileFloor := min_le_left _ _
      _ ≤ profileFloor := min_le_right _ _
      _ ≤ craciunBinaryWordEpsilon (n + 1) q (word i) := hprofileFloorLe i
  have hradiusTilde : ∀ p,
      radius < coherentBinaryWordTileScale (n + 1) q (oneBitWord p)
        (hOneBitWordLength p) := by
    intro p
    calc
      radius < fillCap := hradiusCap
      _ ≤ tildeFloor := min_le_right _ _
      _ ≤ coherentBinaryWordTileScale (n + 1) q (oneBitWord p)
          (hOneBitWordLength p) := htildeFloorLe p
  have htube : ∀ i,
      projectionFiberTube (base i) (extension i) radius ⊆
        zeroBitPreBlueprintNeighborhood (face i) (base i)
          (craciunBinaryWordEpsilon (n + 1) q) (word i) := by
    intro i
    have hlastWidth : radius ≤ craciunBinaryWordEpsilon (n + 1) q
        ((word i).take (n + 1)) := by
      rw [List.take_of_length_le (hwordLength i)]
      exact (hradiusWord i).le
    exact projectionFiberTube_subset_zeroBitPreBlueprintNeighborhood
      (face i) (base i) (base i) (extension i) radius
      (craciunBinaryWordEpsilon (n + 1) q) (word i)
      (fun p => craciunBinaryWordEpsilon_nonneg (n := n + 1) hq p)
      hlastWidth Set.Subset.rfl (by
        intro y hy
        rw [hextension i y hy]
        exact (cover i).center_lift_mem_face hy)
  have htubeOverlap : ∀ i j, i ≠ j →
      projectionFiberTube (base i) (extension i) radius ∩
        projectionFiberTube (base j) (extension j) radius ⊆ neighborhood i j := by
    intro i j hij
    exact (Set.inter_subset_inter (htube i) (htube j)).trans (hpreOverlap i j hij)
  refine ⟨ρ, hρ, hρone, q, hq, hqone, extension, hextension, radius, hradius,
    hradiusFace, hradiusWord, hradiusTilde, htube, hpreOverlap, htubeOverlap, ?_⟩
  intro i j hboundary
  obtain ⟨refinement, hleft, hright, hleftTube, hrightTube⟩ := hfills i j hboundary
  refine ⟨refinement, hleft, hright, hleftTube, hrightTube, ?_⟩
  intro k y hy
  constructor
  · calc
      projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
          projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
            radius := refinement.tiling.fiber_width_le k y hy
      _ < ρ * faceRadius i := hradiusFace i
  · constructor
    · calc
        projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
            projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
              radius := refinement.tiling.fiber_width_le k y hy
        _ < ρ * faceRadius j := hradiusFace j
    · constructor
      · calc
          projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
              projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
                radius := refinement.tiling.fiber_width_le k y hy
          _ < craciunBinaryWordEpsilon (n + 1) q (word i) := hradiusWord i
      · constructor
        · calc
            projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
                  radius := refinement.tiling.fiber_width_le k y hy
            _ < craciunBinaryWordEpsilon (n + 1) q (word j) := hradiusWord j
        · calc
            projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.succ y -
                projectionFiberSubdivisionEndpoint (fun y => extension i y - radius)
                          (fun y => extension j y + radius) k.castSucc y ≤
                  radius := refinement.tiling.fiber_width_le k y hy
            _ < coherentBinaryWordTileScale (n + 1) q
                (oneBitWord ⟨(i, j), hboundary⟩)
                (hOneBitWordLength ⟨(i, j), hboundary⟩) :=
              hradiusTilde ⟨(i, j), hboundary⟩

/-- Craciun v3, §8 Step 1 followed by §7.4.3 Case 1.2: clip a finite family of compact
projective radial tiles to the projective domain, project those pieces to the lower-dimensional
base, and refine the resulting bounded fiber band with one shared strip subdivision. The only
lower-dimensional blueprint datum used here is that the projected pieces cover their union and
have disjoint interiors; the higher-dimensional cover, compactness, and common-seam identities
are constructed by `compactOneBitFiberPatchCover_of_compactBand`. -/
noncomputable def compactProjectiveRadialFamily_patchCover {n : ℕ} {ι : Type*}
    [Fintype ι]
    (diagramTile : ι → Set (Fin (n + 1) → ℝ)) (upper : Fin (n + 1) → ℝ)
    (epsilon : ℝ)
    (hdiagramNonnegative : ∀ k x, x ∈ diagramTile k → ∀ i, 0 ≤ x i)
    (hdiagramNonzero : ∀ k x, x ∈ diagramTile k → x ≠ 0)
    (hdiagramAnchor : ∀ k x, x ∈ diagramTile k → x 0 = 1)
    (hdiagramCompact : ∀ k, IsCompact (diagramTile k))
    (hupper : ∀ i, 0 < upper i) (hepsilon : 0 < epsilon)
    (hdiagramCoversNormalizedDomain : ∀ x,
      x ∈ craciunProjectiveDomain → x 0 = 1 → (∀ i, x i ≤ upper i) → x ∈ ⋃ k, diagramTile k)
    (hprojectedInteriorsDisjoint : ∀ i j, i ≠ j →
      interior (forgetLastCoordinate n ''
        (radialBoxDiagramTile (diagramTile i) upper
          (hdiagramNonnegative i) (hdiagramNonzero i) hupper ∩ craciunProjectiveDomain)) ∩
      interior (forgetLastCoordinate n ''
        (radialBoxDiagramTile (diagramTile j) upper
          (hdiagramNonnegative j) (hdiagramNonzero j) hupper ∩ craciunProjectiveDomain)) = ∅) :
    CompactOneBitFiberPatchCover
      (⋃ k, radialBoxDiagramTile (diagramTile k) upper
        (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain)
      (forgetLastCoordinate n ''
        (⋃ k, radialBoxDiagramTile (diagramTile k) upper
          (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain))
      (fun k => forgetLastCoordinate n ''
        (radialBoxDiagramTile (diagramTile k) upper
          (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain))
      (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon := by
  let radialPatch : ι → Set (Fin (n + 1) → ℝ) := fun k =>
    radialBoxDiagramTile (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain
  let facePatch : Set (Fin (n + 1) → ℝ) := ⋃ k, radialPatch k
  let base : Set (Fin n → ℝ) := forgetLastCoordinate n '' facePatch
  let baseTile : ι → Set (Fin n → ℝ) := fun k => forgetLastCoordinate n '' radialPatch k
  have hbaseCover : base = ⋃ k, baseTile k := by
    change forgetLastCoordinate n '' (⋃ k, radialPatch k) = ⋃ k, forgetLastCoordinate n '' radialPatch k
    exact Set.image_iUnion
  have hbaseTileCompact : ∀ k, IsCompact (baseTile k) := by
    intro k
    change IsCompact (forgetLastCoordinate n '' radialPatch k)
    exact (isCompact_radialBoxDiagramTile_projectiveDomain (diagramTile k) upper 0
      (hdiagramNonnegative k) (hdiagramNonzero k) (hdiagramAnchor k) hupper
      (hdiagramCompact k)).image
        ((forgetLastCoordinate n).continuous_of_finiteDimensional)
  have hfaceCompact : IsCompact facePatch := by
    change IsCompact (⋃ k, radialPatch k)
    exact (isCompact_and_covers_projectiveRadialTiles diagramTile upper
      hdiagramNonnegative hdiagramAnchor hdiagramCompact hupper
      hdiagramCoversNormalizedDomain).1
  have hbaseTileInteriorsDisjoint : ∀ i j, i ≠ j →
      interior (baseTile i) ∩ interior (baseTile j) = ∅ := by
    exact hprojectedInteriorsDisjoint
  have hupperPositive : 0 < upper (Fin.last n) := hupper (Fin.last n)
  have horder : ∀ y ∈ base, (fun _ : Fin n → ℝ => 0) y ≤ upper (Fin.last n) := by
    intro y hy
    exact le_of_lt hupperPositive
  have hfaceBand : facePatch ⊆ projectionFiberBand base
      (fun _ => some (0 : ℝ)) (fun _ => some (upper (Fin.last n))) := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hbox := radialBoxDiagramTile_subset_box (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper hk.1
    apply (mem_projectionFiberBand_bounded_iff base (fun _ => 0)
      (fun _ => upper (Fin.last n)) x).2
    refine ⟨⟨x, hx, rfl⟩, ?_, ?_⟩
    · exact (hbox (Fin.last n)).1
    · exact (hbox (Fin.last n)).2
  change CompactOneBitFiberPatchCover facePatch base baseTile
    (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon
  exact compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base baseTile
    (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon hbaseCover hbaseTileCompact
    hbaseTileInteriorsDisjoint continuous_const continuous_const horder hepsilon hfaceBand

/-- A compact Euclidean base admits a finite closed refinement of arbitrarily small diameter
whose members have pairwise disjoint interiors. Start with a finite cover by small closed balls,
then assign each point to the least ball containing it, removing the interiors of earlier balls.
This is the finite small-base subdivision needed by Craciun v3's repeated face refinement. -/
structure CompactSmallBaseTiling {n : ℕ} (base : Set (Fin n → ℝ)) (eta : ℝ) where
  count : ℕ
  tile : Fin count → Set (Fin n → ℝ)
  covers : base = ⋃ i, tile i
  tile_compact : ∀ i, IsCompact (tile i)
  interiors_disjoint : ∀ i j, i ≠ j → interior (tile i) ∩ interior (tile j) = ∅
  tile_diameter_lt : ∀ i x, x ∈ tile i → ∀ y, y ∈ tile i → dist x y < eta

noncomputable def exists_compact_small_interior_disjoint_cover {n : ℕ}
    (base : Set (Fin n → ℝ)) (hbase : IsCompact base) {η : ℝ} (hη : 0 < η) :
    CompactSmallBaseTiling base η := by
  classical
  let r : ℝ := η / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let V : base → Set (Fin n → ℝ) := fun x => Metric.ball x.1 r
  have hopen : ∀ x : base, IsOpen (V x) := fun _ => Metric.isOpen_ball
  have hcover : base ⊆ ⋃ x : base, V x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr⟩
  have hfinite : ∃ centers : Finset base, base ⊆ ⋃ x ∈ centers, V x :=
    hbase.elim_finite_subcover V hopen hcover
  let centers : Finset base := Classical.choose hfinite
  have hcenters : base ⊆ ⋃ x ∈ centers, V x := Classical.choose_spec hfinite
  let I := {x : base // x ∈ centers}
  letI : Fintype I := Fintype.ofFinite I
  let m : ℕ := Fintype.card I
  let e : I ≃ Fin m := Fintype.equivFin I
  let center : Fin m → Fin n → ℝ := fun i => (e.symm i).1.1
  let smallTile : Fin m → Set (Fin n → ℝ) := fun i => base ∩ Metric.closedBall (center i) r
  let members (x : Fin n → ℝ) : Finset (Fin m) :=
    Finset.univ.filter (fun i => x ∈ smallTile i)
  let earlierInterior (i : Fin m) : Set (Fin n → ℝ) :=
    ⋃ j : Fin m, if j < i then interior (smallTile j) else ∅
  let baseTile (i : Fin m) : Set (Fin n → ℝ) :=
    smallTile i \ earlierInterior i
  have hbaseeq : base = ⋃ i, baseTile i := by
    ext x
    constructor
    · intro hx
      have hmems : (members x).Nonempty := by
        obtain ⟨p, hpcover⟩ := Set.mem_iUnion.mp (hcenters hx)
        obtain ⟨hp, hpx⟩ := Set.mem_iUnion.mp hpcover
        let i : Fin m := e ⟨p, hp⟩
        have hcenter : center i = p.1 := by simp [center, i]
        have hclosed : x ∈ Metric.closedBall (center i) r := by
          rw [Metric.mem_closedBall, hcenter]
          exact le_of_lt (by simpa [V] using hpx)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx, hclosed⟩⟩⟩
      let i := (members x).min' hmems
      have hi : i ∈ members x := Finset.min'_mem _ _
      have hsmall : x ∈ smallTile i := (Finset.mem_filter.mp hi).2
      have hnotEarlier : x ∉ earlierInterior i := by
        intro hxEarlier
        obtain ⟨j, hxEarlier⟩ := Set.mem_iUnion.mp hxEarlier
        by_cases hj : j < i
        · have hxInterior : x ∈ interior (smallTile j) := by
            simpa [earlierInterior, hj] using hxEarlier
          have hxSmall : x ∈ smallTile j := interior_subset hxInterior
          have hjmem : j ∈ members x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxSmall⟩
          have hminle : i ≤ j := Finset.min'_le _ _ hjmem
          exact (not_lt_of_ge hminle) hj
        · simp [earlierInterior, hj] at hxEarlier
      exact Set.mem_iUnion.mpr ⟨i, by
        change x ∈ smallTile i \ earlierInterior i
        exact ⟨hsmall, hnotEarlier⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1.1
  have hsmallCompact : ∀ i, IsCompact (smallTile i) := by
    intro i
    exact hbase.inter_right Metric.isClosed_closedBall
  have htileCompact : ∀ i, IsCompact (baseTile i) := by
    intro i
    have hopenEarlier : IsOpen (earlierInterior i) := by
      apply isOpen_iUnion
      intro j
      by_cases hj : j < i
      · simp [earlierInterior, hj, isOpen_interior]
      · simp [earlierInterior, hj]
    have hclosed : IsClosed
        (earlierInterior i)ᶜ :=
      hopenEarlier.isClosed_compl
    change IsCompact (smallTile i ∩ (earlierInterior i)ᶜ)
    exact (hsmallCompact i).inter_right hclosed
  have htileSubset : ∀ i, baseTile i ⊆ smallTile i := fun i => Set.diff_subset
  have hinteriorSubset : ∀ i, interior (baseTile i) ⊆ interior (smallTile i) :=
    fun i => interior_mono (htileSubset i)
  have hdisjoint : ∀ i j, i ≠ j →
      interior (baseTile i) ∩ interior (baseTile j) = ∅ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hji
    · ext x
      constructor
      · intro hx
        have hxi : x ∈ interior (smallTile i) := hinteriorSubset i hx.1
        have hxj : x ∈ baseTile j := interior_subset hx.2
        have hremove : x ∈ earlierInterior j := by
          exact Set.mem_iUnion.mpr ⟨i, by simp [earlierInterior, hij', hxi]⟩
        exact (hxj.2 hremove).elim
      · simp
    · rw [Set.inter_comm]
      ext x
      constructor
      · intro hx
        have hxj : x ∈ interior (smallTile j) := hinteriorSubset j hx.1
        have hxi : x ∈ baseTile i := interior_subset hx.2
        have hremove : x ∈ earlierInterior i := by
          exact Set.mem_iUnion.mpr ⟨j, by simp [earlierInterior, hji, hxj]⟩
        exact (hxi.2 hremove).elim
      · simp
  have hdiameter : ∀ i x, x ∈ baseTile i → ∀ y, y ∈ baseTile i → dist x y < η := by
    intro i x hx y hy
    have hxball : dist x (center i) ≤ r := (Metric.mem_closedBall.mp hx.1.2)
    have hyball : dist y (center i) ≤ r := (Metric.mem_closedBall.mp hy.1.2)
    calc
      dist x y ≤ dist x (center i) + dist (center i) y := dist_triangle x (center i) y
      _ ≤ r + r := add_le_add hxball (by simpa [dist_comm] using hyball)
      _ < η := by dsimp [r]; linarith
  exact ⟨m, baseTile, hbaseeq, htileCompact, hdisjoint, hdiameter⟩

/-- Craciun v3, §8 Step 1 and §7.4.3 Case 1.2, with the scale refinement made explicit: a
finite compact projective radial family yields a restricted one-bit cover whose projected base
tiles have diameter below any prescribed positive tolerance. The finite small-base partition is
constructed from compactness, so the local wall-chart selection can use the tile diameter directly
instead of requiring it as an external property of the lower-dimensional blueprint. -/
noncomputable def compactProjectiveRadialFamily_smallPatchCover {n : ℕ} {ι : Type*}
    [Fintype ι]
    (diagramTile : ι → Set (Fin (n + 1) → ℝ)) (upper : Fin (n + 1) → ℝ)
    (epsilon eta : ℝ)
    (hdiagramNonnegative : ∀ k x, x ∈ diagramTile k → ∀ i, 0 ≤ x i)
    (hdiagramNonzero : ∀ k x, x ∈ diagramTile k → x ≠ 0)
    (hdiagramAnchor : ∀ k x, x ∈ diagramTile k → x 0 = 1)
    (hdiagramCompact : ∀ k, IsCompact (diagramTile k))
    (hupper : ∀ i, 0 < upper i) (hepsilon : 0 < epsilon) (heta : 0 < eta)
    (hdiagramCoversNormalizedDomain : ∀ x,
      x ∈ craciunProjectiveDomain → x 0 = 1 → (∀ i, x i ≤ upper i) → x ∈ ⋃ k, diagramTile k) :
    Σ m : ℕ, Σ baseTile : Fin m → Set (Fin n → ℝ),
      {cover : CompactOneBitFiberPatchCover
        (⋃ k, radialBoxDiagramTile (diagramTile k) upper
          (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain)
        (forgetLastCoordinate n ''
          (⋃ k, radialBoxDiagramTile (diagramTile k) upper
            (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain))
        baseTile (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon //
        (∀ i a, a ∈ baseTile i → ∀ b, b ∈ baseTile i → dist a b < eta) } := by
  classical
  let facePatch : Set (Fin (n + 1) → ℝ) :=
    ⋃ k, radialBoxDiagramTile (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain
  let base : Set (Fin n → ℝ) := forgetLastCoordinate n '' facePatch
  have hfaceCompact : IsCompact facePatch := by
    exact (isCompact_and_covers_projectiveRadialTiles diagramTile upper
      hdiagramNonnegative hdiagramAnchor hdiagramCompact hupper
      hdiagramCoversNormalizedDomain).1
  have hbaseCompact : IsCompact base := by
    exact hfaceCompact.image ((forgetLastCoordinate n).continuous_of_finiteDimensional)
  obtain ⟨m, baseTile, hbaseCover, htileCompact, htileDisjoint, hsmall⟩ :=
    exists_compact_small_interior_disjoint_cover base hbaseCompact heta
  have hupperPositive : 0 < upper (Fin.last n) := hupper (Fin.last n)
  have horder : ∀ y ∈ base, (fun _ : Fin n → ℝ => 0) y ≤ upper (Fin.last n) := by
    intro y hy
    exact le_of_lt hupperPositive
  have hfaceBand : facePatch ⊆ projectionFiberBand base
      (fun _ => some (0 : ℝ)) (fun _ => some (upper (Fin.last n))) := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hbox := radialBoxDiagramTile_subset_box (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper hk.1
    apply (mem_projectionFiberBand_bounded_iff base (fun _ => 0)
      (fun _ => upper (Fin.last n)) x).2
    refine ⟨⟨x, hx, rfl⟩, ?_, ?_⟩
    · exact (hbox (Fin.last n)).1
    · exact (hbox (Fin.last n)).2
  have cover : CompactOneBitFiberPatchCover facePatch base baseTile
      (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon :=
    compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base baseTile
      (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon hbaseCover htileCompact
      htileDisjoint continuous_const continuous_const horder hepsilon hfaceBand
  exact ⟨m, baseTile, cover, hsmall⟩

/-- Refine each projected projective diagram tile into small compact pieces without losing its
parent-tile index. This preserves the lower-dimensional blueprint incidence while adding the
diameter bound needed by local chart selection (Craciun v3, §7.4.3 Case 1.2). -/
noncomputable def compactProjectiveRadialFamily_smallPatchCover_refiningDiagramTiles
    {n : ℕ} {ι : Type*} [Fintype ι]
    (diagramTile : ι → Set (Fin (n + 1) → ℝ)) (upper : Fin (n + 1) → ℝ)
    (epsilon eta : ℝ)
    (hdiagramNonnegative : ∀ k x, x ∈ diagramTile k → ∀ i, 0 ≤ x i)
    (hdiagramNonzero : ∀ k x, x ∈ diagramTile k → x ≠ 0)
    (hdiagramAnchor : ∀ k x, x ∈ diagramTile k → x 0 = 1)
    (hdiagramCompact : ∀ k, IsCompact (diagramTile k))
    (hupper : ∀ i, 0 < upper i) (hepsilon : 0 < epsilon) (heta : 0 < eta)
    (hdiagramCoversNormalizedDomain : ∀ x,
      x ∈ craciunProjectiveDomain → x 0 = 1 → (∀ i, x i ≤ upper i) → x ∈ ⋃ k, diagramTile k)
    (hprojectedInteriorsDisjoint : ∀ i j, i ≠ j →
      interior (forgetLastCoordinate n ''
        (radialBoxDiagramTile (diagramTile i) upper
          (hdiagramNonnegative i) (hdiagramNonzero i) hupper ∩ craciunProjectiveDomain)) ∩
      interior (forgetLastCoordinate n ''
        (radialBoxDiagramTile (diagramTile j) upper
          (hdiagramNonnegative j) (hdiagramNonzero j) hupper ∩ craciunProjectiveDomain)) = ∅) :
    Σ m : ℕ, Σ baseTile : ι × Fin m → Set (Fin n → ℝ),
      {cover : CompactOneBitFiberPatchCover
        (⋃ k, radialBoxDiagramTile (diagramTile k) upper
          (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain)
        (forgetLastCoordinate n ''
          (⋃ k, radialBoxDiagramTile (diagramTile k) upper
            (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain))
        baseTile (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon //
        (∀ p a, a ∈ baseTile p → ∀ b, b ∈ baseTile p → dist a b < eta) ∧
        (forgetLastCoordinate n ''
          (⋃ k, radialBoxDiagramTile (diagramTile k) upper
            (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain)) =
          ⋃ p, baseTile p ∧
        (∀ p, IsCompact (baseTile p)) ∧
        (∀ p q, p ≠ q → interior (baseTile p) ∩ interior (baseTile q) = ∅) } := by
  classical
  let radialPatch : ι → Set (Fin (n + 1) → ℝ) := fun k =>
    radialBoxDiagramTile (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper ∩ craciunProjectiveDomain
  let facePatch : Set (Fin (n + 1) → ℝ) := ⋃ k, radialPatch k
  let base : Set (Fin n → ℝ) := forgetLastCoordinate n '' facePatch
  let projectedTile : ι → Set (Fin n → ℝ) := fun k =>
    forgetLastCoordinate n '' radialPatch k
  have hfaceCompact : IsCompact facePatch := by
    change IsCompact (⋃ k, radialPatch k)
    exact (isCompact_and_covers_projectiveRadialTiles diagramTile upper
      hdiagramNonnegative hdiagramAnchor hdiagramCompact hupper
      hdiagramCoversNormalizedDomain).1
  have hbaseCompact : IsCompact base :=
    hfaceCompact.image (forgetLastCoordinate n).continuous_of_finiteDimensional
  have hprojectedCompact : ∀ k, IsCompact (projectedTile k) := by
    intro k
    change IsCompact (forgetLastCoordinate n '' radialPatch k)
    exact (isCompact_radialBoxDiagramTile_projectiveDomain (diagramTile k) upper 0
      (hdiagramNonnegative k) (hdiagramNonzero k) (hdiagramAnchor k) hupper
      (hdiagramCompact k)).image
        (forgetLastCoordinate n).continuous_of_finiteDimensional
  obtain ⟨m, smallTile, hsmallCover, hsmallCompact, hsmallDisjoint, hsmall⟩ :=
    exists_compact_small_interior_disjoint_cover base hbaseCompact heta
  let baseTile : ι × Fin m → Set (Fin n → ℝ) := fun p =>
    projectedTile p.1 ∩ smallTile p.2
  have hbaseCover : base = ⋃ p, baseTile p := by
    ext y
    constructor
    · intro hy
      have hprojectedCover : base = ⋃ k, projectedTile k := by
        change forgetLastCoordinate n '' (⋃ k, radialPatch k) =
          ⋃ k, forgetLastCoordinate n '' radialPatch k
        exact Set.image_iUnion
      rw [hprojectedCover] at hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      have hsmall : y ∈ ⋃ j, smallTile j := by
        rw [← hsmallCover]
        rw [hprojectedCover]
        exact hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsmall
      exact Set.mem_iUnion.mpr ⟨(k, j), ⟨hk, hj⟩⟩
    · intro hy
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy
      have hprojectedCover : base = ⋃ k, projectedTile k := by
        change forgetLastCoordinate n '' (⋃ k, radialPatch k) =
          ⋃ k, forgetLastCoordinate n '' radialPatch k
        exact Set.image_iUnion
      rw [hprojectedCover]
      exact Set.mem_iUnion.mpr ⟨p.1, hp.1⟩
  have hbaseTileCompact : ∀ p, IsCompact (baseTile p) := by
    intro p
    exact (hprojectedCompact p.1).inter (hsmallCompact p.2)
  have hbaseTileDisjoint : ∀ p q, p ≠ q →
      interior (baseTile p) ∩ interior (baseTile q) = ∅ := by
    intro p q hpq
    by_cases hparent : p.1 = q.1
    · have hchild : p.2 ≠ q.2 := by
        intro h
        apply hpq
        cases p
        cases q
        simp_all
      have hleft : interior (baseTile p) ⊆ interior (smallTile p.2) :=
        interior_mono Set.inter_subset_right
      have hright : interior (baseTile q) ⊆ interior (smallTile q.2) :=
        interior_mono Set.inter_subset_right
      ext x
      constructor
      · intro hx
        have hxsmall : x ∈ interior (smallTile p.2) ∩ interior (smallTile q.2) :=
          ⟨hleft hx.1, hright hx.2⟩
        rw [hsmallDisjoint p.2 q.2 hchild] at hxsmall
        exact hxsmall
      · simp
    · have hleft : interior (baseTile p) ⊆ interior (projectedTile p.1) :=
        interior_mono Set.inter_subset_left
      have hright : interior (baseTile q) ⊆ interior (projectedTile q.1) :=
        interior_mono Set.inter_subset_left
      ext x
      constructor
      · intro hx
        have hxparent : x ∈ interior (projectedTile p.1) ∩
            interior (projectedTile q.1) := ⟨hleft hx.1, hright hx.2⟩
        rw [hprojectedInteriorsDisjoint p.1 q.1 hparent] at hxparent
        exact hxparent
      · simp
  have hupperPositive : 0 < upper (Fin.last n) := hupper (Fin.last n)
  have horder : ∀ y ∈ base, (fun _ : Fin n → ℝ => 0) y ≤ upper (Fin.last n) := by
    intro y hy
    exact le_of_lt hupperPositive
  have hfaceBand : facePatch ⊆ projectionFiberBand base
      (fun _ => some (0 : ℝ)) (fun _ => some (upper (Fin.last n))) := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hbox := radialBoxDiagramTile_subset_box (diagramTile k) upper
      (hdiagramNonnegative k) (hdiagramNonzero k) hupper hk.1
    apply (mem_projectionFiberBand_bounded_iff base (fun _ => 0)
      (fun _ => upper (Fin.last n)) x).2
    refine ⟨⟨x, hx, rfl⟩, ?_, ?_⟩
    · exact (hbox (Fin.last n)).1
    · exact (hbox (Fin.last n)).2
  have cover : CompactOneBitFiberPatchCover facePatch base baseTile
      (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon :=
    compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base baseTile
      (fun _ => 0) (fun _ => upper (Fin.last n)) epsilon hbaseCover hbaseTileCompact
      hbaseTileDisjoint continuous_const continuous_const horder hepsilon hfaceBand
  have hsmallRefined : ∀ p a, a ∈ baseTile p → ∀ b, b ∈ baseTile p → dist a b < eta := by
    intro p a ha b hb
    exact hsmall p.2 a ha.2 b hb.2
  exact ⟨m, baseTile,
    ⟨cover, hsmallRefined, hbaseCover, hbaseTileCompact, hbaseTileDisjoint⟩⟩

/-- Craciun v3, §8 Step 1: restrict a compact one-bit blueprint to a closed projective domain by
intersecting every tile patch with that domain. The clipped family still covers the clipped face,
its pieces remain compact, and the common fiber subdivision preserves every seam and overlap
identity. Empty clipped tiles are retained as empty members of the same finite index family. -/
def CompactOneBitFiberPatchCover.restrict_to_closedDomain
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain) :
    CompactOneBitFiberPatchCover (facePatch ∩ domain) base baseTile lower upper epsilon := by
  refine {
    tiling := cover.tiling
    baseTile_subset := cover.baseTile_subset
    baseTile_interiors_disjoint := cover.baseTile_interiors_disjoint
    baseTile_adjacent_seam := ?_
    baseTile_strip_overlap := ?_
    facePatch_eq_iUnion_tiles := ?_
    facePatch_tile_compact := ?_
    facePatch_tile_interiors_disjoint := ?_
  }
  · intro i j horder k
    ext x
    have hseam := cover.baseTile_adjacent_seam i j horder k
    have hseamAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) hseam
    simp only [Set.mem_inter_iff] at hseamAt ⊢
    tauto
  · intro i j k l
    ext x
    have hoverlap := cover.baseTile_strip_overlap i j k l
    have hoverlapAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) hoverlap
    simp only [Set.mem_inter_iff] at hoverlapAt ⊢
    tauto
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxface, hxdomain⟩
      obtain ⟨p, hpatch⟩ := Set.mem_iUnion.mp
        ((cover.facePatch_eq_iUnion_tiles).symm ▸ hxface)
      exact ⟨p, ⟨hxface, hxdomain⟩, hpatch.2⟩
    · rintro ⟨p, ⟨hxface, hxdomain⟩, htile⟩
      exact ⟨hxface, hxdomain⟩
  · intro p
    have hcompact := (cover.facePatch_tile_compact p).inter_right hdomain
    simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hcompact
  · intro p q hpq
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hpatchPsubset : facePatch ∩ domain ∩
        projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 ⊆
        facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2 := by
      intro y hy
      exact ⟨hy.1.1, hy.2⟩
    have hpatchQsubset : facePatch ∩ domain ∩
        projectionFiberSubdivisionTile (baseTile q.1) lower upper q.2 ⊆
        facePatch ∩ projectionFiberSubdivisionTile (baseTile q.1) lower upper q.2 := by
      intro y hy
      exact ⟨hy.1.1, hy.2⟩
    have hold : x ∈ interior
        (facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2) ∩
        interior (facePatch ∩ projectionFiberSubdivisionTile (baseTile q.1) lower upper q.2) := by
      exact ⟨interior_mono hpatchPsubset hx.1, interior_mono hpatchQsubset hx.2⟩
    rw [cover.facePatch_tile_interiors_disjoint p q hpq] at hold
    exact hold

/-- A nonempty tile after clipping to a closed domain has a basepoint inside that domain, and the
basepoint still projects to the corresponding lower-dimensional tile. This is the tile-incidence
datum required by Craciun v3, §8 Step 1 when the restricted blueprint is used in the next fill. -/
theorem CompactOneBitFiberPatchCover.exists_restrictedDomain_tile_basepoint_incidence
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    (hne : ((facePatch ∩ domain) ∩ projectionFiberSubdivisionTile
      (baseTile p.1) lower upper p.2).Nonempty) :
    ∃ x, x ∈ (facePatch ∩ domain) ∩ projectionFiberSubdivisionTile
      (baseTile p.1) lower upper p.2 ∧ x ∈ domain ∧
      forgetLastCoordinate n x ∈ baseTile p.1 := by
  let restricted := cover.restrict_to_closedDomain domain hdomain
  obtain ⟨x, hx, hprojected⟩ := restricted.exists_restricted_tile_basepoint_incidence p hne
  exact ⟨x, hx, hx.1.2, hprojected⟩

/-- Craciun v3, §8 Step 1 followed by §8 Step 2: if two clipped neighboring patches over lower
tiles have a nonempty intersection, their shared endpoint seam has a projected basepoint in the
intersection of those lower tiles. Its endpoint-graph lift remains in the clipped face patch.
This is the incidence datum needed to pass the clipped seam to the lower-dimensional boundary
construction. -/
theorem CompactOneBitFiberPatchCover.exists_restrictedDomain_adjacent_seam_basepoint
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (i j : ι) (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (hne : (((facePatch ∩ domain) ∩
        projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) ∩
      ((facePatch ∩ domain) ∩
        projectionFiberSubdivisionTile (baseTile j) lower upper k.succ)).Nonempty) :
    ∃ y, y ∈ baseTile i ∩ baseTile j ∧
      projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
        facePatch ∩ domain ∧
      forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) = y := by
  let restricted := cover.restrict_to_closedDomain domain hdomain
  have hseam := restricted.adjacent_base_tiles_share_seam i j horder k
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ (facePatch ∩ domain) ∩
      (fun y : Fin n → ℝ =>
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
        (baseTile i ∩ baseTile j) := by
    have hseamAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) hseam
    exact hseamAt.mp hx
  rcases hx' with ⟨hxface, y, hy, rfl⟩
  refine ⟨y, hy, hxface, ?_⟩
  simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]

/-- Craciun v3, §8 Step 1 followed by §8 Step 2: after clipping a parent-labeled one-bit
refinement, the projection of the common seam is exactly the lower-dimensional seam patch whose
endpoint lift remains in the clipped face. The two parent tile labels are retained in the
intersection `baseTile i ∩ baseTile j`, so the next lower-dimensional fill receives the precise
shared incidence domain rather than only a pointwise witness. -/
theorem CompactOneBitFiberPatchCover.restrictedDomain_adjacent_seam_projects_exactly
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ))
    (i j : ι) (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    forgetLastCoordinate n ''
        (((facePatch ∩ domain) ∩
            projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) ∩
          ((facePatch ∩ domain) ∩
            projectionFiberSubdivisionTile (baseTile j) lower upper k.succ)) =
      {y | y ∈ baseTile i ∩ baseTile j ∧
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
          facePatch ∩ domain} := by
  have hseamRaw := cover.adjacent_base_tiles_share_seam i j horder k
  have hseam :
      (((facePatch ∩ domain) ∩
          projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) ∩
        ((facePatch ∩ domain) ∩
          projectionFiberSubdivisionTile (baseTile j) lower upper k.succ)) =
        (facePatch ∩ domain) ∩
          (fun y : Fin n → ℝ =>
            projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y) ''
            (baseTile i ∩ baseTile j) := by
    ext x
    have hseamAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) hseamRaw
    simp only [Set.mem_inter_iff] at hseamAt ⊢
    constructor
    · rintro ⟨⟨⟨hface, hdom⟩, hi⟩, ⟨⟨_, _⟩, hj⟩⟩
      have horiginal := hseamAt.mp ⟨⟨hface, hi⟩, ⟨hface, hj⟩⟩
      exact ⟨⟨hface, hdom⟩, horiginal.2⟩
    · rintro ⟨⟨hface, hdom⟩, hgraph⟩
      have horiginal := hseamAt.mpr ⟨hface, hgraph⟩
      rcases horiginal with ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
      exact ⟨⟨⟨hface, hdom⟩, hi⟩, ⟨⟨hface, hdom⟩, hj⟩⟩
  rw [hseam]
  ext y
  have hindex : k.succ.castSucc = k.castSucc.succ := by
    apply Fin.ext
    simp
  constructor
  · rintro ⟨x, ⟨hpatch, ⟨z, hz, rfl⟩⟩, hxy⟩
    have hforget : forgetLastCoordinate n
        (projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc z) = z := by
      simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]
    have hyz : y = z := hxy.symm.trans hforget
    have hgraphy :
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.castSucc.succ y ∈
          facePatch ∩ domain := by
      rw [hyz]
      simpa [hindex] using hpatch
    exact ⟨hyz ▸ hz, hgraphy⟩
  · rintro ⟨hy, hgraph⟩
    have hgraphRaw :
        projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
          facePatch ∩ domain := by
      simpa [hindex] using hgraph
    refine ⟨projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y,
      ⟨hgraphRaw, ⟨y, hy, rfl⟩⟩, ?_⟩
    simp [projectionFiberSubdivisionEndpointGraphPoint, forgetLastCoordinate]

/-- The clipped lower-dimensional seam patch from
`restrictedDomain_adjacent_seam_projects_exactly` is compact. This is the compact incidence
domain required when the next induction stage fills the common face of two parent-labeled tiles. -/
theorem CompactOneBitFiberPatchCover.isCompact_restrictedDomain_adjacent_seam
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (i j : ι) (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount) :
    IsCompact {y | y ∈ baseTile i ∩ baseTile j ∧
      projectionFiberSubdivisionEndpointGraphPoint lower upper k.succ.castSucc y ∈
        facePatch ∩ domain} := by
  rw [← cover.restrictedDomain_adjacent_seam_projects_exactly domain i j horder k]
  have hleft : IsCompact ((facePatch ∩ domain) ∩
      projectionFiberSubdivisionTile (baseTile i) lower upper k.castSucc) := by
    simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (cover.facePatch_tile_compact ⟨i, k.castSucc⟩).inter_right hdomain
  have hright : IsCompact ((facePatch ∩ domain) ∩
      projectionFiberSubdivisionTile (baseTile j) lower upper k.succ) := by
    simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (cover.facePatch_tile_compact ⟨j, k.succ⟩).inter_right hdomain
  exact (hleft.inter hright).image
    (forgetLastCoordinate n).continuous_of_finiteDimensional

/-- The one-bit Case 1.2 cover in Craciun v3, §7.4.3, with its projected base tiling constructed
from compactness. The new-coordinate strips are then subdivided by
`compactOneBitFiberPatchCover_of_compactBand`; each resulting face piece is compact and the pieces
have pairwise disjoint interiors. -/
theorem compactOneBitFiberPatchCover_of_compactBase {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (hbaseCompact : IsCompact base)
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon patchRadius : ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon)
    (hpatchRadius : 0 < patchRadius)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y))) :
    ∃ (cover : CompactFinitePatchCover base patchRadius),
      letI : Fintype cover.Index := cover.fintypeIndex
      Nonempty (CompactOneBitFiberPatchCover facePatch base cover.patch lower upper
        epsilon) := by
  classical
  let cover := compactFinitePatchCover_of_compact base hbaseCompact hpatchRadius
  refine ⟨cover, ?_⟩
  letI : Fintype cover.Index := cover.fintypeIndex
  exact ⟨compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base
    cover.patch lower upper epsilon cover.cover cover.patch_compact
    cover.patch_interiors_disjoint hlower hupper
    horder hepsilon hfaceBand⟩

/-- The Case 1.2 strip refinement with each resulting strip retaining the chamber label of its
projected base tile. The projection of a whole strip tile is exactly its base tile, so chamber
ownership survives the subdivision in the added coordinate. -/
structure CompactOneBitLabeledFiberPatchCover {n : ℕ} {ι : Type*} [Fintype ι]
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (baseTile : ι → Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (epsilon : ℝ) {κ : Type*} [Fintype κ] (region : κ → Set (Fin n → ℝ)) where
  cover : CompactOneBitFiberPatchCover facePatch base baseTile lower upper epsilon
  label : (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → κ
  projected_piece_subset_region : ∀ p,
    forgetLastCoordinate n ''
      (facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2) ⊆
        region (label p)
  /-- A centered representative for every nonempty restricted strip patch. -/
  basepoint : (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) →
    (facePatch ∩ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2).Nonempty →
      Fin (n + 1) → ℝ
  /-- The representative lies in the corresponding subdivided strip. -/
  basepoint_mem_tile : ∀ (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
      (hp : (facePatch ∩
        projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2).Nonempty),
    basepoint p hp ∈ projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2
  /-- The basepoint projects into the lower-dimensional tile that generated this strip. -/
  basepoint_projects_into_baseTile : ∀
      (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
      (hp : (facePatch ∩
        projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2).Nonempty),
    forgetLastCoordinate n (basepoint p hp) ∈ baseTile p.1
  /-- The representative projects into the chamber assigned to its base tile. -/
  basepoint_projects_into_region : ∀ (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
      (hp : (facePatch ∩
        projectionFiberSubdivisionTile (baseTile p.1) lower upper p.2).Nonempty),
    forgetLastCoordinate n (basepoint p hp) ∈ region (label p)

/-- Craciun v3, §7.4.3, one-bit Case 1.2 with fan-chamber ownership preserved through the
vertical strip subdivision. First make the projected base tiles small enough to lie in one open
chamber, then subdivide every fiber with the shared tiling; every refined strip projects into the original
labeled base tile. -/
theorem compactOneBitLabeledFiberPatchCover_of_openChambers {n : ℕ}
    (facePatch : Set (Fin (n + 1) → ℝ)) (hfaceCompact : IsCompact facePatch)
    (base : Set (Fin n → ℝ)) (hbaseCompact : IsCompact base)
    (lower upper : (Fin n → ℝ) → ℝ) (epsilon maxMesh : ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (hepsilon : 0 < epsilon)
    (hmaxMesh : 0 < maxMesh)
    (hfaceBand : facePatch ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)))
    {κ : Type*} [Fintype κ] (region : κ → Set (Fin n → ℝ))
    (hregionOpen : ∀ i, IsOpen (region i))
    (hregionCover : base ⊆ ⋃ i, region i) :
    ∃ mesh : ℝ, 0 < mesh ∧ mesh ≤ maxMesh ∧
      ∃ labeled : CompactLabeledPatchCover base mesh region,
        letI : Fintype labeled.cover.Index := labeled.cover.fintypeIndex
        Nonempty (CompactOneBitLabeledFiberPatchCover facePatch base labeled.cover.patch
          lower upper epsilon region) := by
  classical
  obtain ⟨mesh, hmesh, hmeshBound, hlabeled⟩ :=
    compactLabeledPatchCover_of_finiteOpenCover
      base hbaseCompact region hregionOpen hregionCover maxMesh hmaxMesh
  obtain ⟨labeled⟩ := hlabeled
  letI : Fintype labeled.cover.Index := labeled.cover.fintypeIndex
  let cover := compactOneBitFiberPatchCover_of_compactBand facePatch hfaceCompact base
    labeled.cover.patch lower upper epsilon
    labeled.cover.cover labeled.cover.patch_compact labeled.cover.patch_interiors_disjoint
    hlower hupper horder hepsilon hfaceBand
  let basepoint : (p : Σ i : labeled.cover.Index,
      Fin (cover.tiling.subdivisionCount + 1)) →
      (facePatch ∩ projectionFiberSubdivisionTile
        (labeled.cover.patch p.1) lower upper p.2).Nonempty → Fin (n + 1) → ℝ :=
    fun p hp =>
      let x := Classical.choose hp
      Fin.snoc (forgetLastCoordinate n x)
        (cover.tiling.tile_center p.2 (forgetLastCoordinate n x))
  let basepointProjection : ∀ (p : Σ i : labeled.cover.Index,
      Fin (cover.tiling.subdivisionCount + 1))
      (hp : (facePatch ∩ projectionFiberSubdivisionTile
        (labeled.cover.patch p.1) lower upper p.2).Nonempty),
      forgetLastCoordinate n (basepoint p hp) ∈ labeled.cover.patch p.1 := by
    intro p hp
    let x := Classical.choose hp
    have hx := Classical.choose_spec hp
    have hy : forgetLastCoordinate n x ∈ labeled.cover.patch p.1 := by
      have hpiece := hx.2
      change (let y := forgetLastCoordinate n x
        y ∈ labeled.cover.patch p.1 ∧ _) at hpiece
      exact hpiece.1
    simpa [basepoint, x, forgetLastCoordinate] using hy
  refine ⟨mesh, hmesh, hmeshBound, labeled, ?_⟩
  refine ⟨⟨cover, fun p => labeled.label p.1, ?_, basepoint, ?_, basepointProjection, ?_⟩⟩
  · intro p y hy
    rcases hy with ⟨x, hx, hxy⟩
    have htile := hx.2
    change forgetLastCoordinate n x ∈ labeled.cover.patch p.1 ∧ _ at htile
    apply labeled.patch_subset_region p.1
    simpa [hxy] using htile.1
  · intro p hp
    let x := Classical.choose hp
    have hx := Classical.choose_spec hp
    have hy : forgetLastCoordinate n x ∈ labeled.cover.patch p.1 := by
      have hpiece := hx.2
      change (let y := forgetLastCoordinate n x
        y ∈ labeled.cover.patch p.1 ∧ _) at hpiece
      exact hpiece.1
    have hybase := labeled.cover.patch_subset p.1 hy
    have hcenter := cover.tiling.tile_center_mem p.2 (forgetLastCoordinate n x) hybase
    have hcoords := (mem_projectionFiberSubdivisionTile_snoc_iff base lower upper p.2
      (forgetLastCoordinate n x) (cover.tiling.tile_center p.2 (forgetLastCoordinate n x))).mp hcenter
    apply (mem_projectionFiberSubdivisionTile_snoc_iff
      (labeled.cover.patch p.1) lower upper p.2
      (forgetLastCoordinate n x)
      (cover.tiling.tile_center p.2 (forgetLastCoordinate n x))).2
    exact ⟨hy, hcoords.2.1, hcoords.2.2⟩
  · intro p hp
    exact labeled.patch_subset_region p.1 (basepointProjection p hp)


end ZeroSeparatingInduction
end CRNT
