import CRNT.Geometry.ToricUniformWallMargin.Core

namespace CRNT

open scoped InnerProductSpace

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A compact Craciun radial overlap is a closed clipping domain for the one-bit wall atlas.
Restricting there retains the simultaneous labels and yields the smooth-max derivative inequality
on every pair of refined patches over that common face. The compactness input is supplied by
`craciunProjectiveArrangementRadialOverlap_commonFace`. -/
theorem Network.exists_projectiveArrangementOverlap_pairwiseBarrierGlue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {fiberLower fiberUpper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile fiberLower fiberUpper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) fiberLower fiberUpper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (hlabels : ∀ p, (facePatch ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) fiberLower fiberUpper p.2).Nonempty →
      ∃ wall, selected p = some wall)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (projectiveUpper : Fin (n + 1) → ℝ)
    (hprojectiveUpper : ∀ i, 0 < projectiveUpper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : FanRefinement.HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)})
    (hne : C ≠ D) :
    ∃ offset : (Σ i : ι, Fin ((cover.restrict_to_closedDomain
        (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
          projectiveUpper hprojectiveUpper F hFdual C D)
          (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
            projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed).tiling.subdivisionCount + 1)) → ℝ,
      ∀ p r q, q ∈ ψ ''
        (((facePatch ∩ FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
            projectiveUpper hprojectiveUpper F hFdual C D) ∩
          CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
            (baseTile p.1) fiberLower fiberUpper p.2) ∩
         ((facePatch ∩ FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
            projectiveUpper hprojectiveUpper F hFdual C D) ∩
          CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
            (baseTile r.1) fiberLower fiberUpper r.2)) →
        ∃ E : EuclideanSpace ℝ S →L[ℝ] ℝ,
          HasFDerivAt
            (SmoothBarrierGluing.smoothMaxF
              (SmoothBarrierGluing.smoothWallList
                ((selected p).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset p)
                (tailHead :: tail))
              (SmoothBarrierGluing.smoothWallList
                ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
                (tailHead :: tail))) E q ∧
          E (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
  let domain := FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
    projectiveUpper hprojectiveUpper F hFdual C D
  let hdomain := (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
    projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed
  exact N.exists_restrictedOneBitFiberPatchAtlas_pairwise_glue κ cover domain
    hdomain ψ hψ z t hε selected hselected hlabels tailHead tail

/-- Craciun v3, §8 Step 2: on a compact projective arrangement overlap, the simultaneous local
wall barriers glue across any finite family of incident restricted tiles. This is the higher
valence face form of `exists_projectiveArrangementOverlap_pairwiseBarrierGlue`; it supplies the
nested smooth maximum needed when an arrangement face meets more than two blueprint pieces. -/
theorem Network.exists_projectiveArrangementOverlap_finiteBarrierGlue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {fiberLower fiberUpper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile fiberLower fiberUpper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (projectiveUpper : Fin (n + 1) → ℝ)
    (hprojectiveUpper : ∀ i, 0 < projectiveUpper i)
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : FanRefinement.HasDualFGCells F)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)})
    (hne : C ≠ D)
    (selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain
        (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
          projectiveUpper hprojectiveUpper F hFdual C D)
        (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
          projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed).tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) fiberLower fiberUpper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (hlabels : ∀ p, (facePatch ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) fiberLower fiberUpper p.2).Nonempty →
      ∃ wall, selected p = some wall)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (p : Σ i : ι, Fin ((cover.restrict_to_closedDomain
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
        projectiveUpper hprojectiveUpper F hFdual C D)
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
        projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed).tiling.subdivisionCount + 1))
    (ps : List (Σ i : ι, Fin ((cover.restrict_to_closedDomain
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
        projectiveUpper hprojectiveUpper F hFdual C D)
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
        projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed).tiling.subdivisionCount + 1)))
    {q : EuclideanSpace ℝ S}
    (hp : q ∈ ψ '' ((facePatch ∩
      FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
        projectiveUpper hprojectiveUpper F hFdual C D) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) fiberLower fiberUpper p.2))
    (hps : ∀ r ∈ ps, q ∈ ψ '' ((facePatch ∩
      FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
        projectiveUpper hprojectiveUpper F hFdual C D) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) fiberLower fiberUpper r.2)) :
    ∃ offset : (Σ i : ι, Fin ((cover.restrict_to_closedDomain
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
        projectiveUpper hprojectiveUpper F hFdual C D)
      (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
        projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed).tiling.subdivisionCount + 1)) → ℝ,
      ∃ D' : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected p).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset p)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D' q ∧
          D' (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
  let domain := FanRefinement.craciunProjectiveArrangementRadialOverlapPatch
    projectiveUpper hprojectiveUpper F hFdual C D
  let hdomain := (FanRefinement.craciunProjectiveArrangementRadialOverlapPatch_isCompact
    projectiveUpper hprojectiveUpper F hFdual C D hne).isClosed
  obtain ⟨offset, hatlas⟩ := N.exists_simultaneous_restrictedOneBitFiberPatch_barriers
    κ cover domain hdomain ψ hψ z t hε selected hselected hlabels tailHead tail
  refine ⟨offset, ?_⟩
  let barrier (r : Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) :=
    SmoothBarrierGluing.smoothWallList
      ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
      (tailHead :: tail)
  have hhead := hatlas p q hp
  have htail : ∀ g ∈ ps.map barrier, ∃ D' : EuclideanSpace ℝ S →L[ℝ] ℝ,
      HasFDerivAt g D' q ∧
        D' (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
    intro g hg
    obtain ⟨r, hr, hrg⟩ := List.mem_map.mp hg
    subst g
    exact hatlas r q (hps r hr)
  simpa [barrier] using
    (SmoothBarrierGluing.exists_fderiv_smoothMaxList_le
      (X := fun q : EuclideanSpace ℝ S =>
        toEuclid (N.massActionVectorField κ (toEuclid.symm q)))
      (barrier p) (ps.map barrier) hhead htail)

/-- On a finite common intersection of clipped tiles, the nested smooth maximum of every tile's
barrier still has a nonincreasing derivative along the mass-action field. This is the finite-face
compatibility form needed when a lexicographic fill encounters a face incident to more than two
tiles. -/
theorem Network.restrictedOneBitFiberPatch_finite_overlap_glue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (offset : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (p : Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1))
    (ps : List (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    {q : EuclideanSpace ℝ S}
    (hp : q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2))
    (hps : ∀ r ∈ ps, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2))
    (hatlas : ∀ r q, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2) →
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0) :
    ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
      HasFDerivAt
        (SmoothBarrierGluing.smoothMaxList
          (SmoothBarrierGluing.smoothWallList
            ((selected p).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset p)
            (tailHead :: tail))
          (ps.map (fun r => SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)))) D q ∧
      D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
  let barrier (r : Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) :=
    SmoothBarrierGluing.smoothWallList
      ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
      (tailHead :: tail)
  have hhead := hatlas p q hp
  have htail : ∀ g ∈ ps.map barrier, ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
      HasFDerivAt g D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
    intro g hg
    obtain ⟨r, hr, hrg⟩ := List.mem_map.mp hg
    subst g
    exact hatlas r q (hps r hr)
  simpa [barrier] using
    (SmoothBarrierGluing.exists_fderiv_smoothMaxList_le
      (X := fun q : EuclideanSpace ℝ S =>
        toEuclid (N.massActionVectorField κ (toEuclid.symm q)))
      (barrier p) (ps.map barrier) hhead htail)

/-- The finite-overlap gluing theorem with its atlas constructed from strict inward wall labels.
Thus the local toric wall selection, compact barrier offsets, and arbitrary finite smooth maximum
are available together for each clipped common face. -/
theorem Network.exists_restrictedOneBitFiberPatch_finite_overlap_glue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (hlabels : ∀ p, (facePatch ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2).Nonempty →
      ∃ wall, selected p = some wall)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (p : Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1))
    (ps : List (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    {q : EuclideanSpace ℝ S}
    (hp : q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2))
    (hps : ∀ r ∈ ps, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2)) :
    ∃ offset : (Σ i : ι,
        Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ,
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected p).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset p)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
  let restricted := cover.restrict_to_closedDomain domain hdomain
  have hselectedRestricted : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ := by
    intro p wall hp
    have hs := hselected p wall hp
    refine ⟨hs.1, ?_⟩
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    exact hs.2 _ ⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩
  have hlabelsRestricted : ∀ p,
      ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2).Nonempty →
      ∃ wall, selected p = some wall := by
    intro p hne
    apply hlabels p
    exact hne.mono (by
      intro x hx
      exact ⟨hx.1.1, hx.2⟩)
  obtain ⟨offset, hatlas⟩ := N.exists_simultaneous_oneBitFiberPatch_barriers
    κ restricted ψ hψ z t hε selected hselectedRestricted hlabelsRestricted tailHead tail
  exact ⟨offset, N.restrictedOneBitFiberPatch_finite_overlap_glue
    κ cover domain hdomain ψ z selected offset tailHead tail p ps hp hps hatlas⟩

/-- Craciun v3, §8 Step 2: if a lower-dimensional point lies on the common endpoint graph and
the listed tile labels are incident to it, the finite smooth maximum of their barriers descends
along the mass-action field at the lifted seam point. This turns the projected seam incidence
into the finite-face compatibility needed by the recursive fill. -/
theorem Network.restrictedOneBitFiberPatch_finite_seam_glue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (offset : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (hatlas : ∀ r q, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2) →
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0)
    (i : ι) (k : Fin (cover.tiling.subdivisionCount))
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ baseTile i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain)
    (ps : List (Σ j : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    (hincident : ∀ r ∈ ps, y ∈ baseTile r.1 ∧
      (r.2 = k.castSucc ∨ r.2 = k.succ)) :
    ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
      HasFDerivAt
        (SmoothBarrierGluing.smoothMaxList
          (SmoothBarrierGluing.smoothWallList
            ((selected ⟨i, k.castSucc⟩).elim tailHead.1
              (fun wall => innerSL ℝ (z wall).1), offset ⟨i, k.castSucc⟩)
            (tailHead :: tail))
          (ps.map (fun r => SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)))) D
        (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y)) ∧
      D (toEuclid (N.massActionVectorField κ (toEuclid.symm
        (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y))))) ≤ 0 := by
  let restricted := cover.restrict_to_closedDomain domain hdomain
  let x := CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
    lower upper k.succ.castSucc y
  let p : Σ j : ι, Fin (restricted.tiling.subdivisionCount + 1) := ⟨i, k.castSucc⟩
  have horderPair (j l : ι) (z₀ : Fin n → ℝ)
      (hz₀ : z₀ ∈ baseTile j ∩ baseTile l) : lower z₀ ≤ upper z₀ :=
    horder z₀ (cover.baseTile_subset j hz₀.1)
  have hrootSeam := restricted.adjacent_base_tiles_share_seam i i
    (fun z₀ hz₀ => horderPair i i z₀ hz₀) k
  have hrootGraph : x ∈ (facePatch ∩ domain) ∩
      (fun z₀ : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc z₀) '' (baseTile i ∩ baseTile i) :=
    ⟨hgraph, y, ⟨hy, hy⟩, rfl⟩
  have hrootAt := congrArg (fun A : Set (Fin (n + 1) → ℝ) => x ∈ A) hrootSeam
  have hpX := hrootAt.mpr hrootGraph
  have hp : ψ x ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile i) lower upper k.castSucc) :=
    ⟨x, ⟨hpX.1.1, hpX.1.2⟩, rfl⟩
  have hps' : ∀ r ∈ ps, ψ x ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2) := by
    intro r hr
    rcases hincident r hr with ⟨hyr, hside⟩
    have hoverlap : x ∈ (facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile r.1) lower upper r.2 := by
      rcases hside with hlow | hhigh
      · have hseam := restricted.adjacent_base_tiles_share_seam r.1 i
          (fun z₀ hz₀ => horderPair r.1 i z₀ hz₀) k
        have hgraph' : x ∈ (facePatch ∩ domain) ∩
            (fun z₀ : Fin n → ℝ =>
              CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
                lower upper k.succ.castSucc z₀) '' (baseTile r.1 ∩ baseTile i) :=
          ⟨hgraph, y, ⟨hyr, hy⟩, rfl⟩
        have hseamAt := congrArg (fun A : Set (Fin (n + 1) → ℝ) => x ∈ A) hseam
        have hmem := hseamAt.mpr hgraph'
        refine ⟨hmem.1.1, ?_⟩
        rw [hlow]
        exact hmem.1.2
      · have hseam := restricted.adjacent_base_tiles_share_seam i r.1
          (fun z₀ hz₀ => horderPair i r.1 z₀ hz₀) k
        have hgraph' : x ∈ (facePatch ∩ domain) ∩
            (fun z₀ : Fin n → ℝ =>
              CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
                lower upper k.succ.castSucc z₀) '' (baseTile i ∩ baseTile r.1) :=
          ⟨hgraph, y, ⟨hy, hyr⟩, rfl⟩
        have hseamAt := congrArg (fun A : Set (Fin (n + 1) → ℝ) => x ∈ A) hseam
        have hmem := hseamAt.mpr hgraph'
        refine ⟨hmem.2.1, ?_⟩
        rw [hhigh]
        exact hmem.2.2
    exact ⟨x, hoverlap, rfl⟩
  exact N.restrictedOneBitFiberPatch_finite_overlap_glue
    κ cover domain hdomain ψ z selected offset tailHead tail p ps hp hps' hatlas

/-- Craciun v3, §7.4.3 and §8 Step 2: a fan-labeled adjacent-strip seam carries both its
actual lower-face dependency and the finite smooth-barrier descent certificate at the same lifted
seam point. This is the geometric-to-dynamical seam datum for a face-by-face fill. -/
theorem Network.fanLabeled_restrictedOneBitFiberPatch_seam_dependency_and_glue
    {n : ℕ}
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : FanRefinement.HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)}]
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual)
      lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (selected : (Σ i : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (offset : (Σ i : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (hatlas : ∀ r q, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1)
        lower upper r.2) →
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0)
    (i j : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)}) (k : Fin (cover.tiling.subdivisionCount))
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain)
    (ps : List (Σ l : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    (hincident : ∀ r ∈ ps,
      y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1 ∧
        (r.2 = k.castSucc ∨ r.2 = k.succ)) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)),
      (i.1 ≠ j.1 →
        FanRefinement.ProperExposedFaceDependency G i.1 ∨
          FanRefinement.ProperExposedFaceDependency G j.1) ∧
      FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual i ∩
        FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual j =
          FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∧
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected ⟨i, k.castSucc⟩).elim tailHead.1
                (fun wall => innerSL ℝ (z wall).1), offset ⟨i, k.castSucc⟩)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y)) ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y))))) ≤ 0 := by
  obtain ⟨G, hG, hintersection, hGC, hGD, _, _⟩ :=
    FanRefinement.euclideanHyperplaneArrangementBaseTile_intersection base F hFdual i j
  have hdependency : i.1 ≠ j.1 →
      FanRefinement.ProperExposedFaceDependency G i.1 ∨
        FanRefinement.ProperExposedFaceDependency G j.1 := by
    intro hne
    by_cases hGC' : G = i.1
    · right
      constructor
      · simpa [hGC'] using hGD
      · intro hGD'
        apply hne
        apply SetLike.coe_injective
        calc
          (i.1 : Set (EuclideanSpace ℝ (Fin n))) = G := by rw [hGC']
          _ = j.1 := congrArg (fun H : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) =>
            (H : Set (EuclideanSpace ℝ (Fin n)))) hGD'
    · exact Or.inl ⟨hGC, hGC'⟩
  have hbarrier := N.restrictedOneBitFiberPatch_finite_seam_glue
    κ cover domain hdomain ψ z selected offset tailHead tail hatlas i k y horder hy
      hgraph ps hincident
  exact ⟨G, hG, hdependency, hintersection, hbarrier⟩

/-- The list of fan-labeled fiber tiles incident to a given endpoint graph. -/
noncomputable def fanLabeledAdjacentSeamIncidentIndices {n : ℕ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : FanRefinement.HasDualFGCells F)
    (base : Set (Fin n → ℝ)) (m : ℕ) (y : Fin n → ℝ) (k : Fin m) :
    {ps : List (Σ l : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin (m + 1)) //
      ∀ r ∈ ps, y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1 ∧
        (r.2 = k.castSucc ∨ r.2 = k.succ)} := by
  classical
  refine ⟨(Finset.univ.filter fun r =>
    y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1 ∧
      (r.2 = k.castSucc ∨ r.2 = k.succ)).toList, ?_⟩
  intro r hr
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2

/-- Craciun v3, §8 Step 2: at a shared endpoint seam, the finite set of all incident
fan-labeled fiber patches can be enumerated from the actual basepoint and its two adjacent strip
indices. This removes the arbitrary incident-list input from the seam certificate, so later face
filling can consume every local barrier that meets that seam. -/
theorem Network.fanLabeled_restrictedOneBitFiberPatch_allIncident_seam_dependency_and_glue
    {n : ℕ}
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {lower upper : (Fin n → ℝ) → ℝ} {epsilon : ℝ}
    (F : Fan (EuclideanSpace ℝ (Fin n))) (hFdual : FanRefinement.HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)}]
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual)
      lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (selected : (Σ i : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (offset : (Σ i : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (hatlas : ∀ r q, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1)
        lower upper r.2) →
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0)
    (i j : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)})
    (k : Fin (cover.tiling.subdivisionCount))
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)),
      (i.1 ≠ j.1 →
        FanRefinement.ProperExposedFaceDependency G i.1 ∨
          FanRefinement.ProperExposedFaceDependency G j.1) ∧
      FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual i ∩
        FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual j =
          FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∧
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected ⟨i, k.castSucc⟩).elim tailHead.1
                (fun wall => innerSL ℝ (z wall).1), offset ⟨i, k.castSucc⟩)
              (tailHead :: tail))
            ((fanLabeledAdjacentSeamIncidentIndices F hFdual
                base (cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount y k).val.map
              fun r => SmoothBarrierGluing.smoothWallList
                ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
                (tailHead :: tail))) D
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y)) ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y))))) ≤ 0 := by
  classical
  let incident := fanLabeledAdjacentSeamIncidentIndices F hFdual
      base (cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount y k
  let ps : List (Σ l : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)},
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) :=
    incident.1
  have hincident : ∀ r ∈ ps,
      y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1 ∧
        (r.2 = k.castSucc ∨ r.2 = k.succ) := by
    intro r hr
    exact incident.2 r (by simpa [ps] using hr)
  obtain ⟨G, hG, hdependency, hbase, hbarrier⟩ :=
    N.fanLabeled_restrictedOneBitFiberPatch_seam_dependency_and_glue
      κ F hFdual cover domain hdomain ψ z selected offset tailHead tail hatlas i j k y
      horder hy hgraph ps hincident
  exact ⟨G, hG, hdependency, hbase, by simpa [ps, incident] using hbarrier⟩

/-- Craciun v3, §7.4.3 and §8 Step 2: for small fan-labeled base patches, the common lower fan
face and the finite smooth-barrier derivative are available at the same lifted seam point. The
returned base incidence retains the two small-patch labels, so the local chart scale and the
lexicographic geometric dependency survive the analytic gluing step. -/
theorem Network.fanSmallProductTile_restrictedSeam_dependency_and_glue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {smallTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ} (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hFdual : FanRefinement.HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)}]
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover facePatch base
      (fun p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι =>
          FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1 ∩ smallTile p.2)
      lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (selected : (Σ p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K)
    (offset : (Σ p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (hatlas : ∀ r q, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1.1 ∩
          smallTile r.1.2) lower upper r.2) →
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
            (tailHead :: tail)) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0)
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)})
    (i j : ι) (k : Fin (cover.tiling.subdivisionCount))
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain)
    (ps : List (Σ p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    (hincident : ∀ r ∈ ps,
      y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1.1 ∩
        smallTile r.1.2 ∧ (r.2 = k.castSucc ∨ r.2 = k.succ)) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)),
      (C.1 ≠ D.1 →
        FanRefinement.ProperExposedFaceDependency G C.1 ∨
          FanRefinement.ProperExposedFaceDependency G D.1) ∧
      FanRefinement.OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, i), .endpoint k.succ.castSucc) ((C.1, i), .strip k.castSucc) ∧
      FanRefinement.OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, j), .endpoint k.succ.castSucc) ((D.1, j), .strip k.succ) ∧
      (C.1 ≠ G → FanRefinement.OneBitFanFaceDependency
        (E := EuclideanSpace ℝ (Fin n)) (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, i), .strip k.castSucc) ((C.1, i), .strip k.castSucc)) ∧
      (D.1 ≠ G → FanRefinement.OneBitFanFaceDependency
        (E := EuclideanSpace ℝ (Fin n)) (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, j), .strip k.succ) ((D.1, j), .strip k.succ)) ∧
      ((FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual C ∩ smallTile i) ∩
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual D ∩ smallTile j) =
          FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∩
            (smallTile i ∩ smallTile j)) ∧
      ∃ D' : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected ⟨(C, i), k.castSucc⟩).elim tailHead.1
                (fun wall => innerSL ℝ (z wall).1), offset ⟨(C, i), k.castSucc⟩)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D'
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y)) ∧
        D' (toEuclid (N.massActionVectorField κ (toEuclid.symm
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y))))) ≤ 0 := by
  obtain ⟨G, hG, hdependency, hdepC, hdepD, _, _, hfaceC, hfaceD, hbase, _, _, _, _, _, _⟩ :=
    FanRefinement.fanSmallProductTile_adjacentStrip_seam F hFdual cover horder C D i j k
  have hbarrier := N.restrictedOneBitFiberPatch_finite_seam_glue
    κ cover domain hdomain ψ z selected offset tailHead tail hatlas (C, i) k y horder hy
      hgraph ps hincident
  exact ⟨G, hG, hdependency, hdepC, hdepD, hfaceC, hfaceD, hbase, hbarrier⟩

/-- Craciun v3, §8 Step 2: a compact wall-chart cover supplies the local barriers needed to
glue every listed face incident to a clipped adjacent-strip seam. The shared projected basepoint
and endpoint-graph incidence are used to transfer each incident label to the same lifted seam
point before taking the finite smooth maximum. -/
theorem Network.exists_restrictedOneBitFiberPatch_finite_seam_glue_of_wallChart
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε δwall δcoord η tolerance : ℝ} (hε : 0 < ε)
    (hchart : ∀ y ∈ K, ∃ wall ∈ t, ∀ q ∈ Metric.ball y δwall,
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (himage : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ψ '' (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2) ⊆ K)
    (hmapDiam : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ x ∈ facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2,
      ∀ y ∈ facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2,
      dist x y < δcoord → dist (ψ x) (ψ y) < δwall)
    (hprojectedSmall : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ baseTile p.1, ∀ b ∈ baseTile p.1, dist a b < η)
    (hendpointVariation : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ baseTile p.1, ∀ b ∈ baseTile p.1, dist a b < η →
        dist
          (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
            lower upper p.2.succ a)
          (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
            lower upper p.2.succ b) < tolerance)
    (hηsmall : η < δcoord) (hbudget : epsilon + tolerance < δcoord)
    (hδcoord : 0 < δcoord)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (i : ι) (k : Fin (cover.tiling.subdivisionCount))
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ baseTile i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain)
    (ps : List (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    (hincident : ∀ r ∈ ps, y ∈ baseTile r.1 ∧
      (r.2 = k.castSucc ∨ r.2 = k.succ)) :
    ∃ selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K,
      ∃ offset : (Σ i : ι,
        Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ,
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected ⟨i, k.castSucc⟩).elim tailHead.1
                (fun wall => innerSL ℝ (z wall).1), offset ⟨i, k.castSucc⟩)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D
        (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y)) ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y))))) ≤ 0 := by
  obtain ⟨selected, _, hlabels, hselected⟩ := N.exists_oneBitFiberPatchWallSelection
    κ cover ψ z t hchart himage hmapDiam
    hprojectedSmall hendpointVariation hηsmall hbudget hδcoord
  let restricted := cover.restrict_to_closedDomain domain hdomain
  have hselectedRestricted : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ := by
    intro p wall hp
    have hs := hselected p wall hp
    refine ⟨hs.1, ?_⟩
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    exact hs.2 _ ⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩
  have hlabelsRestricted : ∀ p,
      ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2).Nonempty →
      ∃ wall, selected p = some wall := by
    intro p hne
    apply hlabels p
    exact hne.mono (by
      intro x hx
      exact ⟨hx.1.1, hx.2⟩)
  obtain ⟨offset, hatlas⟩ := N.exists_simultaneous_oneBitFiberPatch_barriers
    κ restricted ψ hψ z t hε selected hselectedRestricted hlabelsRestricted tailHead tail
  obtain ⟨D, hD⟩ := N.restrictedOneBitFiberPatch_finite_seam_glue
    κ cover domain hdomain ψ z selected offset tailHead tail hatlas
    i k y horder hy hgraph ps hincident
  exact ⟨selected, offset, D, hD⟩

/-- Craciun v3, §§7.4.3 and 8 Step 1: select the inward-wall atlas directly on the
fan-labeled product refinement, then glue that atlas across an adjacent fiber-strip seam. The
small-patch diameter controls the projected scale on each product tile, so the selected-wall
indices and the common fan-face incidence use the same cover and subdivision. -/
theorem Network.exists_fanSmallProductTile_restrictedSeam_dependency_and_glue_of_wallChart
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {smallTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ} (F : Fan (EuclideanSpace ℝ (Fin n)))
    (hFdual : FanRefinement.HasDualFGCells F)
    [Fintype {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)}]
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover facePatch base
      (fun p : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι =>
          FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1 ∩
            smallTile p.2)
      lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε δwall δcoord η tolerance : ℝ} (hε : 0 < ε)
    (hchart : ∀ y ∈ K, ∃ wall ∈ t, ∀ q ∈ Metric.ball y δwall,
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (himage : ∀ p : Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin (cover.tiling.subdivisionCount + 1),
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
          smallTile p.1.2) lower upper p.2) ⊆ K)
    (hmapDiam : ∀ p : Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin (cover.tiling.subdivisionCount + 1),
      ∀ x ∈ facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
            smallTile p.1.2) lower upper p.2,
      ∀ y ∈ facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
            smallTile p.1.2) lower upper p.2,
      dist x y < δcoord → dist (ψ x) (ψ y) < δwall)
    (hsmall : ∀ i, ∀ a ∈ smallTile i, ∀ b ∈ smallTile i, dist a b < η)
    (hendpointVariation : ∀ p : Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
          smallTile p.1.2,
      ∀ b ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
          smallTile p.1.2,
      dist a b < η →
        dist (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
          lower upper p.2.succ a)
          (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
            lower upper p.2.succ b) < tolerance)
    (hηsmall : η < δcoord) (hbudget : epsilon + tolerance < δcoord)
    (hδcoord : 0 < δcoord)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (C D : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)})
    (i j : ι) (k : Fin cover.tiling.subdivisionCount)
    (y : Fin n → ℝ) (horder : ∀ y ∈ base, lower y ≤ upper y)
    (hy : y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
      smallTile i)
    (hgraph : CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
      lower upper k.succ.castSucc y ∈ facePatch ∩ domain)
    (ps : List (Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    (hincident : ∀ r ∈ ps,
      y ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual r.1.1 ∩
        smallTile r.1.2 ∧ (r.2 = k.castSucc ∨ r.2 = k.succ)) :
    ∃ (G : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
      (hG : G ∈ FanRefinement.hyperplaneArrangementFamily
        (FanRefinement.fanNormalSet F hFdual)),
      (C.1 ≠ D.1 → FanRefinement.ProperExposedFaceDependency G C.1 ∨
        FanRefinement.ProperExposedFaceDependency G D.1) ∧
      FanRefinement.OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, i), .endpoint k.succ.castSucc) ((C.1, i), .strip k.castSucc) ∧
      FanRefinement.OneBitFanFaceDependency (E := EuclideanSpace ℝ (Fin n))
        (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, j), .endpoint k.succ.castSucc) ((D.1, j), .strip k.succ) ∧
      (C.1 ≠ G → FanRefinement.OneBitFanFaceDependency
        (E := EuclideanSpace ℝ (Fin n)) (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, i), .strip k.castSucc) ((C.1, i), .strip k.castSucc)) ∧
      (D.1 ≠ G → FanRefinement.OneBitFanFaceDependency
        (E := EuclideanSpace ℝ (Fin n)) (ι := ι) (m := cover.tiling.subdivisionCount)
        ((G, j), .strip k.succ) ((D.1, j), .strip k.succ)) ∧
      ((FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual C ∩
          smallTile i) ∩
        (FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual D ∩
          smallTile j) =
        FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual ⟨G, hG⟩ ∩
          (smallTile i ∩ smallTile j)) ∧
      ∃ H : ProperCone ℝ (EuclideanSpace ℝ (Fin n)),
        ∃ hH : H ∈ FanRefinement.hyperplaneArrangementFamily
          (FanRefinement.fanNormalSet F hFdual),
        ((EuclideanSpace.equiv (Fin n) ℝ).symm y ∈ (H : Set _) ∧
        ∀ r ∈ ps,
          (H : Set (EuclideanSpace ℝ (Fin n))) ⊆ (r.1.1.1 : Set _) ∧
          IsExposedFaceOf H r.1.1.1 ∧
          (H ≠ r.1.1.1 → FanRefinement.OneBitFanFaceDependency
            (E := EuclideanSpace ℝ (Fin n))
            (m := (cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount)
            ((H, r.1.2), .strip r.2) ((r.1.1.1, r.1.2), .strip r.2))) ∧
      ∃ selected : (Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ FanRefinement.hyperplaneArrangementFamily
          (FanRefinement.fanNormalSet F hFdual)} × ι,
        Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) →
          Option K,
      ∃ offset : (Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
        C ∈ FanRefinement.hyperplaneArrangementFamily
          (FanRefinement.fanNormalSet F hFdual)} × ι,
        Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ,
      ∃ D' : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected ⟨(C, i), k.castSucc⟩).elim tailHead.1
                (fun wall => innerSL ℝ (z wall).1), offset ⟨(C, i), k.castSucc⟩)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D'
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y)) ∧
        D' (toEuclid (N.massActionVectorField κ (toEuclid.symm
          (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y))))) ≤ 0 := by
  classical
  have hprojectedSmall : ∀ p : Σ q : {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) //
      C ∈ FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual)} × ι,
      Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
          smallTile p.1.2,
      ∀ b ∈ FanRefinement.euclideanHyperplaneArrangementBaseTile base F hFdual p.1.1 ∩
          smallTile p.1.2,
      dist a b < η := by
    intro p a ha b hb
    exact hsmall p.1.2 a ha.2 b hb.2
  obtain ⟨selected, offset, _, hbarrier⟩ :=
    N.exists_restrictedOneBitFiberPatch_finite_seam_glue_of_wallChart
      κ cover ψ hψ z t hε hchart himage hmapDiam hprojectedSmall hendpointVariation
      hηsmall hbudget hδcoord domain hdomain tailHead tail (C, i) k y horder hy
      hgraph ps hincident
  obtain ⟨G, hG, hdependency, hdepC, hdepD, _, _, hfaceC, hfaceD, hbase, _, _, _, _, _, _⟩ :=
    FanRefinement.fanSmallProductTile_adjacentStrip_seam F hFdual cover horder C D i j k
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let cells : Finset (ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :=
    (ps.map (fun r => r.1.1.1)).toFinset
  have hCells : ∀ A ∈ cells, A ∈
      FanRefinement.hyperplaneArrangementFamily (FanRefinement.fanNormalSet F hFdual) := by
    intro A hA
    simp only [cells, List.mem_toFinset] at hA
    rcases List.mem_map.mp hA with ⟨r, hr, rfl⟩
    exact r.1.1.2
  have hxCells : ∀ A ∈ cells, e.symm y ∈ (A : Set (EuclideanSpace ℝ (Fin n))) := by
    intro A hA
    simp only [cells, List.mem_toFinset] at hA
    rcases List.mem_map.mp hA with ⟨r, hr, rfl⟩
    have hybase := (hincident r hr).1.1
    change y ∈ e '' (e.symm '' base ∩ (r.1.1.1 : Set _)) at hybase
    rcases hybase with ⟨v, hv, hvy⟩
    have hsymm : e.symm y = v := by
      calc
        e.symm y = e.symm (e v) := by rw [hvy]
        _ = v := e.symm_apply_apply v
    rw [hsymm]
    exact hv.2
  obtain ⟨H, hH, hHy, hHfaces⟩ :=
    FanRefinement.hyperplaneArrangementFamily_commonFace_at cells hCells hxCells
  have hHtasks : ∀ r ∈ ps,
      (H : Set (EuclideanSpace ℝ (Fin n))) ⊆ (r.1.1.1 : Set _) ∧
      IsExposedFaceOf H r.1.1.1 ∧
      (H ≠ r.1.1.1 → FanRefinement.OneBitFanFaceDependency
        (E := EuclideanSpace ℝ (Fin n))
        (m := (cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount)
        ((H, r.1.2), .strip r.2) ((r.1.1.1, r.1.2), .strip r.2)) := by
    intro r hr
    have hrCells : r.1.1.1 ∈ cells := by
      simpa only [cells, List.mem_toFinset] using
        (List.mem_map.mpr ⟨r, hr, rfl⟩)
    obtain ⟨hsubset, hface⟩ := hHfaces r.1.1.1 hrCells
    refine ⟨hsubset, hface, ?_⟩
    intro hne
    exact FanRefinement.OneBitFanFaceDependency.fanFace
      r.1.1.1 H r.1.2 r.2 hface hne
  exact ⟨G, hG, hdependency, hdepC, hdepD, hfaceC, hfaceD, hbase,
    H, hH, ⟨(by simpa [e] using hHy), hHtasks⟩,
    selected, offset, _, hbarrier⟩

/-- End-to-end local atlas step: a compact wall-chart cover selects one inward wall on each
nonempty one-bit patch, and the selected barriers then glue over any finite clipped common face.
This composes the compact-chart-to-tile argument with Craciun v3's restricted blueprint step. -/
theorem Network.exists_restrictedOneBitFiberPatch_finite_overlap_glue_of_wallChart
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε δwall δcoord η tolerance : ℝ} (hε : 0 < ε)
    (hchart : ∀ y ∈ K, ∃ wall ∈ t, ∀ q ∈ Metric.ball y δwall,
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (himage : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ψ '' (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2) ⊆ K)
    (hmapDiam : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ x ∈ facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2,
      ∀ y ∈ facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2,
      dist x y < δcoord → dist (ψ x) (ψ y) < δwall)
    (hprojectedSmall : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ baseTile p.1, ∀ b ∈ baseTile p.1, dist a b < η)
    (hendpointVariation : ∀ p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1),
      ∀ a ∈ baseTile p.1, ∀ b ∈ baseTile p.1, dist a b < η →
        dist
          (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
            lower upper p.2.succ a)
          (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpoint
            lower upper p.2.succ b) < tolerance)
    (hηsmall : η < δcoord) (hbudget : epsilon + tolerance < δcoord)
    (hδcoord : 0 < δcoord)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (tailHead : (EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ)
    (tail : List ((EuclideanSpace ℝ S →L[ℝ] ℝ) × ℝ))
    (p : Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1))
    (ps : List (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)))
    {q : EuclideanSpace ℝ S}
    (hp : q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2))
    (hps : ∀ r ∈ ps, q ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile r.1) lower upper r.2)) :
    ∃ selected : (Σ i : ι,
      Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → Option K,
      ∃ offset : (Σ i : ι,
        Fin ((cover.restrict_to_closedDomain domain hdomain).tiling.subdivisionCount + 1)) → ℝ,
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothMaxList
            (SmoothBarrierGluing.smoothWallList
              ((selected p).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset p)
              (tailHead :: tail))
            (ps.map (fun r => SmoothBarrierGluing.smoothWallList
              ((selected r).elim tailHead.1 (fun wall => innerSL ℝ (z wall).1), offset r)
              (tailHead :: tail)))) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) ≤ 0 := by
  obtain ⟨selected, _, hlabels, hselected⟩ := N.exists_oneBitFiberPatchWallSelection
    κ cover ψ z t hchart himage hmapDiam
    hprojectedSmall hendpointVariation hηsmall hbudget hδcoord
  obtain ⟨offset, hglue⟩ := N.exists_restrictedOneBitFiberPatch_finite_overlap_glue
    κ cover domain hdomain ψ hψ z t hε
    selected hselected hlabels tailHead tail p ps hp hps
  exact ⟨selected, offset, hglue⟩

/-- Craciun v3, §7.4.3: any two labels selected on restricted tiles are simultaneously inward on
their overlap, including overlaps from degenerate fibers. Consequently their two-wall smooth
maximum descends there. This is the pairwise compatibility statement used when assembling the
tilewise barriers across the full face-patch complex. -/
theorem Network.overlapping_oneBitFiberPatchWalls_glue
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (p r : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    (wallP wallR : K)
    (hwP : selected p = some wallP) (hwR : selected r = some wallR)
    {q : EuclideanSpace ℝ S}
    (hq : q ∈ ψ ''
      ((facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2) ∩
        (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile r.1) lower upper r.2))) :
    wallP ∈ t ∧ wallR ∈ t ∧
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            (innerSL ℝ (z wallP).1, 0)
            [(innerSL ℝ (z wallR).1, 0)]) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) < 0 := by
  rcases hq with ⟨x, ⟨hxP, hxR⟩, rfl⟩
  have hspecP := hselected p wallP hwP
  have hspecR := hselected r wallR hwR
  have hinP : ε < ⟪(z wallP).1,
      toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))⟫_ℝ :=
    hspecP.2 _ ⟨x, hxP, rfl⟩
  have hinR : ε < ⟪(z wallR).1,
      toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))⟫_ℝ :=
    hspecR.2 _ ⟨x, hxR, rfl⟩
  have hhead : ε ≤ innerSL ℝ (z wallP).1
      (toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))) := by
    simpa only [innerSL_apply_apply] using le_of_lt hinP
  have htail : ∀ Mb ∈ [(innerSL ℝ (z wallR).1, (0 : ℝ))],
      ε ≤ Mb.1 (toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))) := by
    intro Mb hMb
    have hMb' : Mb = (innerSL ℝ (z wallR).1, (0 : ℝ)) := by simpa using hMb
    rw [hMb']
    simpa only [innerSL_apply_apply] using le_of_lt hinR
  obtain ⟨D, hD, hDmargin⟩ := SmoothBarrierGluing.smoothWallList_descends_strictly
    (X := fun q : EuclideanSpace ℝ S =>
      toEuclid (N.massActionVectorField κ (toEuclid.symm q)))
    (x := ψ x) (ε := ε)
    (innerSL ℝ (z wallP).1, (0 : ℝ)) [(innerSL ℝ (z wallR).1, (0 : ℝ))]
    hhead htail
  refine ⟨hspecP.1, hspecR.1, D, ?_, ?_⟩
  · simpa using hD
  · exact lt_of_le_of_lt hDmargin (neg_neg_of_pos hε)

/-- A selected wall for a restricted one-bit tile remains inward at its Craciun midpoint
representative whenever the parent patch is the corresponding full fiber band. The geometric
incidence lemma places the representative in the very restricted patch on which wall selection
was proved. -/
theorem Network.selected_oneBitFiberPatchWall_inward_at_center
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (hfaceEq : facePatch = CRNT.ZeroSeparatingInduction.projectionFiberBand base
      (fun y => some (lower y)) (fun y => some (upper y)))
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ}
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    {y : Fin n → ℝ} (hy : y ∈ baseTile p.1) (wall : K)
    (hwall : selected p = some wall) :
    wall ∈ t ∧ ε < ⟪(z wall).1,
      toEuclid (N.massActionVectorField κ
        (toEuclid.symm (ψ (Fin.snoc y (cover.tiling.tile_center p.2 y)))))⟫_ℝ := by
  have hpatch := cover.center_lift_mem_band_patch hfaceEq horder p hy
  have hcenter : ψ (Fin.snoc y (cover.tiling.tile_center p.2 y)) ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2) :=
    ⟨Fin.snoc y (cover.tiling.tile_center p.2 y), hpatch, rfl⟩
  have hwallSpec := hselected p wall hwall
  exact ⟨hwallSpec.1, hwallSpec.2 _ hcenter⟩

/-- Craciun v3, §7.4.3, Step 2 followed by the local wall selection: every nonempty restricted
tile has an actual face-patch basepoint, the basepoint projects into the corresponding lower tile,
and the tile's selected toric wall points strictly inward at that point. -/
theorem Network.exists_oneBitFiberPatchInwardBasepoint
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ}
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    (hne : (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
      (baseTile p.1) lower upper p.2).Nonempty)
    (hselectedNonempty : ∃ wall, selected p = some wall) :
    ∃ wall x, selected p = some wall ∧
      x ∈ facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2 ∧
      CRNT.ZeroSeparatingInduction.forgetLastCoordinate n x ∈ baseTile p.1 ∧
      wall ∈ t ∧ ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))⟫_ℝ := by
  obtain ⟨wall, hwall⟩ := hselectedNonempty
  obtain ⟨x, hx, hprojected⟩ := cover.exists_restricted_tile_basepoint_incidence p hne
  have hwallSpec := hselected p wall hwall
  have himage : ψ x ∈ ψ ''
      (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2) := ⟨x, hx, rfl⟩
  exact ⟨wall, x, hwall, hx, hprojected, hwallSpec.1, hwallSpec.2 _ himage⟩

/-- Craciun v3, §8 Step 1 followed by the local inward-wall condition: clipping a one-bit
blueprint to a closed domain preserves the tile-to-base incidence, and a wall selected on that
clipped tile is strictly inward at an actual point of the clipped tile. -/
theorem Network.exists_restrictedOneBitFiberPatchInwardBasepoint
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ}
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (p : Σ i : ι, Fin (cover.tiling.subdivisionCount + 1))
    (hne : ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2).Nonempty)
    (hselectedNonempty : ∃ wall, selected p = some wall) :
    ∃ wall x, selected p = some wall ∧
      x ∈ (facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2 ∧
      x ∈ domain ∧
      CRNT.ZeroSeparatingInduction.forgetLastCoordinate n x ∈ baseTile p.1 ∧
      wall ∈ t ∧ ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm (ψ x)))⟫_ℝ := by
  obtain ⟨wall, hwall⟩ := hselectedNonempty
  obtain ⟨x, hx, hdomain_x, hprojected⟩ :=
    cover.exists_restrictedDomain_tile_basepoint_incidence domain hdomain p hne
  have hwallSpec := hselected p wall hwall
  have himage : ψ x ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2) := ⟨x, hx, rfl⟩
  exact ⟨wall, x, hwall, hx, hdomain_x, hprojected, hwallSpec.1, hwallSpec.2 _ himage⟩

/-- A nonempty shared seam between two clipped neighboring patches supplies a lower-dimensional
basepoint whose endpoint lift lies in the clipped face. The two selected tile walls are both
strictly inward at that lift, so the compatibility data survives restriction to the projective
domain. -/
theorem Network.exists_restrictedAdjacentOneBitFiberPatchWalls_inward_on_seam
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (domain : Set (Fin (n + 1) → ℝ)) (hdomain : IsClosed domain)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ}
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (wall₀ wall₁ : K)
    (hwall₀ : selected ⟨i, k.castSucc⟩ = some wall₀)
    (hwall₁ : selected ⟨j, k.succ⟩ = some wall₁)
    (hne : (((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile i) lower upper k.castSucc) ∩
      ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile j) lower upper k.succ)).Nonempty) :
    ∃ y, y ∈ baseTile i ∩ baseTile j ∧
      ε < ⟪(z wall₀).1, toEuclid (N.massActionVectorField κ
        (toEuclid.symm (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y))))⟫_ℝ ∧
      ε < ⟪(z wall₁).1, toEuclid (N.massActionVectorField κ
        (toEuclid.symm (ψ (CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y))))⟫_ℝ := by
  obtain ⟨y, hy, hface, _⟩ := cover.exists_restrictedDomain_adjacent_seam_basepoint
    domain hdomain i j horder k hne
  let x := CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
    lower upper k.succ.castSucc y
  let restricted := cover.restrict_to_closedDomain domain hdomain
  have hseam := restricted.adjacent_base_tiles_share_seam i j horder k
  have hxSeam : x ∈
      ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile i) lower upper k.castSucc) ∩
      ((facePatch ∩ domain) ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile j) lower upper k.succ) := by
    have hxGraph : x ∈ (facePatch ∩ domain) ∩
        (fun z : Fin n → ℝ =>
          CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc z) '' (baseTile i ∩ baseTile j) := by
      refine ⟨hface, y, hy, ?_⟩
      rfl
    have hseamAt := congrArg (fun s : Set (Fin (n + 1) → ℝ) => x ∈ s) hseam
    exact hseamAt.mpr hxGraph
  have himage₀ : ψ x ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile i) lower upper k.castSucc) := ⟨x, hxSeam.1, rfl⟩
  have himage₁ : ψ x ∈ ψ '' ((facePatch ∩ domain) ∩
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile j) lower upper k.succ) := ⟨x, hxSeam.2, rfl⟩
  exact ⟨y, hy, (hselected ⟨i, k.castSucc⟩ wall₀ hwall₀).2 _ himage₀,
    (hselected ⟨j, k.succ⟩ wall₁ hwall₁).2 _ himage₁⟩

/-- Adjacent fiber strips meet on their shared endpoint graph, and both selected tile walls remain
strictly inward at every point of that seam. This is the wall-orientation compatibility needed
when the Case 1.2 tile boundaries are assembled as a piecewise surface. -/
theorem Network.adjacent_oneBitFiberPatchWalls_inward_on_seam
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ}
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (wall₀ wall₁ : K)
    (hwall₀ : selected ⟨i, k.castSucc⟩ = some wall₀)
    (hwall₁ : selected ⟨j, k.succ⟩ = some wall₁)
    {q : EuclideanSpace ℝ S}
    (hq : q ∈ ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j))) :
    wall₀ ∈ t ∧ wall₁ ∈ t ∧
      ε < ⟪(z wall₀).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ ∧
      ε < ⟪(z wall₁).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ := by
  let patch₀ := facePatch ∩
    CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
      (baseTile i) lower upper k.castSucc
  let patch₁ := facePatch ∩
    CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
      (baseTile j) lower upper k.succ
  have hseam := cover.adjacent_base_tiles_share_seam i j horder k
  have hseam' : patch₀ ∩ patch₁ = facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j) := by
    simpa only [patch₀, patch₁] using hseam
  have hq₀ : q ∈ ψ '' patch₀ := by
    rcases hq with ⟨x, hx, rfl⟩
    have hxOverlap : x ∈ patch₀ ∩ patch₁ := by
      change x ∈ (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile i) lower upper k.castSucc) ∩
        (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile j) lower upper k.succ)
      rw [hseam']
      exact hx
    exact ⟨x, hxOverlap.1, rfl⟩
  have hq₁ : q ∈ ψ '' patch₁ := by
    rcases hq with ⟨x, hx, rfl⟩
    have hxOverlap : x ∈ patch₀ ∩ patch₁ := by
      change x ∈ (facePatch ∩
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile i) lower upper k.castSucc) ∩
        (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
          (baseTile j) lower upper k.succ)
      rw [hseam']
      exact hx
    exact ⟨x, hxOverlap.2, rfl⟩
  have hspec₀ := hselected ⟨i, k.castSucc⟩ wall₀ hwall₀
  have hspec₁ := hselected ⟨j, k.succ⟩ wall₁ hwall₁
  exact ⟨hspec₀.1, hspec₁.1, hspec₀.2 q hq₀, hspec₁.2 q hq₁⟩

/-- On a positive shared seam, the two selected tile walls are active network walls as well as
strictly inward directions. This is the wall-activity certificate needed when the local seam data
is promoted to the finite active-wall family used by the zero-separating surface theorem. -/
theorem Network.adjacent_oneBitFiberPatchWalls_active_on_seam
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (hwr : N.WeaklyReversible) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (wall₀ wall₁ : K)
    (hwall₀ : selected ⟨i, k.castSucc⟩ = some wall₀)
    (hwall₁ : selected ⟨j, k.succ⟩ = some wall₁)
    {q : EuclideanSpace ℝ S}
    (hq : q ∈ ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j)))
    (hpositive : Concentration.Positive (toEuclid.symm q)) :
    N.ActiveWall (toEuclid.symm (z wall₀).1) ∧
      N.ActiveWall (toEuclid.symm (z wall₁).1) := by
  obtain ⟨_, _, hleft, hright⟩ := N.adjacent_oneBitFiberPatchWalls_inward_on_seam
    κ cover ψ z t selected hselected i j horder k wall₀ wall₁ hwall₀ hwall₁ hq
  constructor
  · apply hwr.activeWall_of_positive_toricField_pairing κ hpositive
    have hstrict := lt_trans hε hleft
    simpa [Network.toricMassActionField] using hstrict
  · apply hwr.activeWall_of_positive_toricField_pairing κ hpositive
    have hstrict := lt_trans hε hright
    simpa [Network.toricMassActionField] using hstrict

/-- The two inward wall labels on a compact shared seam admit a common smooth barrier there.
The seam compactness comes from the one-bit blueprint, while the strict inward inequalities on
both incident tiles make the two-wall smooth maximum decrease along the mass-action field. This
is the analytic gluing datum for crossing a Case 1.2 tile seam. -/
theorem Network.exists_adjacent_oneBitFiberPatch_seam_smoothBarrier
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (hwr : N.WeaklyReversible) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (wall₀ wall₁ : K)
    (hwall₀ : selected ⟨i, k.castSucc⟩ = some wall₀)
    (hwall₁ : selected ⟨j, k.succ⟩ = some wall₁)
    (hseamNonempty : (ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j))).Nonempty)
    (hpositive : ∀ q ∈ ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j)),
      Concentration.Positive (toEuclid.symm q)) :
    N.ActiveWall (toEuclid.symm (z wall₀).1) ∧
    N.ActiveWall (toEuclid.symm (z wall₁).1) ∧
    IsCompact (ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j))) ∧
    (∀ q ∈ ψ '' (facePatch ∩
      (fun y : Fin n → ℝ =>
        CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
          lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j)),
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            (innerSL ℝ (z wall₀).1, 0)
            [(innerSL ℝ (z wall₁).1, 0)]) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) < 0) := by
  let seam : Set (Fin (n + 1) → ℝ) := facePatch ∩
    (fun y : Fin n → ℝ =>
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
        lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j)
  have hseamCompact : IsCompact (ψ '' seam) :=
    (cover.adjacent_base_tiles_shared_seam_compact i j horder k).image hψ
  obtain ⟨q₀, hq₀⟩ := hseamNonempty
  have hactive := N.adjacent_oneBitFiberPatchWalls_active_on_seam
    hwr κ cover ψ z t hε selected hselected i j horder k wall₀ wall₁
    hwall₀ hwall₁ hq₀ (hpositive q₀ hq₀)
  have hwall : ∀ q ∈ ψ '' seam,
      ε < ⟪(z wall₀).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ ∧
      ε < ⟪(z wall₁).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ := by
    intro q hq
    exact (N.adjacent_oneBitFiberPatchWalls_inward_on_seam κ cover ψ z t
      selected hselected i j horder k wall₀ wall₁ hwall₀ hwall₁ hq).2.2
  have hhead : ∀ q ∈ ψ '' seam,
      ε ≤ innerSL ℝ (z wall₀).1
        (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) := by
    intro q hq
    simpa only [innerSL_apply_apply] using le_of_lt (hwall q hq).1
  have htail : ∀ Mb ∈ [(innerSL ℝ (z wall₁).1, (0 : ℝ))],
      ∀ q ∈ ψ '' seam,
        ε ≤ Mb.1 (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) := by
    intro Mb hMb q hq
    have hMb' : Mb = (innerSL ℝ (z wall₁).1, (0 : ℝ)) := by simpa using hMb
    rw [hMb']
    simpa only [innerSL_apply_apply] using le_of_lt (hwall q hq).2
  refine ⟨hactive.1, hactive.2, hseamCompact, ?_⟩
  intro q hq
  obtain ⟨D, hD, hDmargin⟩ := SmoothBarrierGluing.smoothWallList_descends_strictly
    (X := fun q : EuclideanSpace ℝ S =>
      toEuclid (N.massActionVectorField κ (toEuclid.symm q)))
    (x := q) (ε := ε)
    (innerSL ℝ (z wall₀).1, (0 : ℝ)) [(innerSL ℝ (z wall₁).1, (0 : ℝ))]
    (hhead q hq) (fun Mb hMb => htail Mb hMb q hq)
  exact ⟨D, hD, lt_of_le_of_lt hDmargin (neg_neg_of_pos hε)⟩

/-- Craciun v3, §7.4.3: the two wall labels incident to a compact tile seam remain inward on an
open collar of that seam. Compactness promotes the strict seam inequalities to a single geometric
neighborhood radius; on the whole collar their smooth maximum still strictly decreases along the
toric field. This gives an actual overlap region for the neighboring tile barriers to glue across.
-/
theorem Network.exists_adjacent_oneBitFiberPatch_seam_barrier_collar
    {n : ℕ} {ι : Type*} [Fintype ι]
    (N : Network S) (κ : N.RateConstants)
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {lower upper : (Fin n → ℝ) → ℝ}
    {epsilon : ℝ}
    (cover : CRNT.ZeroSeparatingInduction.CompactOneBitFiberPatchCover
      facePatch base baseTile lower upper epsilon)
    (ψ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ S) (hψ : Continuous ψ)
    {K : Set (EuclideanSpace ℝ S)} (z : K → N.euclideanStoichSubspace)
    (t : Finset K) {ε : ℝ} (hε : 0 < ε)
    (selected : (Σ i : ι, Fin (cover.tiling.subdivisionCount + 1)) → Option K)
    (hselected : ∀ p wall, selected p = some wall → wall ∈ t ∧ ∀ q ∈
      ψ '' (facePatch ∩ CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionTile
        (baseTile p.1) lower upper p.2),
      ε < ⟪(z wall).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ)
    (i j : ι)
    (horder : ∀ y ∈ baseTile i ∩ baseTile j, lower y ≤ upper y)
    (k : Fin cover.tiling.subdivisionCount)
    (wall₀ wall₁ : K)
    (hwall₀ : selected ⟨i, k.castSucc⟩ = some wall₀)
    (hwall₁ : selected ⟨j, k.succ⟩ = some wall₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Metric.thickening δ
        (ψ '' (facePatch ∩ (fun y : Fin n → ℝ =>
          CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
            lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j))),
      (∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList
            (innerSL ℝ (z wall₀).1, 0)
            [(innerSL ℝ (z wall₁).1, 0)]) D q ∧
        D (toEuclid (N.massActionVectorField κ (toEuclid.symm q))) < 0) ∧
      (ε / 2 < ⟪(z wall₀).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ ∧
       ε / 2 < ⟪(z wall₁).1,
        toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ) := by
  let seam : Set (Fin (n + 1) → ℝ) := facePatch ∩
    (fun y : Fin n → ℝ =>
      CRNT.ZeroSeparatingInduction.projectionFiberSubdivisionEndpointGraphPoint
        lower upper k.succ.castSucc y) '' (baseTile i ∩ baseTile j)
  let seamImage : Set (EuclideanSpace ℝ S) := ψ '' seam
  let X : EuclideanSpace ℝ S → EuclideanSpace ℝ S := fun q =>
    toEuclid (N.massActionVectorField κ (toEuclid.symm q))
  let f₀ : EuclideanSpace ℝ S → ℝ := fun q => innerSL ℝ (z wall₀).1 (X q)
  let f₁ : EuclideanSpace ℝ S → ℝ := fun q => innerSL ℝ (z wall₁).1 (X q)
  have hsection : IsCompact seamImage := by
    exact (cover.adjacent_base_tiles_shared_seam_compact i j horder k).image hψ
  have hseamInward : ∀ q ∈ seamImage, ε < f₀ q ∧ ε < f₁ q := by
    intro q hq
    have h := N.adjacent_oneBitFiberPatchWalls_inward_on_seam κ cover ψ z t
      selected hselected i j horder k wall₀ wall₁ hwall₀ hwall₁ hq
    simpa [f₀, f₁, X, innerSL_apply_apply] using h.2.2
  have hX : Continuous X := by
    exact (LinearMap.continuous_of_finiteDimensional
      (toEuclid (ι := S)).toLinearMap).comp
        ((Network.continuous_massActionVectorField N κ).comp
          (LinearMap.continuous_of_finiteDimensional
            (toEuclid (ι := S)).symm.toLinearMap))
  have hf₀ : Continuous f₀ := by
    exact (innerSL ℝ (z wall₀).1).continuous.comp hX
  have hf₁ : Continuous f₁ := by
    exact (innerSL ℝ (z wall₁).1).continuous.comp hX
  let good : Set (EuclideanSpace ℝ S) :=
    {q | ε / 2 < f₀ q ∧ ε / 2 < f₁ q}
  have hgoodOpen : IsOpen good := by
    exact (isOpen_Ioi.preimage hf₀).inter (isOpen_Ioi.preimage hf₁)
  have hsectionGood : seamImage ⊆ good := by
    intro q hq
    have h := hseamInward q hq
    change ε / 2 < f₀ q ∧ ε / 2 < f₁ q
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨δ, hδ, hcollar⟩ := hsection.exists_thickening_subset_open hgoodOpen hsectionGood
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  have hgood : q ∈ good := hcollar hq
  change ε / 2 < f₀ q ∧ ε / 2 < f₁ q at hgood
  have hhead : ε / 2 ≤ innerSL ℝ (z wall₀).1 (X q) := le_of_lt hgood.1
  have htail : ∀ Mb ∈ [(innerSL ℝ (z wall₁).1, (0 : ℝ))],
      ε / 2 ≤ Mb.1 (X q) := by
    intro Mb hMb
    have hMb' : Mb = (innerSL ℝ (z wall₁).1, (0 : ℝ)) := by simpa using hMb
    rw [hMb']
    exact le_of_lt hgood.2
  obtain ⟨D, hD, hDmargin⟩ := SmoothBarrierGluing.smoothWallList_descends_strictly
    (X := X) (x := q) (ε := ε / 2)
    (innerSL ℝ (z wall₀).1, (0 : ℝ)) [(innerSL ℝ (z wall₁).1, (0 : ℝ))]
    hhead htail
  refine ⟨⟨D, ?_, ?_⟩, ?_⟩
  · simpa [X] using hD
  · simpa [X] using lt_of_le_of_lt hDmargin (neg_neg_of_pos (half_pos hε))
  · simpa [f₀, f₁, X, innerSL_apply_apply] using hgood

/-- A compact patch can be covered by finitely many small balls, each carrying one fixed
inward wall on the entire ball. The radius is chosen so each patch has diameter below the local
chart radius. -/
theorem Network.exists_finite_negativeLogWall_patch_cover
    (N : Network S) (κ : N.RateConstants)
    {K : Set (EuclideanSpace ℝ S)} (hK : IsCompact K)
    (z : K → N.euclideanStoichSubspace) (t : Finset K) {ε δ : ℝ}
    (hδ : 0 < δ)
    (hcover : ∀ y ∈ K, ∃ p ∈ t, ∀ q ∈ Metric.ball y δ,
      ε < ⟪(z p).1, toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ) :
    ∃ C : Finset K,
      K ⊆ ⋃ c ∈ C, Metric.ball c.1 (δ / 3) ∧
      (∀ c ∈ C, ∃ p ∈ t, ∀ q ∈ Metric.ball c.1 (δ / 3),
        ε < ⟪(z p).1, toEuclid (N.massActionVectorField κ (toEuclid.symm q))⟫_ℝ) ∧
      (∀ c ∈ C, ∀ x ∈ Metric.ball c.1 (δ / 3), ∀ y ∈ Metric.ball c.1 (δ / 3),
        dist x y < δ) := by
  let U : EuclideanSpace ℝ S → Set (EuclideanSpace ℝ S) :=
    fun x => Metric.ball x (δ / 3)
  have hopen : ∀ x ∈ K, IsOpen (U x) := by
    intro x hx
    exact Metric.isOpen_ball
  have hmem : ∀ x ∈ K, x ∈ U x := by
    intro x hx
    exact Metric.mem_ball_self (div_pos hδ (by norm_num))
  obtain ⟨C, hCcover⟩ := SmoothBarrierGluing.exists_finite_chart_centers hK U hopen hmem
  refine ⟨C, ?_, ?_, ?_⟩
  · simpa [U] using hCcover
  · intro c hc
    obtain ⟨p, hp, hchart⟩ := hcover c.1 c.2
    refine ⟨p, hp, ?_⟩
    intro q hq
    apply hchart q
    rw [Metric.mem_ball] at hq ⊢
    exact lt_of_lt_of_le hq (by nlinarith [hδ])
  · intro c hc x hx y hy
    rw [Metric.mem_ball] at hx hy
    calc
      dist x y ≤ dist x c.1 + dist c.1 y := dist_triangle x c.1 y
      _ < δ / 3 + δ / 3 := add_lt_add hx (by simpa [dist_comm] using hy)
      _ < δ := by linarith


/-- **Finite active-wall toric field glues with one strict derivative margin.**  The common compact
wall margin supplied by weak reversibility feeds directly into `smoothWallList_descends_strictly`:
for arbitrary affine offsets, the log-sum-exp barrier built from a finite nonempty active-wall list
has derivative at most `-ε` along the genuine toric mass-action field at every point of the compact
positive section. -/
theorem Network.WeaklyReversible.exists_uniform_smooth_toric_wallList_descent_on_compact
    {N : Network S} (hwr : N.WeaklyReversible) (κ : N.RateConstants)
    {K : Set (EuclideanSpace ℝ S)} (hK : IsCompact K) (hne : K.Nonempty)
    (n : S → ℝ) (a : ℝ) (ns : List ((S → ℝ) × ℝ))
    (hactive : N.ActiveWall n)
    (hactives : ∀ ma ∈ ns, N.ActiveWall ma.1)
    (hpos : ∀ p ∈ K, Concentration.Positive (toEuclid.symm p))
    (hinward : ∀ m ∈ n :: ns.map Prod.fst, ∀ r : N.R,
      0 ≤ ⟪toEuclid m, toEuclid (N.reactionVector r)⟫_ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K,
      ∃ D : EuclideanSpace ℝ S →L[ℝ] ℝ,
        HasFDerivAt
          (SmoothBarrierGluing.smoothWallList (innerSL ℝ (toEuclid n), a)
            (ns.map (fun ma => (innerSL ℝ (toEuclid ma.1), ma.2)))) D p ∧
        D (N.toricMassActionField κ p) ≤ -ε := by
  have hacts : ∀ m ∈ ns.map Prod.fst, N.ActiveWall m := by
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨ma, hma, rfl⟩ := hm
    exact hactives ma hma
  obtain ⟨ε, hε, hn, hns⟩ :=
    hwr.exists_uniform_toric_activeWallList_margin_on_compact κ hK hne n
      (ns.map Prod.fst) hactive hacts hpos hinward
  refine ⟨ε, hε, ?_⟩
  intro p hp
  apply SmoothBarrierGluing.smoothWallList_descends_strictly
  · simpa only [innerSL_apply_apply] using hn p hp
  · intro Mb hMb
    rw [List.mem_map] at hMb
    obtain ⟨ma, hma, rfl⟩ := hMb
    simpa only [innerSL_apply_apply] using hns ma.1 (by
      rw [List.mem_map]
      exact ⟨ma, hma, rfl⟩) p hp


/-- **Compact-band toric zero-separating surface.** A finite nonempty active-wall family whose
log-sum-exp band is contained in a compact positive section yields a genuine zero-separating surface
for the toric mass-action field.  This packages weak-reversibility strictness, simultaneous compact
margin extraction, smooth finite gluing, and metric separation into the exact surface interface. -/
theorem Network.WeaklyReversible.zeroSeparatingSurfaceExists_toric_activeWallList_of_compact_band
    {N : Network S} (hwr : N.WeaklyReversible) (κ : N.RateConstants)
    {K : Set (EuclideanSpace ℝ S)} (hK : IsCompact K) (hne : K.Nonempty)
    (n : S → ℝ) (a : ℝ) (ns : List ((S → ℝ) × ℝ))
    (hactive : N.ActiveWall n) (hactives : ∀ ma ∈ ns, N.ActiveWall ma.1)
    (hpos : ∀ p ∈ K, Concentration.Positive (toEuclid.symm p))
    (hinward : ∀ m ∈ n :: ns.map Prod.fst, ∀ r : N.R,
      0 ≤ ⟪toEuclid m, toEuclid (N.reactionVector r)⟫_ℝ)
    {x₀ : EuclideanSpace ℝ S} {c δ r : ℝ} (hδ : 0 < δ)
    (hband : ∀ y, c - δ ≤ SmoothBarrierGluing.smoothWallList (innerSL ℝ (toEuclid n), a)
          (ns.map (fun ma => (innerSL ℝ (toEuclid ma.1), ma.2))) y →
        SmoothBarrierGluing.smoothWallList (innerSL ℝ (toEuclid n), a)
          (ns.map (fun ma => (innerSL ℝ (toEuclid ma.1), ma.2))) y ≤ c + δ → y ∈ K)
    (hstart : SmoothBarrierGluing.smoothWallList (innerSL ℝ (toEuclid n), a)
      (ns.map (fun ma => (innerSL ℝ (toEuclid ma.1), ma.2))) x₀ ≤ c)
    (hL : ‖innerSL ℝ (toEuclid n)‖ ≤ 1) (hr : 0 < r) (hac : c + r ≤ a) :
    DifferentialInclusion.ZeroSeparatingSurfaceExists (N.toricMassActionField κ) x₀  := by
  have hacts : ∀ m ∈ ns.map Prod.fst, N.ActiveWall m := by
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨ma, hma, rfl⟩ := hm
    exact hactives ma hma
  obtain ⟨ε, hε, hn, hns⟩ :=
    hwr.exists_uniform_toric_activeWallList_margin_on_compact κ hK hne n
      (ns.map Prod.fst) hactive hacts hpos hinward
  apply SmoothBarrierGluing.zeroSeparatingSurfaceExists_smoothWallList_of_band
      (La := (innerSL ℝ (toEuclid n), a))
      (walls := ns.map (fun ma => (innerSL ℝ (toEuclid ma.1), ma.2))) hδ
  · intro y hlo hhi
    have hy := hband y hlo hhi
    exact le_trans hε.le (by simpa only [innerSL_apply_apply] using hn y hy)
  · intro Mb hMb y hlo hhi
    rw [List.mem_map] at hMb
    obtain ⟨ma, hma, rfl⟩ := hMb
    have hy := hband y hlo hhi
    exact le_trans hε.le (by simpa only [innerSL_apply_apply] using hns ma.1 (by
      rw [List.mem_map]; exact ⟨ma, hma, rfl⟩) y hy)
  · exact hstart
  · exact hL
  · exact hr
  · exact hac

end CRNT
