import CRNT.Geometry.FanRefinement.Core

namespace CRNT

namespace FanRefinement

open scoped InnerProductSpace
open CRNT.Faithful ZeroSeparatingInduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Append a zero as a continuous linear map in the Euclidean coordinate model. -/
noncomputable def appendZeroEuclidean (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let sourceEquiv := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  let targetEquiv := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let g := sourceEquiv.symm.toLinearMap.comp
    ((appendZeroCoordinate n).comp targetEquiv.toLinearMap)
  exact ⟨g, g.continuous_of_finiteDimensional⟩

/-- The final coordinate unit vector in Euclidean coordinates. -/
noncomputable def lastBasisEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := by
  let sourceEquiv := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  exact sourceEquiv.symm (Fin.lastCases 1 (fun _ : Fin n => 0))

theorem forgetLast_appendZeroEuclidean (n : ℕ) :
    (forgetLastEuclidean n).comp (appendZeroEuclidean n) = ContinuousLinearMap.id ℝ _ := by
  ext y i
  simp [forgetLastEuclidean, appendZeroEuclidean, appendZeroCoordinate, forgetLastCoordinate,
    LinearMap.comp_apply, Fin.snoc_castSucc]

theorem forgetLast_decomposeEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ t : ℝ, x = appendZeroEuclidean n (forgetLastEuclidean n x) + t • lastBasisEuclidean n := by
  let sourceEquiv := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  refine ⟨sourceEquiv x (Fin.last n), ?_⟩
  apply sourceEquiv.injective
  rw [sourceEquiv.map_add, sourceEquiv.map_smul]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendZeroEuclidean, appendZeroCoordinate, forgetLastEuclidean,
      forgetLastCoordinate, lastBasisEuclidean, sourceEquiv, Fin.snoc_last]
  · simp [appendZeroEuclidean, appendZeroCoordinate, forgetLastEuclidean,
      forgetLastCoordinate, lastBasisEuclidean, sourceEquiv, Fin.snoc_castSucc]



theorem forgetLast_lastBasis_eq_zero (n : ℕ) :
    forgetLastEuclidean n (lastBasisEuclidean n) = 0 := by
  ext i
  simp [forgetLastEuclidean, lastBasisEuclidean, forgetLastCoordinate,
    WithLp.linearEquiv]


theorem linearImageFamily_forgetLast_hasDualFGCells {n : ℕ}
    (G : Fan (EuclideanSpace ℝ (Fin (n + 1)))) (hG : HasDualFGCells G) :
    HasDualFGCells (linearImageFamily (forgetLastEuclidean n) G) := by
  apply linearImageFamily_hasDualFGCells_of_oneDimensionalFibers
    (forgetLastEuclidean n) (appendZeroEuclidean n) (lastBasisEuclidean n)
  · intro y
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) => L y) (forgetLast_appendZeroEuclidean n)
    simpa using h
  · exact forgetLast_lastBasis_eq_zero n
  · exact forgetLast_decomposeEuclidean n
  · exact hG

/-- The signed half-space normals describing one cell of a central hyperplane arrangement.
Normals in `P` impose nonnegative inner products, normals in `N` impose nonpositive inner
products, and normals in neither set occur with both signs and impose equality. -/
noncomputable def signCellNormals [DecidableEq E] (T P N : Finset E) : Finset E := by
  classical
  exact (P ∪ N.image (fun a => -a)) ∪
    ((T \ (P ∪ N)) ∪ (T \ (P ∪ N)).image (fun a => -a))

/-- A closed cone cut out by the sign constraints for a finite family of central hyperplanes. -/
noncomputable def signCell [CompleteSpace E] [DecidableEq E]
    (T P N : Finset E) : ProperCone ℝ E := by
  classical
  exact coneDual (signCellNormals T P N : Set E)

/-- Membership in a signed arrangement cell is exactly its intended weak sign/equality pattern. -/
theorem mem_signCell [CompleteSpace E] [DecidableEq E] {T P N : Finset E} {x : E} :
    x ∈ signCell T P N ↔
      (∀ a ∈ P, 0 ≤ ⟪a, x⟫_ℝ) ∧
      (∀ a ∈ N, 0 ≤ ⟪-a, x⟫_ℝ) ∧
      (∀ a ∈ T \ (P ∪ N), ⟪a, x⟫_ℝ = 0) := by
  classical
  simp [signCell, signCellNormals, mem_coneDual]
  constructor
  · intro h
    have hfull : ∀ y : E,
        (y ∈ P ∨ -y ∈ N ∨
          (y ∈ T ∧ y ∉ P ∧ y ∉ N) ∨ (-y ∈ T ∧ -y ∉ P ∧ -y ∉ N)) →
        0 ≤ ⟪y, x⟫_ℝ := by
      intro y hy
      exact h hy
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact hfull a (Or.inl ha)
    · intro a ha
      simpa [inner_neg_left] using hfull (-a) (Or.inr (Or.inl (by simpa using ha)))
    · intro a ha hPa hNa
      have hp := hfull a (Or.inr (Or.inr (Or.inl ⟨ha, hPa, hNa⟩)))
      have hn := hfull (-a) (Or.inr (Or.inr (Or.inr (by simpa using ⟨ha, hPa, hNa⟩))))
      have hn' : ⟪a, x⟫_ℝ ≤ 0 := by simpa [inner_neg_left] using hn
      nlinarith
  · rintro ⟨hP, hN, hZ⟩
    intro y hy
    rcases hy with hyP | hyN | hyZ | hyZneg
    · exact hP y hyP
    · simpa [inner_neg_left] using hN (-y) (by simpa using hyN)
    · rcases hyZ with ⟨hyT, hyP, hyN⟩
      have hzero := hZ y hyT hyP hyN
      rw [hzero]
    · rcases hyZneg with ⟨hyT, hyP, hyN⟩
      have hzero := hZ (-y) hyT hyP hyN
      have : ⟪y, x⟫_ℝ = 0 := by simpa using hzero
      rw [this]

/-- Interior membership in a finite dual cone is strict on every nonzero defining normal. -/
theorem inner_pos_of_mem_interior_finiteDual [CompleteSpace E]
    {S : Finset E} {x v : E} (hx : x ∈ interior (coneDual (S : Set E) : Set E))
    (hv : v ∈ S) (hvne : v ≠ 0) :
    0 < ⟪v, x⟫_ℝ := by
  have hxCone : x ∈ coneDual (S : Set E) := interior_subset hx
  have hnonneg : 0 ≤ ⟪v, x⟫_ℝ := (mem_coneDual.mp hxCone) hv
  by_contra hnot
  have hzero : ⟪v, x⟫_ℝ = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have hopen : IsOpen (interior (coneDual (S : Set E) : Set E)) := isOpen_interior
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hopen) x hx
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let δ : ℝ := r / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hr (mul_pos (by norm_num) hvnorm)
  let y : E := x + δ • (-v)
  have hdist : dist y x = δ * ‖v‖ := by
    have hsub : (x + δ • (-v)) - x = δ • (-v) := by abel
    rw [dist_eq_norm, show y = x + δ • (-v) from rfl, hsub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ, norm_neg]
  have hδnorm : δ * ‖v‖ = r / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hvnorm]
  have hdistlt : dist y x < r := by
    rw [hdist, hδnorm]
    linarith
  have hyball : y ∈ Metric.ball x r := by
    simpa only [Metric.mem_ball] using hdistlt
  have hyInterior : y ∈ interior (coneDual (S : Set E) : Set E) := hball hyball
  have hyCone : y ∈ coneDual (S : Set E) := interior_subset hyInterior
  have hynonneg : 0 ≤ ⟪v, y⟫_ℝ := (mem_coneDual.mp hyCone) hv
  have hinner : ⟪v, y⟫_ℝ = ⟪v, x⟫_ℝ - δ * ‖v‖ ^ 2 := by
    rw [show y = x + δ • (-v) from rfl, inner_add_right,
      real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hnegative : ⟪v, y⟫_ℝ < 0 := by
    rw [hinner, hzero]
    have hnormsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvnorm
    nlinarith
  exact (not_lt_of_ge hynonneg) hnegative

/-- The finite central hyperplane arrangement family consists of every disjoint choice of
nonnegative and nonpositive normals, with all remaining normals imposing equality. -/
noncomputable def hyperplaneArrangementFamily [CompleteSpace E] [DecidableEq E]
    (T : Finset E) : Fan E := by
  classical
  exact ((T.powerset.product T.powerset).filter (fun p => Disjoint p.1 p.2)).image
    (fun p => signCell T p.1 p.2)

/-- The sign cells of a finite central hyperplane arrangement cover the ambient space. -/
theorem hyperplaneArrangementFamily_covers [CompleteSpace E] [DecidableEq E]
    (T : Finset E) :
    (⋃ C ∈ hyperplaneArrangementFamily T, (C : Set E)) = Set.univ := by
  classical
  ext x
  constructor
  · intro _
    simp
  · intro _
    let P := T.filter (fun a => 0 ≤ ⟪a, x⟫_ℝ)
    let N := T.filter (fun a => ⟪a, x⟫_ℝ < 0)
    have hPsub : P ⊆ T := Finset.filter_subset _ _
    have hNsub : N ⊆ T := Finset.filter_subset _ _
    have hdis : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro a haP haN
      simp only [P, N, Finset.mem_filter] at haP haN
      linarith
    have hpair : (P, N) ∈
        ((T.powerset.product T.powerset).filter (fun p => Disjoint p.1 p.2)) := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mk_mem_product
          (Finset.mem_powerset.mpr hPsub) (Finset.mem_powerset.mpr hNsub)
      · exact hdis
    have hP : ∀ a ∈ P, 0 ≤ ⟪a, x⟫_ℝ := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have hN : ∀ a ∈ N, 0 ≤ ⟪-a, x⟫_ℝ := by
      intro a ha
      have hneg : ⟪a, x⟫_ℝ < 0 := (Finset.mem_filter.mp ha).2
      rw [inner_neg_left]
      linarith
    have hZ : ∀ a ∈ T \ (P ∪ N), ⟪a, x⟫_ℝ = 0 := by
      intro a ha
      have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
      have hNotUnion : a ∉ P ∪ N := (Finset.mem_sdiff.mp ha).2
      have haP : a ∉ P := by
        intro h
        exact hNotUnion (Finset.mem_union.mpr (Or.inl h))
      have haN : a ∉ N := by
        intro h
        exact hNotUnion (Finset.mem_union.mpr (Or.inr h))
      have hnotPos : ¬ 0 ≤ ⟪a, x⟫_ℝ := by
        intro h
        exact haP (Finset.mem_filter.mpr ⟨haT, h⟩)
      have hnotNeg : ¬ ⟪a, x⟫_ℝ < 0 := by
        intro h
        exact haN (Finset.mem_filter.mpr ⟨haT, h⟩)
      linarith
    have hcell : x ∈ signCell T P N := mem_signCell.mpr ⟨hP, hN, hZ⟩
    have hfamily : signCell T P N ∈ hyperplaneArrangementFamily T := by
      apply Finset.mem_image.mpr
      exact ⟨(P, N), hpair, rfl⟩
    refine Set.mem_iUnion.mpr ⟨signCell T P N, ?_⟩
    exact Set.mem_iUnion.mpr ⟨hfamily, hcell⟩

theorem mem_hyperplaneArrangementFamily_iff [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C : ProperCone ℝ E} :
    C ∈ hyperplaneArrangementFamily T ↔
      ∃ P N, P ⊆ T ∧ N ⊆ T ∧ Disjoint P N ∧ C = signCell T P N := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp, hdis⟩
    rcases Finset.mem_product.mp hp with ⟨hP, hN⟩
    exact ⟨p.1, p.2, Finset.mem_powerset.mp hP, Finset.mem_powerset.mp hN, hdis, rfl⟩
  · rintro ⟨P, N, hP, hN, hdis, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(P, N), Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mk_mem_product (Finset.mem_powerset.mpr hP)
      (Finset.mem_powerset.mpr hN), hdis⟩

/-- If two cells from the same central arrangement have a common interior point, their sign
patterns agree on every nonzero normal, and hence they are the same cone. -/
theorem hyperplaneArrangementFamily_eq_of_interiors_intersect [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C D : ProperCone ℝ E}
    (hC : C ∈ hyperplaneArrangementFamily T) (hD : D ∈ hyperplaneArrangementFamily T)
    {x : E} (hxC : x ∈ interior (C : Set E)) (hxD : x ∈ interior (D : Set E)) :
    C = D := by
  classical
  obtain ⟨P, N, hPT, hNT, hPN, rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hC
  obtain ⟨P', N', hP'T, hN'T, hP'N', rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hD
  have hpositiveC : ∀ a ∈ T, a ≠ 0 → a ∈ P → 0 < ⟪a, x⟫_ℝ := by
    intro a ha ha0 haP
    have haS : a ∈ signCellNormals T P N := by
      change a ∈ (P ∪ N.image (fun v => -v)) ∪
        ((T \ (P ∪ N)) ∪ (T \ (P ∪ N)).image (fun v => -v))
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl haP)))
    exact inner_pos_of_mem_interior_finiteDual hxC haS ha0
  have hnegativeC : ∀ a ∈ T, a ≠ 0 → a ∈ N → ⟪a, x⟫_ℝ < 0 := by
    intro a ha ha0 haN
    have hminusS : -a ∈ signCellNormals T P N := by
      change -a ∈ (P ∪ N.image (fun v => -v)) ∪
        ((T \ (P ∪ N)) ∪ (T \ (P ∪ N)).image (fun v => -v))
      apply Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      exact Finset.mem_image.mpr ⟨a, haN, by simp⟩
    have hstrict := inner_pos_of_mem_interior_finiteDual hxC hminusS (neg_ne_zero.mpr ha0)
    have hneg : ⟪-a, x⟫_ℝ = -⟪a, x⟫_ℝ := by rw [inner_neg_left]
    rw [hneg] at hstrict
    linarith
  have hpositiveD : ∀ a ∈ T, a ≠ 0 → a ∈ P' → 0 < ⟪a, x⟫_ℝ := by
    intro a ha ha0 haP
    have haS : a ∈ signCellNormals T P' N' := by
      change a ∈ (P' ∪ N'.image (fun v => -v)) ∪
        ((T \ (P' ∪ N')) ∪ (T \ (P' ∪ N')).image (fun v => -v))
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl haP)))
    exact inner_pos_of_mem_interior_finiteDual hxD haS ha0
  have hnegativeD : ∀ a ∈ T, a ≠ 0 → a ∈ N' → ⟪a, x⟫_ℝ < 0 := by
    intro a ha ha0 haN
    have hminusS : -a ∈ signCellNormals T P' N' := by
      change -a ∈ (P' ∪ N'.image (fun v => -v)) ∪
        ((T \ (P' ∪ N')) ∪ (T \ (P' ∪ N')).image (fun v => -v))
      apply Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      exact Finset.mem_image.mpr ⟨a, haN, by simp⟩
    have hstrict := inner_pos_of_mem_interior_finiteDual hxD hminusS (neg_ne_zero.mpr ha0)
    have hneg : ⟪-a, x⟫_ℝ = -⟪a, x⟫_ℝ := by rw [inner_neg_left]
    rw [hneg] at hstrict
    linarith
  have hequalC : ∀ a ∈ T, a ≠ 0 → a ∉ P → a ∉ N → False := by
    intro a ha ha0 haP haN
    have hnotunion : a ∉ P ∪ N := by
      intro hu
      rcases Finset.mem_union.mp hu with hp | hn
      · exact haP hp
      · exact haN hn
    have hrem : a ∈ T \ (P ∪ N) := Finset.mem_sdiff.mpr ⟨ha, hnotunion⟩
    have haS : a ∈ signCellNormals T P N := by
      change a ∈ (P ∪ N.image (fun v => -v)) ∪
        ((T \ (P ∪ N)) ∪ (T \ (P ∪ N)).image (fun v => -v))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hrem)))
    have hzero := (mem_signCell.mp (interior_subset hxC)).2.2 a hrem
    have hstrict := inner_pos_of_mem_interior_finiteDual hxC haS ha0
    rw [hzero] at hstrict
    exact (lt_irrefl _ hstrict)
  have hequalD : ∀ a ∈ T, a ≠ 0 → a ∉ P' → a ∉ N' → False := by
    intro a ha ha0 haP haN
    have hnotunion : a ∉ P' ∪ N' := by
      intro hu
      rcases Finset.mem_union.mp hu with hp | hn
      · exact haP hp
      · exact haN hn
    have hrem : a ∈ T \ (P' ∪ N') := Finset.mem_sdiff.mpr ⟨ha, hnotunion⟩
    have haS : a ∈ signCellNormals T P' N' := by
      change a ∈ (P' ∪ N'.image (fun v => -v)) ∪
        ((T \ (P' ∪ N')) ∪ (T \ (P' ∪ N')).image (fun v => -v))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hrem)))
    have hzero := (mem_signCell.mp (interior_subset hxD)).2.2 a hrem
    have hstrict := inner_pos_of_mem_interior_finiteDual hxD haS ha0
    rw [hzero] at hstrict
    exact (lt_irrefl _ hstrict)
  have hPiff : ∀ a ∈ T, a ≠ 0 → (a ∈ P ↔ a ∈ P') := by
    intro a ha ha0
    constructor
    · intro haP
      by_contra haP'
      by_cases haN' : a ∈ N'
      · have hp := hpositiveC a ha ha0 haP
        have hn := hnegativeD a ha ha0 haN'
        linarith
      · exact hequalD a ha ha0 haP' haN'
    · intro haP'
      by_contra haP
      by_cases haN : a ∈ N
      · have hp := hpositiveD a ha ha0 haP'
        have hn := hnegativeC a ha ha0 haN
        linarith
      · exact hequalC a ha ha0 haP haN
  have hNiff : ∀ a ∈ T, a ≠ 0 → (a ∈ N ↔ a ∈ N') := by
    intro a ha ha0
    constructor
    · intro haN
      by_contra haN'
      by_cases haP' : a ∈ P'
      · have hn := hnegativeC a ha ha0 haN
        have hp := hpositiveD a ha ha0 haP'
        linarith
      · exact hequalD a ha ha0 haP' haN'
    · intro haN'
      by_contra haN
      by_cases haP : a ∈ P
      · have hn := hnegativeD a ha ha0 haN'
        have hp := hpositiveC a ha ha0 haP
        linarith
      · exact hequalC a ha ha0 haP haN
  have hcell : signCell T P N = signCell T P' N' := by
    apply ProperCone.ext
    intro y
    rw [mem_signCell, mem_signCell]
    constructor
    · rintro ⟨hP, hN, hZ⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a haP'
        have haT := hP'T haP'
        by_cases ha0 : a = 0
        · simp [ha0]
        · exact hP a ((hPiff a haT ha0).mpr haP')
      · intro a haN'
        have haT := hN'T haN'
        by_cases ha0 : a = 0
        · simp [ha0]
        · exact hN a ((hNiff a haT ha0).mpr haN')
      · intro a ha
        have haT := (Finset.mem_sdiff.mp ha).1
        have haNot := (Finset.mem_sdiff.mp ha).2
        by_cases ha0 : a = 0
        · simp [ha0]
        · have haP : a ∉ P := by
            intro hP
            exact haNot (Finset.mem_union.mpr
              (Or.inl ((hPiff a haT ha0).mp hP)))
          have haN : a ∉ N := by
            intro hN
            exact haNot (Finset.mem_union.mpr
              (Or.inr ((hNiff a haT ha0).mp hN)))
          exact hZ a (Finset.mem_sdiff.mpr ⟨haT, by
            intro hu
            rcases Finset.mem_union.mp hu with hp | hn
            · exact haP hp
            · exact haN hn⟩)
    · rintro ⟨hP', hN', hZ'⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a haP
        have haT := hPT haP
        by_cases ha0 : a = 0
        · simp [ha0]
        · exact hP' a ((hPiff a haT ha0).mp haP)
      · intro a haN
        have haT := hNT haN
        by_cases ha0 : a = 0
        · simp [ha0]
        · exact hN' a ((hNiff a haT ha0).mp haN)
      · intro a ha
        have haT := (Finset.mem_sdiff.mp ha).1
        have haNot := (Finset.mem_sdiff.mp ha).2
        by_cases ha0 : a = 0
        · simp [ha0]
        · have haP' : a ∉ P' := by
            intro hP
            exact haNot (Finset.mem_union.mpr
              (Or.inl ((hPiff a haT ha0).mpr hP)))
          have haN' : a ∉ N' := by
            intro hN
            exact haNot (Finset.mem_union.mpr
              (Or.inr ((hNiff a haT ha0).mpr hN)))
          exact hZ' a (Finset.mem_sdiff.mpr ⟨haT, by
            intro hu
            rcases Finset.mem_union.mp hu with hp | hn
            · exact haP' hp
            · exact haN' hn⟩)
  exact hcell

/-- Pairwise intersections of sign cells are sign cells: coordinates with opposite signs or a
zero assignment become equalities, while coordinates with the same strict sign retain it. -/
private theorem signCell_inter_isExposedFaceOf_left [CompleteSpace E] [DecidableEq E]
    {T P N P' N' : Finset E} (hPT : P ⊆ T) (hNT : N ⊆ T)
    (hP'T : P' ⊆ T) (hN'T : N' ⊆ T) (hPN : Disjoint P N)
    (hP'N' : Disjoint P' N') {G : ProperCone ℝ E}
    (hG : (G : Set E) = (signCell T P N : Set E) ∩ (signCell T P' N' : Set E)) :
    IsExposedFaceOf G (signCell T P N) := by
  classical
  let A := P \ P'
  let B := N \ N'
  let a : E := (∑ i ∈ A, i) + (∑ i ∈ B, -i)
  have not_union {S U : Finset E} {i : E} (hiS : i ∉ S) (hiU : i ∉ U) :
      i ∉ S ∪ U := by
    intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hiS hi
    · exact hiU hi
  have hAdual : (∑ i ∈ A, i) ∈ coneDual (signCell T P N : Set E) := by
    apply Submodule.sum_mem
    intro i hi
    change i ∈ coneDual (signCell T P N : Set E)
    apply mem_coneDual.mpr
    intro x hx
    have hpos := (mem_signCell.mp hx).1 i (Finset.mem_sdiff.mp hi).1
    simpa [real_inner_comm] using hpos
  have hBdual : (∑ i ∈ B, -i) ∈ coneDual (signCell T P N : Set E) := by
    apply Submodule.sum_mem
    intro i hi
    change -i ∈ coneDual (signCell T P N : Set E)
    apply mem_coneDual.mpr
    intro x hx
    have hneg := (mem_signCell.mp hx).2.1 i (Finset.mem_sdiff.mp hi).1
    simpa [real_inner_comm] using hneg
  have hadual : a ∈ coneDual (signCell T P N : Set E) := by
    dsimp [a]
    exact add_mem hAdual hBdual
  have hinner (x : E) : ⟪a, x⟫_ℝ =
      (∑ i ∈ A, ⟪i, x⟫_ℝ) + (∑ i ∈ B, ⟪-i, x⟫_ℝ) := by
    change ⟪(∑ i ∈ A, i) + (∑ i ∈ B, -i), x⟫_ℝ = _
    rw [inner_add_left, sum_inner, sum_inner]
  have hfaceSet : (G : Set E) =
      (exposedFace (signCell T P N : PointedCone ℝ E) a : Set E) := by
    rw [hG]
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      refine mem_exposedFace.mpr ⟨hxC, ?_⟩
      have hP := (mem_signCell.mp hxC).1
      have hN := (mem_signCell.mp hxC).2.1
      have hDpos := (mem_signCell.mp hxD).1
      have hDneg := (mem_signCell.mp hxD).2.1
      have hDzero := (mem_signCell.mp hxD).2.2
      have hAzero : ∀ i ∈ A, ⟪i, x⟫_ℝ = 0 := by
        intro i hi
        have hnonneg := hP i (Finset.mem_sdiff.mp hi).1
        by_cases hiN' : i ∈ N'
        · have hnonpos : ⟪i, x⟫_ℝ ≤ 0 := by
            simpa [inner_neg_left] using hDneg i hiN'
          exact le_antisymm hnonpos hnonneg
        · exact hDzero i (Finset.mem_sdiff.mpr
            ⟨hPT (Finset.mem_sdiff.mp hi).1, not_union
              (Finset.mem_sdiff.mp hi).2 hiN'⟩)
      have hBzero : ∀ i ∈ B, ⟪-i, x⟫_ℝ = 0 := by
        intro i hi
        have hnonpos := hN i (Finset.mem_sdiff.mp hi).1
        by_cases hiP' : i ∈ P'
        · have hpos := hDpos i hiP'
          have hnegNonpos : ⟪-i, x⟫_ℝ ≤ 0 := by
            simpa [inner_neg_left] using hpos
          have hzero : ⟪-i, x⟫_ℝ = 0 := le_antisymm hnegNonpos hnonpos
          exact hzero
        · have hzero := hDzero i (Finset.mem_sdiff.mpr
            ⟨hNT (Finset.mem_sdiff.mp hi).1, not_union hiP'
              (Finset.mem_sdiff.mp hi).2⟩)
          simpa [inner_neg_left] using hzero
      rw [hinner x, Finset.sum_eq_zero hAzero, Finset.sum_eq_zero hBzero]
      simp
    · intro hxFace
      have hxC : x ∈ signCell T P N := (mem_exposedFace.mp hxFace).1
      have hzero : ⟪a, x⟫_ℝ = 0 := (mem_exposedFace.mp hxFace).2
      have hCpos := (mem_signCell.mp hxC).1
      have hCneg := (mem_signCell.mp hxC).2.1
      have hCzero := (mem_signCell.mp hxC).2.2
      have hAzeroNonneg : ∀ i ∈ A, 0 ≤ ⟪i, x⟫_ℝ := fun i hi => hCpos i (Finset.mem_sdiff.mp hi).1
      have hBzeroNonneg : ∀ i ∈ B, 0 ≤ ⟪-i, x⟫_ℝ := by
        intro i hi
        exact hCneg i (Finset.mem_sdiff.mp hi).1
      have hsum : (∑ i ∈ A, ⟪i, x⟫_ℝ) +
          (∑ i ∈ B, ⟪-i, x⟫_ℝ) = 0 := by rw [← hinner x, hzero]
      have hAsum : (∑ i ∈ A, ⟪i, x⟫_ℝ) = 0 := by
        have hA' := Finset.sum_nonneg hAzeroNonneg
        have hB' := Finset.sum_nonneg hBzeroNonneg
        nlinarith
      have hBsum : (∑ i ∈ B, ⟪-i, x⟫_ℝ) = 0 := by
        have hA' := Finset.sum_nonneg hAzeroNonneg
        have hB' := Finset.sum_nonneg hBzeroNonneg
        nlinarith
      have hAzero : ∀ i ∈ A, ⟪i, x⟫_ℝ = 0 := by
        intro i hi
        exact (Finset.sum_eq_zero_iff_of_nonneg hAzeroNonneg).mp hAsum i hi
      have hBzero : ∀ i ∈ B, ⟪-i, x⟫_ℝ = 0 := by
        intro i hi
        exact (Finset.sum_eq_zero_iff_of_nonneg hBzeroNonneg).mp hBsum i hi
      have hxD : x ∈ signCell T P' N' := by
        apply mem_signCell.mpr
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          by_cases hiP : i ∈ P
          · exact hCpos i hiP
          · by_cases hiN : i ∈ N
            · have hiB : i ∈ B := Finset.mem_sdiff.mpr
                ⟨hiN, fun hiN' => (Finset.disjoint_left.mp hP'N') hi hiN'⟩
              have hz := hBzero i hiB
              have hz' : ⟪i, x⟫_ℝ = 0 := by simpa [inner_neg_left] using hz
              rw [hz']
            · have hz := hCzero i (Finset.mem_sdiff.mpr
                ⟨hP'T hi, not_union hiP hiN⟩)
              rw [hz]
        · intro i hi
          by_cases hiN : i ∈ N
          · exact hCneg i hiN
          · by_cases hiP : i ∈ P
            · have hiA : i ∈ A := Finset.mem_sdiff.mpr
                ⟨hiP, fun hiP' => (Finset.disjoint_left.mp hP'N') hiP' hi⟩
              have hz := hAzero i hiA
              simpa [inner_neg_left, hz]
            · have hz := hCzero i (Finset.mem_sdiff.mpr
                ⟨hN'T hi, not_union hiP hiN⟩)
              have hz' : ⟪-i, x⟫_ℝ = 0 := by simpa [inner_neg_left] using hz
              rw [hz']
        · intro i hi
          by_cases hiP : i ∈ P
          · have hiA : i ∈ A := Finset.mem_sdiff.mpr
              ⟨hiP, fun hiP' => (Finset.mem_sdiff.mp hi).2
                (Finset.mem_union.mpr (Or.inl hiP'))⟩
            exact hAzero i hiA
          · by_cases hiN : i ∈ N
            · have hiB : i ∈ B := Finset.mem_sdiff.mpr
                ⟨hiN, fun hiN' => (Finset.mem_sdiff.mp hi).2
                  (Finset.mem_union.mpr (Or.inr hiN'))⟩
              have hz := hBzero i hiB
              have hz' : ⟪i, x⟫_ℝ = 0 := by simpa [inner_neg_left] using hz
              exact hz'
            · exact hCzero i (Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hi).1, not_union hiP hiN⟩)
      exact ⟨hxC, hxD⟩
  refine ⟨a, hadual, ?_⟩
  exact hfaceSet

/-- Pairwise intersections of sign cells are sign cells: coordinates with opposite signs or a
zero assignment become equalities, while coordinates with the same strict sign retain it. -/
theorem hyperplaneArrangementFamily_inter_common [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C D : ProperCone ℝ E}
    (hC : C ∈ hyperplaneArrangementFamily T) (hD : D ∈ hyperplaneArrangementFamily T) :
    ∃ G ∈ hyperplaneArrangementFamily T,
      (G : Set E) = (C : Set E) ∩ (D : Set E) ∧
        IsExposedFaceOf G C ∧ IsExposedFaceOf G D := by
  classical
  obtain ⟨P, N, hPT, hNT, hPN, rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hC
  obtain ⟨P', N', hP'T, hN'T, hP'N', rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hD
  let Q := P ∩ P'
  let R := N ∩ N'
  have hQT : Q ⊆ T := Finset.inter_subset_left.trans hPT
  have hRT : R ⊆ T := Finset.inter_subset_left.trans hNT
  have hQR : Disjoint Q R := by
    rw [Finset.disjoint_left]
    intro a haQ haR
    exact (Finset.disjoint_left.mp hPN) (Finset.mem_inter.mp haQ).1
      (Finset.mem_inter.mp haR).1
  have not_union {A B : Finset E} {a : E} (hA : a ∉ A) (hB : a ∉ B) :
      a ∉ A ∪ B := by
    intro hab
    rcases Finset.mem_union.mp hab with ha | hb
    · exact hA ha
    · exact hB hb
  have hpair : (Q, R) ∈
      ((T.powerset.product T.powerset).filter (fun p => Disjoint p.1 p.2)) := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mk_mem_product
        (Finset.mem_powerset.mpr hQT) (Finset.mem_powerset.mpr hRT)
    · exact hQR
  let G := signCell T Q R
  have hG : G ∈ hyperplaneArrangementFamily T := by
    change signCell T Q R ∈ hyperplaneArrangementFamily T
    apply Finset.mem_image.mpr
    exact ⟨(Q, R), hpair, rfl⟩
  have hset : (G : Set E) = (signCell T P N : Set E) ∩
      (signCell T P' N' : Set E) := by
    ext x
    change x ∈ signCell T Q R ↔
      x ∈ signCell T P N ∧ x ∈ signCell T P' N'
    rw [mem_signCell, mem_signCell, mem_signCell]
    constructor
    · rintro ⟨hQ, hR, hZ⟩
      have hC' : x ∈ signCell T P N := by
        apply mem_signCell.mpr
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          by_cases haP' : a ∈ P'
          · exact hQ a (Finset.mem_inter.mpr ⟨ha, haP'⟩)
          · have hnotQ : a ∉ Q := fun h => haP' (Finset.mem_inter.mp h).2
            have hnotR : a ∉ R := by
              intro h
              exact (Finset.disjoint_left.mp hPN) ha (Finset.mem_inter.mp h).1
            have hz := hZ a (Finset.mem_sdiff.mpr
              ⟨hPT ha, not_union hnotQ hnotR⟩)
            rw [hz]
        · intro a ha
          by_cases haN' : a ∈ N'
          · exact hR a (Finset.mem_inter.mpr ⟨ha, haN'⟩)
          · have hnotR : a ∉ R := fun h => haN' (Finset.mem_inter.mp h).2
            have hnotQ : a ∉ Q := by
              intro h
              exact (Finset.disjoint_left.mp hPN) (Finset.mem_inter.mp h).1 ha
            have hz := hZ a (Finset.mem_sdiff.mpr
              ⟨hNT ha, not_union hnotQ hnotR⟩)
            rw [inner_neg_left, hz]
            simp
        · intro a ha
          have haNot := (Finset.mem_sdiff.mp ha).2
          have haP : a ∉ P := fun h => haNot (Finset.mem_union.mpr (Or.inl h))
          have haN : a ∉ N := fun h => haNot (Finset.mem_union.mpr (Or.inr h))
          have haQ : a ∉ Q := fun h => haP (Finset.mem_inter.mp h).1
          have haR : a ∉ R := fun h => haN (Finset.mem_inter.mp h).1
          exact hZ a (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp ha).1, not_union haQ haR⟩)
      have hD' : x ∈ signCell T P' N' := by
        apply mem_signCell.mpr
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          by_cases haP : a ∈ P
          · exact hQ a (Finset.mem_inter.mpr ⟨haP, ha⟩)
          · have hnotQ : a ∉ Q := fun h => haP (Finset.mem_inter.mp h).1
            have hnotR : a ∉ R := by
              intro h
              exact (Finset.disjoint_left.mp hP'N') ha (Finset.mem_inter.mp h).2
            have hz := hZ a (Finset.mem_sdiff.mpr
              ⟨hP'T ha, not_union hnotQ hnotR⟩)
            rw [hz]
        · intro a ha
          by_cases haN : a ∈ N
          · exact hR a (Finset.mem_inter.mpr ⟨haN, ha⟩)
          · have hnotR : a ∉ R := fun h => haN (Finset.mem_inter.mp h).1
            have hnotQ : a ∉ Q := by
              intro h
              exact (Finset.disjoint_left.mp hP'N') (Finset.mem_inter.mp h).2 ha
            have hz := hZ a (Finset.mem_sdiff.mpr
              ⟨hN'T ha, not_union hnotQ hnotR⟩)
            rw [inner_neg_left, hz]
            simp
        · intro a ha
          have haNot := (Finset.mem_sdiff.mp ha).2
          have haP' : a ∉ P' := fun h => haNot (Finset.mem_union.mpr (Or.inl h))
          have haN' : a ∉ N' := fun h => haNot (Finset.mem_union.mpr (Or.inr h))
          have haQ : a ∉ Q := fun h => haP' (Finset.mem_inter.mp h).2
          have haR : a ∉ R := fun h => haN' (Finset.mem_inter.mp h).2
          exact hZ a (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp ha).1, not_union haQ haR⟩)
      exact ⟨mem_signCell.mp hC', mem_signCell.mp hD'⟩
    · rintro ⟨hC, hD⟩
      rcases hC with ⟨hP, hN, hZP⟩
      rcases hD with ⟨hP', hN', hZP'⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        exact hP a (Finset.mem_inter.mp ha).1
      · intro a ha
        exact hN a (Finset.mem_inter.mp ha).1
      · intro a ha
        have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
        have hnotUnion := (Finset.mem_sdiff.mp ha).2
        have hnotQ : a ∉ Q := fun h => hnotUnion (Finset.mem_union.mpr (Or.inl h))
        have hnotR : a ∉ R := fun h => hnotUnion (Finset.mem_union.mpr (Or.inr h))
        by_cases haP : a ∈ P
        · by_cases haP' : a ∈ P'
          · exact (hnotQ (Finset.mem_inter.mpr ⟨haP, haP'⟩)).elim
          · by_cases haN' : a ∈ N'
            · have hp := hP a haP
              have hn : ⟪a, x⟫_ℝ ≤ 0 := by
                simpa [inner_neg_left] using hN' a haN'
              exact le_antisymm hn hp
            · exact hZP' a (Finset.mem_sdiff.mpr
                ⟨haT, not_union haP' haN'⟩)
        · by_cases haN : a ∈ N
          · by_cases haP' : a ∈ P'
            · have hp := hP' a haP'
              have hn : ⟪a, x⟫_ℝ ≤ 0 := by
                simpa [inner_neg_left] using hN a haN
              exact le_antisymm hn hp
            · by_cases haN' : a ∈ N'
              · exact (hnotR (Finset.mem_inter.mpr ⟨haN, haN'⟩)).elim
              · exact hZP' a (Finset.mem_sdiff.mpr
                  ⟨haT, not_union haP' haN'⟩)
          · exact hZP a (Finset.mem_sdiff.mpr
              ⟨haT, not_union haP haN⟩)
  refine ⟨G, hG, hset, ?_, ?_⟩
  · exact signCell_inter_isExposedFaceOf_left hPT hNT hP'T hN'T hPN hP'N' hset
  · have hset' : (G : Set E) = (signCell T P' N' : Set E) ∩
        (signCell T P N : Set E) := by rw [hset, Set.inter_comm]
    exact signCell_inter_isExposedFaceOf_left hP'T hN'T hPT hNT hP'N' hPN hset'

/-- At a point of a finite central arrangement there is a canonical smallest sign cell: normals
with strictly positive or negative evaluation keep that sign, while normals vanishing at the
point become equalities. This cell is contained in every arrangement cell incident to the point.
It is the common lower-dimensional face needed when a face-filling step has more than two incident
tiles. -/
theorem hyperplaneArrangementFamily_commonFace_at [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {x : E} (cells : Finset (ProperCone ℝ E))
    (hCells : ∀ C ∈ cells, C ∈ hyperplaneArrangementFamily T)
    (hxCells : ∀ C ∈ cells, x ∈ (C : Set E)) :
    ∃ G ∈ hyperplaneArrangementFamily T, x ∈ (G : Set E) ∧
      ∀ C ∈ cells, (G : Set E) ⊆ (C : Set E) ∧ IsExposedFaceOf G C := by
  classical
  let P := T.filter (fun a => 0 < ⟪a, x⟫_ℝ)
  let N := T.filter (fun a => ⟪a, x⟫_ℝ < 0)
  have hPT : P ⊆ T := Finset.filter_subset _ _
  have hNT : N ⊆ T := Finset.filter_subset _ _
  have hPN : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro a haP haN
    simp only [P, N, Finset.mem_filter] at haP haN
    linarith
  let G := signCell T P N
  have hG : G ∈ hyperplaneArrangementFamily T :=
    mem_hyperplaneArrangementFamily_iff.mpr ⟨P, N, hPT, hNT, hPN, rfl⟩
  have hGx : x ∈ G := by
    apply mem_signCell.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact le_of_lt (Finset.mem_filter.mp ha).2
    · intro a ha
      rw [inner_neg_left]
      linarith [(Finset.mem_filter.mp ha).2]
    · intro a ha
      have haT := (Finset.mem_sdiff.mp ha).1
      have haNot := (Finset.mem_sdiff.mp ha).2
      have haP : a ∉ P := by
        intro h
        exact haNot (Finset.mem_union.mpr (Or.inl h))
      have haN : a ∉ N := by
        intro h
        exact haNot (Finset.mem_union.mpr (Or.inr h))
      have hnotPos : ¬ 0 < ⟪a, x⟫_ℝ := by
        intro h
        exact haP (Finset.mem_filter.mpr ⟨haT, h⟩)
      have hnotNeg : ¬ ⟪a, x⟫_ℝ < 0 := by
        intro h
        exact haN (Finset.mem_filter.mpr ⟨haT, h⟩)
      linarith
  refine ⟨G, hG, hGx, ?_⟩
  intro C hC
  have hCfam := hCells C hC
  have hxC := hxCells C hC
  obtain ⟨P', N', hP'T, hN'T, hP'N', hCeq⟩ :=
    mem_hyperplaneArrangementFamily_iff.mp hCfam
  have hxC' : x ∈ signCell T P' N' := by simpa [hCeq] using hxC
  have hGC' : (G : Set E) ⊆ (signCell T P' N' : Set E) := by
    intro y hy
    apply mem_signCell.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a haP'
      have hax := (mem_signCell.mp hxC').1 a haP'
      by_cases hapos : 0 < ⟪a, x⟫_ℝ
      · exact (mem_signCell.mp hy).1 a (Finset.mem_filter.mpr ⟨hP'T haP', hapos⟩)
      · have hzero : ⟪a, x⟫_ℝ = 0 := by linarith
        have haP : a ∉ P := by
          intro hp
          have := (Finset.mem_filter.mp hp).2
          linarith
        have haN : a ∉ N := by
          intro hn
          have := (Finset.mem_filter.mp hn).2
          linarith
        have hyzero := (mem_signCell.mp hy).2.2 a
          (Finset.mem_sdiff.mpr ⟨hP'T haP', by
            intro hu
            rcases Finset.mem_union.mp hu with hp | hn
            · exact haP hp
            · exact haN hn⟩)
        linarith
    · intro a haN'
      have hax := (mem_signCell.mp hxC').2.1 a haN'
      have hax' : ⟪a, x⟫_ℝ ≤ 0 := by
        simpa [inner_neg_left] using hax
      by_cases haneg : ⟪a, x⟫_ℝ < 0
      · exact (mem_signCell.mp hy).2.1 a (Finset.mem_filter.mpr ⟨hN'T haN', haneg⟩)
      · have hzero : ⟪a, x⟫_ℝ = 0 := by linarith
        have haP : a ∉ P := by
          intro hp
          have := (Finset.mem_filter.mp hp).2
          linarith
        have haN : a ∉ N := by
          intro hn
          exact haneg (Finset.mem_filter.mp hn).2
        have hyzero := (mem_signCell.mp hy).2.2 a
          (Finset.mem_sdiff.mpr ⟨hN'T haN', by
            intro hu
            rcases Finset.mem_union.mp hu with hp | hn
            · exact haP hp
            · exact haN hn⟩)
        rw [inner_neg_left]
        linarith
    · intro a haZ
      have hxzero := (mem_signCell.mp hxC').2.2 a haZ
      have haP : a ∉ P := by
        intro hp
        have hpos := (Finset.mem_filter.mp hp).2
        rw [hxzero] at hpos
        linarith
      have haN : a ∉ N := by
        intro hn
        have hneg := (Finset.mem_filter.mp hn).2
        rw [hxzero] at hneg
        linarith
      exact (mem_signCell.mp hy).2.2 a
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp haZ).1, by
          intro hu
          rcases Finset.mem_union.mp hu with hp | hn
          · exact haP hp
          · exact haN hn⟩)
  have hGC : (G : Set E) ⊆ (C : Set E) := by simpa [hCeq] using hGC'
  have hmeet : (C : Set E) ∩ (G : Set E) = (G : Set E) := by
    rw [hCeq]
    ext y
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hy⟩
      exact hy
    · intro hy
      exact ⟨hGC' hy, hy⟩
  have hfaceSet : (G : Set E) =
      (signCell T P' N' : Set E) ∩ (signCell T P N : Set E) := by
    rw [hCeq] at hmeet
    exact hmeet.symm
  have hface := signCell_inter_isExposedFaceOf_left
    hP'T hN'T hPT hNT hP'N' hPN hfaceSet
  exact ⟨hGC, by simpa [hCeq] using hface⟩

/-- A boundary point of a finite central-arrangement cell is also incident to another cell.
The arrangement covers the ambient space, and the family is finite and closed: if no other cell
contained the point, the point would have a neighborhood contained in the chosen cell. This is the
cell-incidence fact needed to turn geometric tile boundaries into recursive face tasks. -/
theorem hyperplaneArrangementFamily_boundary_incident_cell [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C : ProperCone ℝ E} {x : E}
    (hxnot : x ∉ interior (C : Set E)) :
    ∃ D, D ∈ hyperplaneArrangementFamily T ∧ D ≠ C ∧ x ∈ (D : Set E) := by
  classical
  let Cells := {D : ProperCone ℝ E // D ∈ hyperplaneArrangementFamily T}
  letI : Fintype Cells := Finset.fintypeCoeSort (hyperplaneArrangementFamily T)
  let others : Set E := ⋃ D : Cells, if D.1 = C then ∅ else (D.1 : Set E)
  have hclosed : IsClosed others := isClosed_iUnion_of_finite fun D => by
    by_cases hDC : D.1 = C
    · simp [hDC]
    · simpa [others, hDC] using D.1.isClosed
  by_contra hfound
  have hnone : ∀ D : Cells, D.1 ≠ C → x ∉ (D.1 : Set E) := by
    intro D hDC hxD
    exact hfound ⟨D.1, D.2, hDC, hxD⟩
  have hxOthers : x ∉ others := by
    intro hx
    simp only [others, Set.mem_iUnion] at hx
    obtain ⟨D, hD⟩ := hx
    by_cases hDC : D.1 = C
    · simp [hDC] at hD
    · exact hnone D hDC (by simpa [hDC] using hD)
  have hopen : IsOpen (othersᶜ) := hclosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hopen) x hxOthers
  have hballSubset : Metric.ball x r ⊆ (C : Set E) := by
    intro y hy
    have hyOthers : y ∉ others := hball hy
    have hyCover : y ∈ ⋃ D ∈ hyperplaneArrangementFamily T, (D : Set E) := by
      rw [hyperplaneArrangementFamily_covers]
      simp
    rcases Set.mem_iUnion.mp hyCover with ⟨D, hD⟩
    rcases Set.mem_iUnion.mp hD with ⟨hDfam, hyD⟩
    by_cases hDC : D = C
    · simpa [hDC] using hyD
    · have hyInOthers : y ∈ others := by
        apply Set.mem_iUnion.mpr
        exact ⟨⟨D, hDfam⟩, by simp [hDC, hyD]⟩
      exact (hyOthers hyInOthers).elim
  have hxInterior : x ∈ interior (C : Set E) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hballSubset
  exact hxnot hxInterior

/-- A non-interior point of an arrangement cell gives a genuine predecessor edge among the cells
incident there. The common face is proper in at least one of the two distinct incident cells, so
this result is directly usable by the one-bit face recursion for both strip and endpoint tasks. -/
theorem hyperplaneArrangementFamily_boundary_commonFace_dependency_at [CompleteSpace E] [DecidableEq E]
    {ι : Type*} {m : ℕ} {T : Finset E} {x : E}
    (k : ι) (cell : OneBitFiberCell m) (C : ProperCone ℝ E)
    (hC : C ∈ hyperplaneArrangementFamily T) (hxC : x ∈ (C : Set E))
    (hxnot : x ∉ interior (C : Set E)) :
    ∃ D, D ∈ hyperplaneArrangementFamily T ∧ D ≠ C ∧ x ∈ (D : Set E) ∧
      ∃ G, G ∈ hyperplaneArrangementFamily T ∧ x ∈ (G : Set E) ∧
        (G ≠ C ∨ G ≠ D) ∧
        (G ≠ C → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
          ((G, k), cell) ((C, k), cell)) ∧
        (G ≠ D → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
          ((G, k), cell) ((D, k), cell)) := by
  classical
  obtain ⟨D, hD, hDC, hxD⟩ :=
    hyperplaneArrangementFamily_boundary_incident_cell (T := T) (C := C) hxnot
  let cells : Finset (ProperCone ℝ E) := {C, D}
  have hCells : ∀ Q ∈ cells, Q ∈ hyperplaneArrangementFamily T := by
    intro Q hQ
    simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hC
    · exact hD
  have hxCells : ∀ Q ∈ cells, x ∈ (Q : Set E) := by
    intro Q hQ
    simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hxC
    · exact hxD
  obtain ⟨G, hG, hxG, hfaces⟩ :=
    hyperplaneArrangementFamily_commonFace_at cells hCells hxCells
  have hCcells : C ∈ cells := by simp [cells]
  have hDcells : D ∈ cells := by simp [cells]
  have hfaceC := (hfaces C hCcells).2
  have hfaceD := (hfaces D hDcells).2
  have hproper : G ≠ C ∨ G ≠ D := by
    by_cases hGC : G = C
    · right
      intro hGD
      exact hDC (hGC.symm.trans hGD).symm
    · exact Or.inl hGC
  have hdepC : G ≠ C → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
      ((G, k), cell) ((C, k), cell) := by
    intro hne
    cases cell with
    | strip i => exact OneBitFanFaceDependency.fanFace C G k i hfaceC hne
    | endpoint j => exact OneBitFanFaceDependency.fanFaceEndpoint C G k j hfaceC hne
  have hdepD : G ≠ D → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
      ((G, k), cell) ((D, k), cell) := by
    intro hne
    cases cell with
    | strip i => exact OneBitFanFaceDependency.fanFace D G k i hfaceD hne
    | endpoint j => exact OneBitFanFaceDependency.fanFaceEndpoint D G k j hfaceD hne
  exact ⟨D, hD, hDC, hxD, G, hG, hxG, hproper, hdepC, hdepD⟩

/-- The common incident face at a projected basepoint supplies the proper fan-face predecessors
in Craciun's one-bit recursion. Thus a multi-cell junction can be filled after all of its
lower-dimensional strip tasks have been discharged by `oneBitFanFaceDependency_induction`. -/
theorem hyperplaneArrangementFamily_commonFace_tasks_at [CompleteSpace E]
    [DecidableEq E] [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ}
    {T : Finset E} {x : E}
    (k : ι) (i : Fin (m + 1)) (cells : Finset (ProperCone ℝ E))
    (hCells : ∀ C ∈ cells, C ∈ hyperplaneArrangementFamily T)
    (hxCells : ∀ C ∈ cells, x ∈ (C : Set E)) :
    ∃ G ∈ hyperplaneArrangementFamily T, x ∈ (G : Set E) ∧
      ∀ C ∈ cells, (G : Set E) ⊆ (C : Set E) ∧ IsExposedFaceOf G C ∧
        (G ≠ C → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
          ((G, k), .strip i) ((C, k), .strip i)) := by
  obtain ⟨G, hG, hxG, hfaces⟩ :=
    hyperplaneArrangementFamily_commonFace_at cells hCells hxCells
  refine ⟨G, hG, hxG, ?_⟩
  intro C hC
  obtain ⟨hsubset, hface⟩ := hfaces C hC
  refine ⟨hsubset, hface, ?_⟩
  intro hne
  exact OneBitFanFaceDependency.fanFace C G k i hface hne

/-- At an endpoint seam, the common incident arrangement face is also a predecessor endpoint
task. This is the face-recursive counterpart to `hyperplaneArrangementFamily_commonFace_tasks_at`:
the inherited seam data must descend through proper exposed faces even when the fiber dimension is
already zero. -/
theorem hyperplaneArrangementFamily_commonEndpoint_tasks_at [CompleteSpace E]
    [DecidableEq E] [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ}
    {T : Finset E} {x : E}
    (k : ι) (j : Fin (m + 2)) (cells : Finset (ProperCone ℝ E))
    (hCells : ∀ C ∈ cells, C ∈ hyperplaneArrangementFamily T)
    (hxCells : ∀ C ∈ cells, x ∈ (C : Set E)) :
    ∃ G ∈ hyperplaneArrangementFamily T, x ∈ (G : Set E) ∧
      ∀ C ∈ cells, (G : Set E) ⊆ (C : Set E) ∧ IsExposedFaceOf G C ∧
        (G ≠ C → OneBitFanFaceDependency (E := E) (ι := ι) (m := m)
          ((G, k), .endpoint j) ((C, k), .endpoint j)) := by
  obtain ⟨G, hG, hxG, hfaces⟩ :=
    hyperplaneArrangementFamily_commonFace_at cells hCells hxCells
  refine ⟨G, hG, hxG, ?_⟩
  intro C hC
  obtain ⟨hsubset, hface⟩ := hfaces C hC
  refine ⟨hsubset, hface, ?_⟩
  intro hne
  exact OneBitFanFaceDependency.fanFaceEndpoint C G k j hface hne

/-- Arrangement-cell intersections provide the actual exposed-face dependencies used by the
well-founded order. If the common cell is proper in either incident cell, its rank is strictly
smaller there; equal cells are the only zero-decrease case. -/
theorem hyperplaneArrangement_commonFace_rank_decrease [CompleteSpace E]
    [DecidableEq E] [FiniteDimensional ℝ E] {T : Finset E}
    {C D : ProperCone ℝ E}
    (hC : C ∈ hyperplaneArrangementFamily T)
    (hD : D ∈ hyperplaneArrangementFamily T) :
    ∃ G ∈ hyperplaneArrangementFamily T,
      (G : Set E) = (C : Set E) ∩ (D : Set E) ∧
      IsExposedFaceOf G C ∧ IsExposedFaceOf G D ∧
      (G ≠ C → coneSpanRank G < coneSpanRank C) ∧
      (G ≠ D → coneSpanRank G < coneSpanRank D) := by
  obtain ⟨G, hG, hset, hGC, hGD⟩ :=
    hyperplaneArrangementFamily_inter_common hC hD
  refine ⟨G, hG, hset, hGC, hGD, ?_, ?_⟩
  · intro hne
    exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hGC hne
  · intro hne
    exact coneSpanRank_lt_of_isExposedFaceOf_of_ne hGD hne

/-- Finite central arrangements satisfy the true common-face axiom, with each intersection exposed
from both incident cells. This is the face information required to transfer the local toric field
through a chamber wall. -/
theorem hyperplaneArrangementFamily_hasExposedCommonFaces [CompleteSpace E] [DecidableEq E]
    (T : Finset E) : HasExposedCommonFaces (hyperplaneArrangementFamily T) := by
  intro C hC D hD
  exact hyperplaneArrangementFamily_inter_common hC hD

/-- A dual vector of a finite half-space sign cell is a finite nonnegative combination of its
normals. This finite Farkas representation identifies the active inequalities on an exposed face. -/
theorem signCell_dual_mem_hull [CompleteSpace E] [DecidableEq E]
    {T P N : Finset E} {a : E}
    (ha : a ∈ coneDual (signCell T P N : Set E)) :
    ∃ c : E →₀ ℝ, c.support ⊆ signCellNormals T P N ∧
      (∀ y, 0 ≤ c y) ∧ c.sum (fun i r => r • i) = a := by
  let S := signCellNormals T P N
  have ha' : a ∈ coneDual (coneDual (S : Set E) : Set E) := by
    simpa [signCell, S] using ha
  rw [coneDual_finset_dual_eq S] at ha'
  change a ∈ (properConeOfFinset S : Set E) at ha'
  rw [coe_properConeOfFinset] at ha'
  exact PointedCone.mem_hull_set.mp ha'

/-- Every exposed face of a sign cell is another sign cell: the finite Farkas representation of
the exposing normal shows that precisely its active signed inequalities become equalities. -/
theorem hyperplaneArrangementFamily_faces_mem [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C D : ProperCone ℝ E}
    (hC : C ∈ hyperplaneArrangementFamily T) (hD : IsExposedFaceOf D C) :
    D ∈ hyperplaneArrangementFamily T := by
  classical
  obtain ⟨P, N, hPT, hNT, hPN, rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hC
  obtain ⟨a, ha, hset⟩ := hD
  have hDmem (x : E) :
      x ∈ D ↔ x ∈ exposedFace (signCell T P N : PointedCone ℝ E) a :=
    Iff.of_eq (congrArg (fun S : Set E => x ∈ S) hset)
  obtain ⟨c, hcsupp, hc0, hcsum⟩ := signCell_dual_mem_hull ha
  let A := c.support ∪ c.support.image (fun i => -i)
  let P0 := P.filter (fun i => i ∉ A)
  let N0 := N.filter (fun i => i ∉ A)
  have not_union {X Y : Finset E} {b : E} (hX : b ∉ X) (hY : b ∉ Y) :
      b ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with hX' | hY'
    · exact hX hX'
    · exact hY hY'
  have hP0T : P0 ⊆ T := (Finset.filter_subset _ _).trans hPT
  have hN0T : N0 ⊆ T := (Finset.filter_subset _ _).trans hNT
  have hP0N0 : Disjoint P0 N0 := by
    rw [Finset.disjoint_left]
    intro i hiP hiN
    exact (Finset.disjoint_left.mp hPN) (Finset.filter_subset _ _ hiP)
      (Finset.filter_subset _ _ hiN)
  have hDfamily : signCell T P0 N0 ∈ hyperplaneArrangementFamily T :=
    mem_hyperplaneArrangementFamily_iff.mpr ⟨P0, N0, hP0T, hN0T, hP0N0, rfl⟩
  have hInnerSum (x : E) :
      ⟪a, x⟫_ℝ = ∑ i ∈ c.support, c i * ⟪i, x⟫_ℝ := by
    rw [← hcsum]
    simp [Finsupp.sum, sum_inner, real_inner_smul_left]
  have hCoeffZero (x : E) (hxD : x ∈ D) (i : E) (hi : i ∈ c.support) :
      ⟪i, x⟫_ℝ = 0 := by
    have hxFace := (hDmem x).mp hxD
    have hxC : x ∈ signCell T P N := (mem_exposedFace.mp hxFace).1
    have haZero : ⟪a, x⟫_ℝ = 0 := (mem_exposedFace.mp hxFace).2
    change x ∈ coneDual (signCellNormals T P N : Set E) at hxC
    have htermNonneg : ∀ j ∈ c.support, 0 ≤ c j * ⟪j, x⟫_ℝ := by
      intro j hj
      exact mul_nonneg (hc0 j)
        ((mem_coneDual.mp hxC) (hcsupp hj))
    have hsumZero : (∑ j ∈ c.support, c j * ⟪j, x⟫_ℝ) = 0 := by
      calc
        _ = ⟪a, x⟫_ℝ := (hInnerSum x).symm
        _ = 0 := haZero
    have htermZero := (Finset.sum_eq_zero_iff_of_nonneg htermNonneg).mp hsumZero i hi
    have hci : c i ≠ 0 := by
      simpa only [Finsupp.mem_support_iff] using hi
    rcases mul_eq_zero.mp htermZero with hciZero | hiZero
    · exact (hci hciZero).elim
    · exact hiZero
  have hActiveZero (x : E) (hxD : x ∈ D) : ∀ b ∈ A, ⟪b, x⟫_ℝ = 0 := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hCoeffZero x hxD b hb
    · rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
      rw [inner_neg_left, hCoeffZero x hxD i hi]
      simp
  have hDmemCell (x : E) : x ∈ D ↔ x ∈ signCell T P0 N0 := by
    constructor
    · intro hxD
      have hxFace := (hDmem x).mp hxD
      have hxC : x ∈ signCell T P N := (mem_exposedFace.mp hxFace).1
      rcases mem_signCell.mp hxC with ⟨hP, hN, hZ⟩
      have hAzero := hActiveZero x hxD
      apply mem_signCell.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro b hb
        exact hP b (Finset.filter_subset _ _ hb)
      · intro b hb
        exact hN b (Finset.filter_subset _ _ hb)
      · intro b hb
        have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
        have hbNot := (Finset.mem_sdiff.mp hb).2
        have hbP0 : b ∉ P0 := fun h => hbNot (Finset.mem_union.mpr (Or.inl h))
        have hbN0 : b ∉ N0 := fun h => hbNot (Finset.mem_union.mpr (Or.inr h))
        by_cases hbP : b ∈ P
        · have hbA : b ∈ A := by
            by_contra hnotA
            exact hbP0 (Finset.mem_filter.mpr ⟨hbP, hnotA⟩)
          exact hAzero b hbA
        · by_cases hbN : b ∈ N
          · have hbA : b ∈ A := by
              by_contra hnotA
              exact hbN0 (Finset.mem_filter.mpr ⟨hbN, hnotA⟩)
            exact hAzero b hbA
          · exact hZ b (Finset.mem_sdiff.mpr ⟨hbT, not_union hbP hbN⟩)
    · intro hxCell
      rcases mem_signCell.mp hxCell with ⟨hP0, hN0, hZ0⟩
      have hGenZero (i : E) (hi : i ∈ c.support) : ⟪i, x⟫_ℝ = 0 := by
        have hiS : i ∈ signCellNormals T P N := hcsupp hi
        simp [signCellNormals] at hiS
        rcases hiS with hp | hn | hz | hzneg
        · have hiA : i ∈ A := Finset.mem_union.mpr (Or.inl hi)
          have hiP0 : i ∉ P0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hiA
          have hiN0 : i ∉ N0 := by
            intro h
            exact (Finset.disjoint_left.mp hPN) hp
              (Finset.filter_subset _ _ h)
          exact hZ0 i (Finset.mem_sdiff.mpr
            ⟨hPT hp, not_union hiP0 hiN0⟩)
        · rcases hn with ⟨b, hb, rfl⟩
          have hbA : b ∈ A := by
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            exact ⟨-b, hi, by simp⟩
          have hbP0 : b ∉ P0 := by
            intro h
            exact (Finset.disjoint_left.mp hPN) (Finset.filter_subset _ _ h) hb
          have hbN0 : b ∉ N0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hbA
          have hz := hZ0 b (Finset.mem_sdiff.mpr
            ⟨hNT hb, not_union hbP0 hbN0⟩)
          simpa [inner_neg_left] using hz
        · have hiA : i ∈ A := Finset.mem_union.mpr (Or.inl hi)
          have hiP0 : i ∉ P0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hiA
          have hiN0 : i ∉ N0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hiA
          exact hZ0 i (Finset.mem_sdiff.mpr
            ⟨hz.1, not_union hiP0 hiN0⟩)
        · rcases hzneg with ⟨b, hb, rfl⟩
          have hbA : b ∈ A := by
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            exact ⟨-b, hi, by simp⟩
          have hbP0 : b ∉ P0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hbA
          have hbN0 : b ∉ N0 := by
            intro h
            exact (Finset.mem_filter.mp h).2 hbA
          have hz := hZ0 b (Finset.mem_sdiff.mpr
            ⟨hb.1, not_union hbP0 hbN0⟩)
          simpa [inner_neg_left] using hz
      have hA0 : ∀ b ∈ A, ⟪b, x⟫_ℝ = 0 := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hGenZero b hb
        · rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
          rw [inner_neg_left, hGenZero i hi]
          simp
      have hxC : x ∈ signCell T P N := by
        apply mem_signCell.mpr
        refine ⟨?_, ?_, ?_⟩
        · intro b hb
          by_cases hbA : b ∈ A
          · rw [hA0 b hbA]
          · exact hP0 b (Finset.mem_filter.mpr ⟨hb, hbA⟩)
        · intro b hb
          by_cases hbA : b ∈ A
          · rw [inner_neg_left, hA0 b hbA]
            simp
          · exact hN0 b (Finset.mem_filter.mpr ⟨hb, hbA⟩)
        · intro b hb
          have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
          have hbNot := (Finset.mem_sdiff.mp hb).2
          have hbP0 : b ∉ P0 := by
            intro h
            exact hbNot (Finset.mem_union.mpr (Or.inl (Finset.filter_subset _ _ h)))
          have hbN0 : b ∉ N0 := by
            intro h
            exact hbNot (Finset.mem_union.mpr (Or.inr (Finset.filter_subset _ _ h)))
          exact hZ0 b (Finset.mem_sdiff.mpr
            ⟨hbT, not_union hbP0 hbN0⟩)
      have hsumZero : (∑ i ∈ c.support, c i * ⟪i, x⟫_ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hGenZero i hi]
        simp
      have haZero : ⟪a, x⟫_ℝ = 0 := by
        rw [hInnerSum x, hsumZero]
      have hxFace : x ∈ exposedFace (signCell T P N : PointedCone ℝ E) a :=
        mem_exposedFace.mpr ⟨hxC, haZero⟩
      exact (hDmem x).mpr hxFace
  have hEq : D = signCell T P0 N0 := by
    apply ProperCone.ext
    intro x
    exact hDmemCell x
  exact mem_hyperplaneArrangementFamily_iff.mpr
    ⟨P0, N0, hP0T, hN0T, hP0N0, hEq⟩


/-- Finite central hyperplane arrangements form a complete polyhedral fan. -/
theorem hyperplaneArrangementFamily_isPolyhedralFan [CompleteSpace E] [DecidableEq E]
    (T : Finset E) : IsPolyhedralFan (hyperplaneArrangementFamily T) where
  faces_mem := fun _ hC _ hD => hyperplaneArrangementFamily_faces_mem hC hD
  inter_common := by
    intro C hC D hD
    obtain ⟨G, hG, hcommon, _, _⟩ := hyperplaneArrangementFamily_inter_common hC hD
    exact ⟨G, hG, hcommon⟩
  covers := hyperplaneArrangementFamily_covers T

/-- Distinct cells of a central hyperplane arrangement have disjoint ordinary interiors. -/
theorem hyperplaneArrangementFamily_interiors_disjoint [CompleteSpace E] [DecidableEq E]
    {T : Finset E} {C D : ProperCone ℝ E}
    (hC : C ∈ hyperplaneArrangementFamily T) (hD : D ∈ hyperplaneArrangementFamily T)
    (hne : C ≠ D) :
    interior (C : Set E) ∩ interior (D : Set E) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hne (hyperplaneArrangementFamily_eq_of_interiors_intersect hC hD hx.1 hx.2)

/-- Every sign cell in a finite central hyperplane arrangement has a finite half-space
representation, using the signed arrangement normals themselves. -/
theorem hyperplaneArrangementFamily_hasDualFGCells [CompleteSpace E] [DecidableEq E]
    (T : Finset E) : HasDualFGCells (hyperplaneArrangementFamily T) := by
  classical
  intro C hC
  obtain ⟨P, N, _, _, _, rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hC
  change (PointedCone.dual (innerₗ E) (signCellNormals T P N : Set E)).DualFG (innerₗ E)
  exact PointedCone.DualFG.dual_of_finset (innerₗ E) (signCellNormals T P N)

/-- Choose a point in a finite-dual cone that is strict on every inequality that can be strict.
The witness is the sum of one point witnessing each such inequality. -/
theorem exists_strict_point_for_finite_dual [CompleteSpace E] [DecidableEq E]
    (S : Finset E) :
    ∃ x ∈ coneDual (S : Set E), ∀ v ∈ S,
      (∃ y, y ∈ coneDual (S : Set E) ∧ 0 < ⟪v, y⟫_ℝ) →
        0 < ⟪v, x⟫_ℝ := by
  classical
  let D := coneDual (S : Set E)
  let P := S.filter (fun v => ∃ y, y ∈ D ∧ 0 < ⟪v, y⟫_ℝ)
  have hWitness (v : E) (hv : v ∈ P) : ∃ y, y ∈ D ∧ 0 < ⟪v, y⟫_ℝ :=
    (Finset.mem_filter.mp hv).2
  let w : E → E := fun v =>
    if hv : v ∈ P then Classical.choose (hWitness v hv) else 0
  have hw (v : E) (hv : v ∈ P) : w v ∈ D ∧ 0 < ⟪v, w v⟫_ℝ := by
    dsimp [w]
    rw [dite_eq_left hv]
    exact Classical.choose_spec (hWitness v hv)
  let x := ∑ v ∈ P, w v
  have hx : x ∈ D := by
    change x ∈ coneDual (S : Set E)
    apply Submodule.sum_mem
    intro v hv
    exact (hw v hv).1
  refine ⟨x, hx, ?_⟩
  intro v hv hpositive
  have hvP : v ∈ P := Finset.mem_filter.mpr ⟨hv, hpositive⟩
  have hsum : ⟪v, x⟫_ℝ = ∑ u ∈ P, ⟪v, w u⟫_ℝ := by
    simp [x, inner_sum]
  have hterms : ∀ u ∈ P, 0 ≤ ⟪v, w u⟫_ℝ := by
    intro u hu
    exact (mem_coneDual.mp (hw u hu).1) hv
  have hle := Finset.single_le_sum hterms hvP
  rw [hsum]
  exact lt_of_lt_of_le (hw v hvP).2 hle

/-- Collect one finite half-space representation for every cell in a finite fan. -/
noncomputable def fanNormalSet [CompleteSpace E] [DecidableEq E]
    (F : Fan E) (hF : HasDualFGCells F) : Finset E := by
  classical
  exact F.attach.biUnion (fun C => Classical.choose (hF C.1 C.2))

theorem mem_fanNormalSet [CompleteSpace E] [DecidableEq E]
    {F : Fan E} {hF : HasDualFGCells F} {C : ProperCone ℝ E}
    (hC : C ∈ F) {s : E} (hs : s ∈ Classical.choose (hF C hC)) :
    s ∈ fanNormalSet F hF := by
  classical
  change s ∈ F.attach.biUnion (fun C => Classical.choose (hF C.1 C.2))
  apply Finset.mem_biUnion.mpr
  exact ⟨⟨C, hC⟩, Finset.mem_attach _ _, hs⟩

/-- The central arrangement of all finite half-space normals of a covering cone family refines that
family. The proof needs coverage, but not the fan intersection axioms: a cell chooses a point strict
on every inequality that can be strict, and a member cone containing that point contains the whole
cell. -/
theorem hyperplaneArrangementFamily_refines_of_covering_dualFG [CompleteSpace E] [DecidableEq E]
    {F : Fan E} (hCover : (⋃ C ∈ F, (C : Set E)) = Set.univ)
    (hFdual : HasDualFGCells F) :
    Refines (hyperplaneArrangementFamily (fanNormalSet F hFdual)) F := by
  classical
  let T := fanNormalSet F hFdual
  intro D hD
  obtain ⟨P, N, hPT, hNT, hPN, rfl⟩ := mem_hyperplaneArrangementFamily_iff.mp hD
  let S := signCellNormals T P N
  obtain ⟨x₀, hx₀, hstrict⟩ := exists_strict_point_for_finite_dual S
  have hx₀cell : x₀ ∈ signCell T P N := by
    change x₀ ∈ coneDual (S : Set E)
    exact hx₀
  have hsign₀ := mem_signCell.mp hx₀cell
  have hx₀cover : x₀ ∈ ⋃ C ∈ F, (C : Set E) := by
    rw [hCover]
    simp
  rcases Set.mem_iUnion.mp hx₀cover with ⟨C, hCmem⟩
  rcases Set.mem_iUnion.mp hCmem with ⟨hCF, hx₀C⟩
  let R := Classical.choose (hFdual C hCF)
  have hRrep : (coneDual (R : Set E) : Set E) = (C : Set E) := by
    have hpoint :
        (coneDual (R : Set E) : PointedCone ℝ E) = (C : PointedCone ℝ E) := by
      change PointedCone.dual (innerₗ E) (R : Set E) = (C : PointedCone ℝ E)
      exact Classical.choose_spec (hFdual C hCF)
    exact congrArg (fun K : PointedCone ℝ E => (K : Set E)) hpoint
  have hRsubT : ∀ s ∈ R, s ∈ T := by
    intro s hs
    exact mem_fanNormalSet hCF hs
  have hx₀R : ∀ s ∈ R, 0 ≤ ⟪s, x₀⟫_ℝ := by
    intro s hs
    have hx₀' : x₀ ∈ (coneDual (R : Set E) : Set E) := by
      rw [hRrep]
      exact hx₀C
    exact (mem_coneDual.mp hx₀') hs
  have hcell_subset : (signCell T P N : Set E) ⊆ (C : Set E) := by
    intro y hy
    have hyS : y ∈ coneDual (S : Set E) := by
      change y ∈ signCell T P N
      exact hy
    rcases mem_signCell.mp hy with ⟨hP, hN, hZ⟩
    have hyR : y ∈ coneDual (R : Set E) := by
      apply mem_coneDual.mpr
      intro s hs
      have hsT : s ∈ T := hRsubT s hs
      by_cases hsP : s ∈ P
      · exact hP s hsP
      · by_cases hsN : s ∈ N
        · have hnegS : -s ∈ S := by
            simp [S, signCellNormals, hsT, hsN]
          have hx₀Neg : ⟪-s, x₀⟫_ℝ = 0 := by
            have hnonneg := hx₀R s hs
            have hnonpos : ⟪s, x₀⟫_ℝ ≤ 0 := by
              have h := hsign₀.2.1 s hsN
              simpa [inner_neg_left] using h
            have hzero : ⟪s, x₀⟫_ℝ = 0 := le_antisymm hnonpos hnonneg
            simpa [inner_neg_left] using hzero
          have hnoPos : ¬ ∃ z, z ∈ signCell T P N ∧ 0 < ⟪-s, z⟫_ℝ := by
            intro hex
            have hpos := hstrict (-s) hnegS hex
            exact (ne_of_gt hpos) hx₀Neg
          have hyNeg : ⟪-s, y⟫_ℝ = 0 := by
            have hnonneg : 0 ≤ ⟪-s, y⟫_ℝ := (mem_coneDual.mp hyS) hnegS
            have hnotpos : ¬ 0 < ⟪-s, y⟫_ℝ := by
              intro hpos
              exact hnoPos ⟨y, hy, hpos⟩
            linarith
          have hyzero : ⟪s, y⟫_ℝ = 0 := by
            simpa [inner_neg_left] using hyNeg
          rw [hyzero]
        · have hz := hZ s (Finset.mem_sdiff.mpr
            ⟨hsT, by
              intro h
              rcases Finset.mem_union.mp h with hp | hn
              · exact hsP hp
              · exact hsN hn⟩)
          rw [hz]
    rw [← hRrep]
    exact hyR
  exact ⟨C, hCF, hcell_subset⟩

/-- The central arrangement of a covering polyhedral fan's finite dual normals refines the fan. -/
theorem hyperplaneArrangementFamily_refines_of_dualFG [CompleteSpace E] [DecidableEq E]
    {F : Fan E} (hF : IsPolyhedralFan F) (hFdual : HasDualFGCells F) :
    Refines (hyperplaneArrangementFamily (fanNormalSet F hFdual)) F :=
  hyperplaneArrangementFamily_refines_of_covering_dualFG hF.covers hFdual

/-- Construct compact, overlap-compatible local patches by cutting a compact seam with the central
hyperplane arrangement of all finite dual normals of a complete polyhedral fan. Each fine patch is
contained in a coarse fan cell, so its normal constraints inherit the coarse toric label. -/
theorem compactSet_hyperplaneArrangement_patchCover [CompleteSpace E] [DecidableEq E]
    (K : Set E) (hK : IsCompact K) {F : Fan E}
    (hF : IsPolyhedralFan F) (hFdual : HasDualFGCells F) :
    (∀ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
      IsCompact (K ∩ (C : Set E))) ∧
      K = ⋃ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
        K ∩ (C : Set E) ∧
      (∀ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
        ∃ D ∈ F, (K ∩ (C : Set E)) ⊆ (D : Set E)) ∧
      (∀ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
        ∀ D ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
          ∃ G ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
            (K ∩ (C : Set E)) ∩ (K ∩ (D : Set E)) = K ∩ (G : Set E)) ∧
      (∀ C ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual),
        ∀ D ∈ hyperplaneArrangementFamily (fanNormalSet F hFdual), C ≠ D →
          interior (K ∩ (C : Set E)) ∩ interior (K ∩ (D : Set E)) = ∅) := by
  let fine : Fan E := hyperplaneArrangementFamily (fanNormalSet F hFdual)
  have hfine : IsPolyhedralFan fine :=
    hyperplaneArrangementFamily_isPolyhedralFan (fanNormalSet F hFdual)
  have href : Refines fine F :=
    hyperplaneArrangementFamily_refines_of_dualFG hF hFdual
  have hcover := compactSet_fanRefinement_patchCover K hK href hfine
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact hcover.1 C hC
  · simpa [fine] using hcover.2.1
  · intro C hC
    exact hcover.2.2 C hC
  · intro C hC D hD
    exact compactSet_fanRefinement_patch_intersection K hfine C D hC hD
  · intro C hC D hD hne
    have hCint : interior (K ∩ (C : Set E)) ⊆ interior (C : Set E) :=
      interior_mono Set.inter_subset_right
    have hDint : interior (K ∩ (D : Set E)) ⊆ interior (D : Set E) :=
      interior_mono Set.inter_subset_right
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' : x ∈ interior (C : Set E) ∩ interior (D : Set E) :=
      ⟨hCint hx.1, hDint hx.2⟩
    rw [hyperplaneArrangementFamily_interiors_disjoint hC hD hne] at hx'
    simpa using hx'


end FanRefinement
end CRNT
