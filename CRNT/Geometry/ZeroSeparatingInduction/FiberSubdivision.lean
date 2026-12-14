import CRNT.Geometry.ZeroSeparatingInduction.BinaryWordChains

namespace CRNT

namespace ZeroSeparatingInduction

open scoped Pointwise
open scoped InnerProductSpace
open ZeroSeparatingCurve2D

/-! ## Filling a projected tile between its boundary graphs

This is the set-theoretic part of Craciun v3, §7.4.3, Case 1.2. A face whose last projection
lowers dimension has vertical fibers bounded by its already-constructed boundary neighborhoods.
The fill below records the exact region between those graphs over one projected tile. Optional
endpoints also cover the paper's unbounded-face case, where only one boundary graph is present.
-/

/-- The allowed interval in one projection fiber. Missing endpoints represent an unbounded side. -/
def projectionFiberInterval (lower upper : Option ℝ) : Set ℝ :=
  match lower, upper with
  | none, none => Set.univ
  | some a, none => Set.Ici a
  | none, some b => Set.Iic b
  | some a, some b => Set.Icc a b

/-- The region over `base` filled between lower and upper boundary graphs in the last coordinate.
For each projected point, the fiber is the full interval between its boundary values, with either
endpoint allowed to be absent for an unbounded face. -/
def projectionFiberBand {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → Option ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | let y := forgetLastCoordinate n x
    y ∈ base ∧ x (Fin.last n) ∈ projectionFiberInterval (lower y) (upper y)}

/-- Membership in a fiber band is exactly base membership plus membership of the last coordinate
in the corresponding endpoint interval. -/
theorem mem_projectionFiberBand_snoc_iff {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → Option ℝ) (y : Fin n → ℝ) (t : ℝ) :
    Fin.snoc y t ∈ projectionFiberBand base lower upper ↔
      y ∈ base ∧ t ∈ projectionFiberInterval (lower y) (upper y) := by
  simp [projectionFiberBand, forgetLastCoordinate]

/-! ### Thickening a zero-bit graph

The zero-bit case of the v3 construction lifts each tile center through a face whose projection is
bijective, then thickens that graph by a small amount in the deleted coordinate. The lemmas here
record the exact projected base, compactness, and thickness of that neighborhood. The face-profile
equivalence above supplies the graph section; its smooth or affine realization is a separate input.
-/

/-- A transverse tube of radius `radius` around a coordinate graph over `base`. -/
def projectionFiberTube {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) (radius : ℝ) : Set (Fin (n + 1) → ℝ) :=
  projectionFiberBand base (fun y => some (center y - radius))
    (fun y => some (center y + radius))

/-- The fiber of a filled tile over `y` is the whole interval between its boundary graphs, with no
gaps. This is the exact fiber property used when Case 1.2 declares the preimage of a lower tile to
be one tile in the new dimension. -/
theorem projectionFiberBand_snoc_fiber {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → Option ℝ) (y : Fin n → ℝ) (hy : y ∈ base) :
    {t | Fin.snoc y t ∈ projectionFiberBand base lower upper} =
      projectionFiberInterval (lower y) (upper y) := by
  classical
  ext t
  simp [mem_projectionFiberBand_snoc_iff, hy]

/-- If every projected point has a nonempty vertical interval, filling the fibers projects onto
exactly the original tile. Thus the last-bit-one construction preserves the prescribed projection
of every tile. -/
theorem projectionFiberBand_projects_onto_base {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → Option ℝ)
    (hnonempty : ∀ y ∈ base, (projectionFiberInterval (lower y) (upper y)).Nonempty) :
    forgetLastCoordinate n '' projectionFiberBand base lower upper = base := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, hxy⟩
    simpa [hxy] using hx.1
  · intro y hy
    obtain ⟨t, ht⟩ := hnonempty y hy
    refine ⟨Fin.snoc y t, ?_, ?_⟩
    · exact (mem_projectionFiberBand_snoc_iff base lower upper y t).2 ⟨hy, ht⟩
    · simp [forgetLastCoordinate]

/-- Intersecting a filled region with the preimage of one projected tile gives exactly the
corresponding full-fiber tile. This formalizes the tile definition in Case 1.2 of the induction. -/
theorem projectionFiberBand_restrict_to_tile {n : ℕ} (base tile : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → Option ℝ) (htile : tile ⊆ base) :
    projectionFiberBand base lower upper ∩
        {x | forgetLastCoordinate n x ∈ tile} =
      projectionFiberBand tile lower upper := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, projectionFiberBand]
  constructor
  · rintro ⟨⟨hbase, hfiber⟩, htile'⟩
    exact ⟨htile', hfiber⟩
  · rintro ⟨htile', hfiber⟩
    exact ⟨⟨htile htile', hfiber⟩, htile'⟩

/-! ## Equal-width subdivision of a bounded fiber

The paper next subdivides each bounded vertical fiber into intervals whose last-coordinate width
is at most the prescribed `tilde epsilon`. The finite interpolation already used for tile scales
provides the subdivision points; the lemmas below calculate the width of every resulting strip.
-/

/-- The `i`th subdivision point on the vertical fiber over `y`, using the existing equally-spaced
finite interpolation. There are `m + 1` closed strips between the `m + 2` points. -/
noncomputable def projectionFiberSubdivisionEndpoint {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 2)) (y : Fin n → ℝ) : ℝ :=
  tileScaleInterpolation (lower y) (upper y) i

/-- One closed strip in the equal subdivision of each bounded vertical fiber. -/
def projectionFiberSubdivisionTile {n m : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 1)) : Set (Fin (n + 1) → ℝ) :=
  {x | let y := forgetLastCoordinate n x
    y ∈ base ∧
      projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ x (Fin.last n) ∧
      x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper i.succ y}

/-- Membership in one subdivision tile is membership in the projected base and the closed
interval between its two adjacent interpolation points. -/
theorem mem_projectionFiberSubdivisionTile_snoc_iff {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (i : Fin (m + 1)) (y : Fin n → ℝ) (t : ℝ) :
    Fin.snoc y t ∈ projectionFiberSubdivisionTile base lower upper i ↔
      y ∈ base ∧
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ t ∧
        t ≤ projectionFiberSubdivisionEndpoint lower upper i.succ y := by
  simp [projectionFiberSubdivisionTile, projectionFiberSubdivisionEndpoint, forgetLastCoordinate]

/-- Restricting the projected base can only shrink a fiber subdivision tile. -/
theorem projectionFiberSubdivisionTile_mono {n m : ℕ}
    {base₁ base₂ : Set (Fin n → ℝ)} (hbase : base₁ ⊆ base₂)
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 1)) :
    projectionFiberSubdivisionTile base₁ lower upper i ⊆
      projectionFiberSubdivisionTile base₂ lower upper i := by
  intro x hx
  change (let y := forgetLastCoordinate n x
    y ∈ base₁ ∧ projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤
      x (Fin.last n) ∧ x (Fin.last n) ≤
        projectionFiberSubdivisionEndpoint lower upper i.succ y) at hx
  change (let y := forgetLastCoordinate n x
    y ∈ base₂ ∧ projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤
      x (Fin.last n) ∧ x (Fin.last n) ≤
        projectionFiberSubdivisionEndpoint lower upper i.succ y)
  exact ⟨hbase hx.1, hx.2.1, hx.2.2⟩

/-- Every adjacent pair of subdivision points has the same vertical width. -/
theorem projectionFiberSubdivisionEndpoint_gap {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 1)) (y : Fin n → ℝ) :
    projectionFiberSubdivisionEndpoint lower upper i.succ y -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y =
      (upper y - lower y) / ((m + 1 : ℕ) : ℝ) := by
  dsimp [projectionFiberSubdivisionEndpoint, tileScaleInterpolation]
  push_cast
  have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- If every fiber has total height at most `m + 1` times `epsilon`, then each closed subdivision
tile has last-coordinate width at most `epsilon`. -/
theorem projectionFiberSubdivisionEndpoint_gap_le {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ) (epsilon : ℝ)
    (hheight : ∀ y ∈ base,
      upper y - lower y ≤ ((m + 1 : ℕ) : ℝ) * epsilon)
    (i : Fin (m + 1)) (y : Fin n → ℝ) (hy : y ∈ base) :
    projectionFiberSubdivisionEndpoint lower upper i.succ y -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ epsilon := by
  rw [projectionFiberSubdivisionEndpoint_gap]
  rw [div_le_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ))]
  nlinarith [hheight y hy]

/-- Any bounded fiber height can be split into finitely many equal strips of width at most a
prescribed positive `epsilon`. -/
theorem exists_fiberSubdivision_count {height epsilon : ℝ}
    (hheight : 0 ≤ height) (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, height ≤ ((m + 1 : ℕ) : ℝ) * epsilon := by
  obtain ⟨N, hN⟩ := exists_nat_gt (height / epsilon)
  have hNpos : 0 < N := by
    by_contra h
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    have hquot : 0 ≤ height / epsilon := div_nonneg hheight hepsilon.le
    exact (not_lt_of_ge hquot) (by simpa using hN)
  have hNcast : height / epsilon < (N : ℝ) := by exact_mod_cast hN
  have hmul : height < (N : ℝ) * epsilon := (div_lt_iff₀ hepsilon).mp hNcast
  have hsucc : N - 1 + 1 = N := by omega
  refine ⟨N - 1, ?_⟩
  have hcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hsucc
  rw [hcast]
  exact hmul.le

/-- A common subdivision count works for every fiber over `base` whenever their heights share a
finite upper bound. -/
theorem exists_uniform_fiberSubdivision_count {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) {height epsilon : ℝ}
    (hheight : 0 ≤ height) (hwidth : ∀ y ∈ base, upper y - lower y ≤ height)
    (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, ∀ y ∈ base, upper y - lower y ≤ ((m + 1 : ℕ) : ℝ) * epsilon := by
  obtain ⟨m, hm⟩ := exists_fiberSubdivision_count hheight hepsilon
  exact ⟨m, fun y hy => (hwidth y hy).trans hm⟩

/-- One finite equal subdivision controls every bounded fiber over `base` to last-coordinate width
at most `epsilon`. -/
theorem exists_uniform_projectionFiberSubdivision {n : ℕ} (base : Set (Fin n → ℝ))
    (lower upper : (Fin n → ℝ) → ℝ) {height epsilon : ℝ}
    (hheight : 0 ≤ height) (hwidth : ∀ y ∈ base, upper y - lower y ≤ height)
    (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, ∀ y ∈ base, ∀ i : Fin (m + 1),
      projectionFiberSubdivisionEndpoint lower upper i.succ y -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ epsilon := by
  obtain ⟨m, hm⟩ := exists_uniform_fiberSubdivision_count base lower upper
    hheight hwidth hepsilon
  refine ⟨m, ?_⟩
  intro y hy i
  exact projectionFiberSubdivisionEndpoint_gap_le base lower upper epsilon hm i y hy

/-- Every interpolation point stays between its prescribed endpoints. -/
theorem tileScaleInterpolation_bounds {m : ℕ} {lo hi : ℝ} (hlohi : lo ≤ hi)
    (i : Fin (m + 2)) :
    lo ≤ tileScaleInterpolation lo hi i ∧ tileScaleInterpolation lo hi i ≤ hi := by
  by_cases hsame : lo = hi
  · subst hi
    simp [tileScaleInterpolation]
  · have hlt : lo < hi := lt_of_le_of_ne hlohi hsame
    have hmono := strictMono_tileScaleInterpolation (n := m) hlt
    constructor
    · have h := hmono.monotone (Fin.zero_le i)
      simpa [tileScaleInterpolation_endpoints] using h
    · have h := hmono.monotone (Fin.le_last i)
      simpa [tileScaleInterpolation_endpoints] using h

/-- Every in-range one-ending word receives a strictly positive interpolated tilde scale. The
ordinary chains interpolate between positive zero-ending endpoints; the all-ones chain starts at
zero, but every nonempty word on it has a positive interpolation index. -/
theorem coherentBinaryWordTileScale_pos_of_getLast_true {n : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (w : List Bool) (hw : w.length ≤ n)
    (hlast : w.getLast? = some true) :
    0 < coherentBinaryWordTileScale n q w hw := by
  classical
  cases hidx : binaryWordChainIndex w with
  | mk chain k =>
      cases chain with
      | none =>
          have hword : w = List.replicate k true := by
            simpa [hidx] using binaryWordChainIndex_reconstruct w
          have hkpos : 0 < k := by
            have hlen : 1 ≤ w.length := by
              cases w with
              | nil => simp at hlast
              | cons b bs => simp
            rw [hword] at hlen
            simp only [List.length_replicate] at hlen
            exact hlen
          have hk : (List.replicate k true).length ≤ n := by
            rw [← hword]
            exact hw
          have hendpoint : 0 < binaryWordAllOnesEndpointScale n q :=
            pow_pos hq0 _
          have hindex : 0 < ((k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
            div_pos (by exact_mod_cast hkpos) (by positivity)
          subst w
          change 0 < binaryWordTileScale n (binaryWordLowerEndpointScale n q)
            (binaryWordUpperEndpointScale n q) (binaryWordAllOnesEndpointScale n q)
            (List.replicate k true) hk
          rw [binaryWordTileScale_on_allOnes
            (binaryWordLowerEndpointScale n q) (binaryWordUpperEndpointScale n q)
            (binaryWordAllOnesEndpointScale n q) k hk]
          simpa [tileScaleInterpolation] using
            (mul_pos hendpoint hindex)
      | some p =>
          have hword : w = p ++ [false] ++ List.replicate k true := by
            simpa [hidx] using binaryWordChainIndex_reconstruct w
          have hbase : p.length + 1 ≤ n := by
            have hlen := congrArg List.length hword
            simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_replicate] at hlen
            omega
          subst w
          have hindex : k < n - (p.length + 1) + 2 :=
            binaryWordChainWord_scaleIndex_lt p k hw
          have hlower : 0 < binaryWordLowerEndpointScale n q p := pow_pos hq0 _
          have hendpoints := binaryWordLowerEndpointScale_lt_upper hq0 hq1 hbase
          have hbounds := tileScaleInterpolation_bounds hendpoints.le
            (⟨k, hindex⟩ : Fin (n - (p.length + 1) + 2))
          change 0 < binaryWordTileScale n (binaryWordLowerEndpointScale n q)
            (binaryWordUpperEndpointScale n q) (binaryWordAllOnesEndpointScale n q)
            (p ++ [false] ++ List.replicate k true) hw
          rw [binaryWordTileScale_on_chainWord
            (binaryWordLowerEndpointScale n q) (binaryWordUpperEndpointScale n q)
            (binaryWordAllOnesEndpointScale n q) p k hw]
          exact lt_of_lt_of_le hlower hbounds.1

/-- Every point in a bounded interval belongs to one adjacent strip of its finite equal
interpolation. The index is the floored normalized position, capped at the final strip. -/
theorem exists_tileScaleInterpolation_segment {m : ℕ} {lo hi t : ℝ}
    (hlohi : lo ≤ hi) (htlo : lo ≤ t) (hthi : t ≤ hi) :
    ∃ i : Fin (m + 1),
      tileScaleInterpolation lo hi i.castSucc ≤ t ∧
      t ≤ tileScaleInterpolation lo hi i.succ := by
  classical
  by_cases hsame : lo = hi
  · subst hi
    have ht : t = lo := le_antisymm hthi htlo
    subst t
    refine ⟨0, ?_, ?_⟩ <;> simp [tileScaleInterpolation]
  · have hlt : lo < hi := lt_of_le_of_ne hlohi hsame
    let N : ℝ := ((m + 1 : ℕ) : ℝ)
    let gap : ℝ := (hi - lo) / N
    have hNpos : 0 < N := by positivity
    have hNne : N ≠ 0 := ne_of_gt hNpos
    have hgap : 0 < gap := div_pos (sub_pos.mpr hlt) hNpos
    let u : ℝ := (t - lo) / gap
    have hu0 : 0 ≤ u := by
      dsimp [u]
      exact div_nonneg (sub_nonneg.mpr htlo) hgap.le
    have huN : u ≤ N := by
      dsimp [u]
      calc
        (t - lo) / gap ≤ (hi - lo) / gap :=
          div_le_div_of_nonneg_right (sub_le_sub_right hthi lo) hgap.le
        _ = N := by
          dsimp [gap]
          field_simp [hNne, ne_of_gt (sub_pos.mpr hlt)]
    have hgap_mul : gap * u = t - lo := by
      dsimp [u]
      field_simp [ne_of_gt hgap]
    let k : ℕ := min m (Nat.floor u)
    have hfloor_le : Nat.floor u ≤ m + 1 := Nat.floor_le_of_le (by simpa [N] using huN)
    have hk_le_m : k ≤ m := by dsimp [k]; exact Nat.min_le_left _ _
    have hku : (k : ℝ) ≤ u := by
      by_cases hfloor : Nat.floor u ≤ m
      · have hk : k = Nat.floor u := by dsimp [k]; exact min_eq_right hfloor
        rw [hk]
        exact Nat.floor_le hu0
      · have hmLt : m < Nat.floor u := Nat.lt_of_not_ge hfloor
        have hmSucc : m + 1 ≤ Nat.floor u := Nat.succ_le_of_lt hmLt
        have hfeq : Nat.floor u = m + 1 := Nat.le_antisymm hfloor_le hmSucc
        have hk : k = m := by dsimp [k]; rw [hfeq]; simp
        rw [hk]
        have hcast : (m : ℝ) ≤ (Nat.floor u : ℝ) := by
          exact_mod_cast (Nat.le_of_lt hmLt)
        exact hcast.trans (Nat.floor_le hu0)
    have hu_k_succ : u ≤ (k + 1 : ℕ) := by
      by_cases hfloor : Nat.floor u ≤ m
      · have hk : k = Nat.floor u := by dsimp [k]; exact min_eq_right hfloor
        rw [hk]
        simpa [Nat.cast_add] using (Nat.lt_floor_add_one u).le
      · have hmLt : m < Nat.floor u := Nat.lt_of_not_ge hfloor
        have hmSucc : m + 1 ≤ Nat.floor u := Nat.succ_le_of_lt hmLt
        have hfeq : Nat.floor u = m + 1 := Nat.le_antisymm hfloor_le hmSucc
        have hk : k = m := by dsimp [k]; rw [hfeq]; simp
        rw [hk]
        simpa [N] using huN
    let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk_le_m⟩
    have hpoint (j : Fin (m + 2)) :
        tileScaleInterpolation lo hi j = lo + gap * (j.val : ℝ) := by
      dsimp [tileScaleInterpolation, gap, N]
      have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hden]
    have hleft : tileScaleInterpolation lo hi i.castSucc = lo + gap * (k : ℝ) := by
      rw [hpoint]
      simp [i]
    have hright : tileScaleInterpolation lo hi i.succ =
        lo + gap * ((k + 1 : ℕ) : ℝ) := by
      rw [hpoint]
      simp [i]
    have hleft_le : lo + gap * (k : ℝ) ≤ t := by
      have hmul := mul_le_mul_of_nonneg_left hku hgap.le
      rw [hgap_mul] at hmul
      linarith
    have hright_ge : t ≤ lo + gap * ((k + 1 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hu_k_succ hgap.le
      rw [hgap_mul] at hmul
      linarith
    exact ⟨i, by rw [hleft]; exact hleft_le, by rw [hright]; exact hright_ge⟩

/-- Membership in the bounded-endpoint specialization of `projectionFiberBand`. -/
theorem mem_projectionFiberBand_bounded_iff {n : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    x ∈ projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)) ↔
      forgetLastCoordinate n x ∈ base ∧
        lower (forgetLastCoordinate n x) ≤ x (Fin.last n) ∧
        x (Fin.last n) ≤ upper (forgetLastCoordinate n x) := by
  change (let y := forgetLastCoordinate n x
    y ∈ base ∧ x (Fin.last n) ∈ projectionFiberInterval (some (lower y)) (some (upper y))) ↔ _
  simp [projectionFiberInterval]

/-- Each bounded-endpoint subdivision tile stays inside its filled fiber band. -/
theorem projectionFiberSubdivisionTile_subset_band {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin (m + 1)) :
    projectionFiberSubdivisionTile base lower upper i ⊆
      projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)) := by
  intro x hx
  change (let y := forgetLastCoordinate n x
    y ∈ base ∧
      projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ x (Fin.last n) ∧
      x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper i.succ y) at hx
  let y := forgetLastCoordinate n x
  have hy : y ∈ base := by simpa [y] using hx.1
  have hboundsLeft := tileScaleInterpolation_bounds (m := m) (horder y hy) i.castSucc
  have hboundsRight := tileScaleInterpolation_bounds (m := m) (horder y hy) i.succ
  have hleft := hboundsLeft.1
  have hright := hboundsRight.2
  have hleft' : lower y ≤ projectionFiberSubdivisionEndpoint lower upper i.castSucc y := by
    simpa [projectionFiberSubdivisionEndpoint] using hleft
  have hright' : projectionFiberSubdivisionEndpoint lower upper i.succ y ≤ upper y := by
    simpa [projectionFiberSubdivisionEndpoint] using hright
  apply (mem_projectionFiberBand_bounded_iff base lower upper x).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [y] using hx.1
  · exact hleft'.trans hx.2.1
  · exact hx.2.2.trans hright'

/-- The filled bounded fiber band is exactly the union of its equal-width subdivision tiles. -/
theorem projectionFiberBand_bounded_eq_iUnion_subdivisionTiles {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) :
    projectionFiberBand base (fun y => some (lower y)) (fun y => some (upper y)) =
      ⋃ i : Fin (m + 1), projectionFiberSubdivisionTile base lower upper i := by
  ext x
  constructor
  · intro hx
    obtain ⟨ybase, hlow, hhigh⟩ :=
      (mem_projectionFiberBand_bounded_iff base lower upper x).1 hx
    obtain ⟨i, htileLow, htileHigh⟩ :=
      exists_tileScaleInterpolation_segment (horder _ ybase) hlow hhigh
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change (let y := forgetLastCoordinate n x
      y ∈ base ∧
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤ x (Fin.last n) ∧
        x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper i.succ y)
    exact ⟨ybase, by simpa [projectionFiberSubdivisionEndpoint] using htileLow,
      by simpa [projectionFiberSubdivisionEndpoint] using htileHigh⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact projectionFiberSubdivisionTile_subset_band base lower upper horder i hi

/-- For ordered fiber endpoints, every equal subdivision tile projects onto the whole base. -/
theorem tileScaleInterpolation_monotone_of_le {m : ℕ} {lo hi : ℝ}
    (hlohi : lo ≤ hi) : Monotone (tileScaleInterpolation lo hi : Fin (m + 2) → ℝ) := by
  by_cases hsame : lo = hi
  · subst hi
    intro i j hij
    simp [tileScaleInterpolation]
  · have hlt : lo < hi := lt_of_le_of_ne hlohi hsame
    exact (strictMono_tileScaleInterpolation (n := m) hlt).monotone

/-- Projection onto the lower-dimensional coordinate slice is surjective for each subdivided
tile: over every base point, the fiber interval between consecutive interpolation points is
nonempty. -/
theorem projectionFiberSubdivisionTile_projects_onto_base {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin (m + 1)) :
    forgetLastCoordinate n '' projectionFiberSubdivisionTile base lower upper i = base := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, hxy⟩
    change (let z := forgetLastCoordinate n x
      z ∈ base ∧
        projectionFiberSubdivisionEndpoint lower upper i.castSucc z ≤ x (Fin.last n) ∧
        x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper i.succ z) at hx
    have hy : forgetLastCoordinate n x ∈ base := by simpa using hx.1
    simpa [hxy] using hy
  · intro y hy
    let t := projectionFiberSubdivisionEndpoint lower upper i.castSucc y
    refine ⟨Fin.snoc y t, ?_, ?_⟩
    · apply (mem_projectionFiberSubdivisionTile_snoc_iff base lower upper i y t).2
      refine ⟨hy, le_rfl, ?_⟩
      have hmono := tileScaleInterpolation_monotone_of_le (m := m) (horder y hy)
      exact hmono (Fin.castSucc_le_succ i)
    · simp [forgetLastCoordinate]

/-- An ambient interior point of a fiber tile projects to the interior of its base. This follows
from openness of the coordinate projection and the exact projection identity for each tile. -/
theorem projectionFiberSubdivisionTile_interior_projects_into_interior_base {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin (m + 1))
    {x : Fin (n + 1) → ℝ}
    (hx : x ∈ interior (projectionFiberSubdivisionTile base lower upper i)) :
    forgetLastCoordinate n x ∈ interior base := by
  have himage := image_interior_subset_interior_image_of_isOpenMap
    (forgetLastCoordinate n) (forgetLastCoordinate_isOpenMap n)
    (projectionFiberSubdivisionTile base lower upper i)
  have hximage : forgetLastCoordinate n x ∈
      interior (forgetLastCoordinate n '' projectionFiberSubdivisionTile base lower upper i) :=
    himage ⟨x, hx, rfl⟩
  rwa [projectionFiberSubdivisionTile_projects_onto_base base lower upper horder i] at hximage

/-- Fiber tiles over projected bases with disjoint interiors have disjoint ambient interiors. -/
theorem disjoint_projectionFiberSubdivisionTile_ambientInteriors_of_disjoint_baseInteriors
    {n m₁ m₂ : ℕ} (base₁ base₂ : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder₁ : ∀ y ∈ base₁, lower y ≤ upper y)
    (horder₂ : ∀ y ∈ base₂, lower y ≤ upper y)
    (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1))
    (hbase : interior base₁ ∩ interior base₂ = ∅) :
    interior (projectionFiberSubdivisionTile base₁ lower upper i) ∩
      interior (projectionFiberSubdivisionTile base₂ lower upper j) = ∅ := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hy₁ := projectionFiberSubdivisionTile_interior_projects_into_interior_base
      base₁ lower upper horder₁ i hx₁
    have hy₂ := projectionFiberSubdivisionTile_interior_projects_into_interior_base
      base₂ lower upper horder₂ j hx₂
    have hy : forgetLastCoordinate n x ∈ interior base₁ ∩ interior base₂ := ⟨hy₁, hy₂⟩
    rw [hbase] at hy
    simpa using hy
  · simp

/-- Interpolated fiber endpoints vary continuously with the projected point whenever the two
boundary graphs do. -/
theorem continuous_projectionFiberSubdivisionEndpoint {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 2))
    (hlower : Continuous lower) (hupper : Continuous upper) :
    Continuous (projectionFiberSubdivisionEndpoint lower upper i) := by
  change Continuous (fun y => lower y + (upper y - lower y) *
    ((i.val : ℝ) / ((m + 1 : ℕ) : ℝ)))
  exact hlower.add ((hupper.sub hlower).mul continuous_const)

/-- A subdivided fiber tile is closed when its base is closed and its two boundary graphs are
continuous. -/
theorem isClosed_projectionFiberSubdivisionTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsClosed base) (hlower : Continuous lower) (hupper : Continuous upper)
    (i : Fin (m + 1)) : IsClosed (projectionFiberSubdivisionTile base lower upper i) := by
  have hforget : Continuous (forgetLastCoordinate n :
      (Fin (n + 1) → ℝ) → (Fin n → ℝ)) := by
    apply continuous_pi
    intro j
    exact continuous_apply j.castSucc
  have hlast : Continuous (fun x : Fin (n + 1) → ℝ => x (Fin.last n)) :=
    continuous_apply _
  have hlow : Continuous (fun x : Fin (n + 1) → ℝ =>
      projectionFiberSubdivisionEndpoint lower upper i.castSucc (forgetLastCoordinate n x)) :=
    (continuous_projectionFiberSubdivisionEndpoint lower upper i.castSucc hlower hupper).comp
      hforget
  have hhigh : Continuous (fun x : Fin (n + 1) → ℝ =>
      projectionFiberSubdivisionEndpoint lower upper i.succ (forgetLastCoordinate n x)) :=
    (continuous_projectionFiberSubdivisionEndpoint lower upper i.succ hlower hupper).comp
      hforget
  have hlowClosed := isClosed_le hlow hlast
  have hhighClosed := isClosed_le hlast hhigh
  have hbaseClosed : IsClosed ((forgetLastCoordinate n) ⁻¹' base) := hbase.preimage hforget
  have hset : projectionFiberSubdivisionTile base lower upper i =
      (forgetLastCoordinate n) ⁻¹' base ∩
        ({x | projectionFiberSubdivisionEndpoint lower upper i.castSucc
            (forgetLastCoordinate n x) ≤ x (Fin.last n)} ∩
          {x | x (Fin.last n) ≤ projectionFiberSubdivisionEndpoint lower upper i.succ
            (forgetLastCoordinate n x)}) := by
    ext x
    simp [projectionFiberSubdivisionTile]
  rw [hset]
  exact hbaseClosed.inter (hlowClosed.inter hhighClosed)

/-- A compact projected base remains compact after filling each vertical fiber between continuous
bounded endpoint graphs. This turns the paper's Case 1.2 fill into a compact geometric patch,
which can be used as the domain for finite local-chart covers. -/
theorem isCompact_projectionFiberBand_bounded {n : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) :
    IsCompact (projectionFiberBand base (fun y => some (lower y))
      (fun y => some (upper y))) := by
  classical
  let A := {y : Fin n → ℝ // y ∈ base} × Set.Icc (0 : ℝ) 1
  let fill : A → Fin (n + 1) → ℝ := fun q =>
    Fin.snoc q.1.1 (lower q.1.1 + q.2.1 * (upper q.1.1 - lower q.1.1))
  have hy : Continuous (fun q : A => q.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : A => q.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hfill : Continuous fill := by
    apply continuous_pi
    intro i
    cases i using Fin.lastCases with
    | cast j =>
        simp only [fill, Fin.snoc_castSucc]
        convert (continuous_apply j).comp hy using 1
        ext q
        rfl
    | last =>
        simp only [fill, Fin.snoc_last]
        convert (hlower.comp hy).add (ht.mul ((hupper.comp hy).sub (hlower.comp hy)))
          using 1
        ext q
        rfl
  letI : CompactSpace {y : Fin n → ℝ // y ∈ base} := isCompact_iff_compactSpace.mp hbase
  letI : CompactSpace A := inferInstance
  have hdomain : IsCompact (Set.univ : Set A) := isCompact_univ
  have himage : fill '' (Set.univ : Set A) =
      projectionFiberBand base (fun y => some (lower y))
        (fun y => some (upper y)) := by
    ext x
    constructor
    · rintro ⟨q, -, rfl⟩
      apply (mem_projectionFiberBand_bounded_iff base lower upper (fill q)).2
      have ht0 := q.2.property.1
      have ht1 := q.2.property.2
      have hgap : 0 ≤ upper q.1.1 - lower q.1.1 :=
        sub_nonneg.mpr (horder q.1.1 q.1.property)
      have hlow : lower q.1.1 ≤
            lower q.1.1 + q.2.1 * (upper q.1.1 - lower q.1.1) := by
        nlinarith [mul_nonneg ht0 hgap]
      have hupp : lower q.1.1 + q.2.1 * (upper q.1.1 - lower q.1.1) ≤
            upper q.1.1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hgap]
      have hcoords : q.1.1 ∈ base ∧
          lower q.1.1 ≤ lower q.1.1 + q.2.1 * (upper q.1.1 - lower q.1.1) ∧
          lower q.1.1 + q.2.1 * (upper q.1.1 - lower q.1.1) ≤ upper q.1.1 :=
        ⟨q.1.property, hlow, hupp⟩
      simpa [fill, forgetLastCoordinate] using hcoords
    · intro hx
      have hx' :=
        (mem_projectionFiberBand_bounded_iff base lower upper x).1 hx
      let y := forgetLastCoordinate n x
      let z := x (Fin.last n)
      have hybase : y ∈ base := by simpa [y] using hx'.1
      have hzlow : lower y ≤ z := by simpa [y, z] using hx'.2.1
      have hzhigh : z ≤ upper y := by simpa [y, z] using hx'.2.2
      by_cases heq : lower y = upper y
      · have hz : z = lower y := by
          apply le_antisymm
          · simpa [heq] using hzhigh
          · exact hzlow
        let t : ℝ := 0
        have ht0 : 0 ≤ t := by simp [t]
        have ht1 : t ≤ 1 := by simp [t]
        have hcoord : lower y + t * (upper y - lower y) = z := by
          simp [t, heq, hz]
        let q : A := (⟨y, hybase⟩, ⟨t, ⟨ht0, ht1⟩⟩)
        refine ⟨q, Set.mem_univ q, ?_⟩
        dsimp [fill, q]
        rw [← Fin.snoc_init_self x]
        rw [Fin.snoc_inj]
        exact ⟨by ext i; rfl, hcoord⟩
      · have hlt : lower y < upper y := lt_of_le_of_ne (horder y hybase) heq
        have hgap : 0 < upper y - lower y := sub_pos.mpr hlt
        let t : ℝ := (z - lower y) / (upper y - lower y)
        have ht0 : 0 ≤ t := by
          dsimp [t]
          exact div_nonneg (sub_nonneg.mpr hzlow) hgap.le
        have ht1 : t ≤ 1 := by
          dsimp [t]
          calc
            (z - lower y) / (upper y - lower y) ≤
                (upper y - lower y) / (upper y - lower y) :=
              div_le_div_of_nonneg_right (sub_le_sub_right hzhigh (lower y)) hgap.le
            _ = 1 := div_self (ne_of_gt hgap)
        have hcoord : lower y + t * (upper y - lower y) = z := by
          dsimp [t]
          field_simp [ne_of_gt hgap]
          ring
        let q : A := (⟨y, hybase⟩, ⟨t, ⟨ht0, ht1⟩⟩)
        refine ⟨q, Set.mem_univ q, ?_⟩
        dsimp [fill, q]
        rw [← Fin.snoc_init_self x]
        rw [Fin.snoc_inj]
        exact ⟨by ext i; rfl, hcoord⟩
  rw [← himage]
  exact hdomain.image hfill

/-- Membership in a graph tube is base membership and a uniform bound on the deleted coordinate's
distance from the graph. -/
theorem mem_projectionFiberTube_iff {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) (radius : ℝ) (x : Fin (n + 1) → ℝ) :
    x ∈ projectionFiberTube base center radius ↔
      forgetLastCoordinate n x ∈ base ∧
        |x (Fin.last n) - center (forgetLastCoordinate n x)| ≤ radius := by
  rw [projectionFiberTube, mem_projectionFiberBand_bounded_iff]
  constructor
  · rintro ⟨hy, hlo, hhi⟩
    refine ⟨hy, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨hy, habs⟩
    rw [abs_le] at habs
    refine ⟨hy, ?_, ?_⟩ <;> linarith

/-- Two graph tubes over one projected patch are disjoint when their vertical gap exceeds the
sum of their radii uniformly over that patch. This is the final separation estimate in the
same-projection case of Craciun v3, §7.3, once the shared lower-face neighborhood has been removed. -/
theorem projectionFiberTube_inter_eq_empty_of_centers_separated
    {n : ℕ} (base : Set (Fin n → ℝ))
    (centerA centerB : (Fin n → ℝ) → ℝ) (radiusA radiusB : ℝ)
    (hgap : ∀ y ∈ base, radiusA + radiusB < |centerA y - centerB y|) :
    projectionFiberTube base centerA radiusA ∩
      projectionFiberTube base centerB radiusB = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [Set.mem_inter_iff, mem_projectionFiberTube_iff,
    mem_projectionFiberTube_iff] at hx
  obtain ⟨⟨hyA, hA⟩, ⟨hyB, hB⟩⟩ := hx
  have hy : forgetLastCoordinate n x ∈ base := hyA
  have hdist : |centerA (forgetLastCoordinate n x) -
      centerB (forgetLastCoordinate n x)| ≤ radiusA + radiusB := by
    calc
      _ ≤ |centerA (forgetLastCoordinate n x) - x (Fin.last n)| +
          |x (Fin.last n) - centerB (forgetLastCoordinate n x)| :=
        abs_sub_le _ _ _
      _ = |x (Fin.last n) - centerA (forgetLastCoordinate n x)| +
          |x (Fin.last n) - centerB (forgetLastCoordinate n x)| := by
        rw [abs_sub_comm]
      _ ≤ radiusA + radiusB := add_le_add hA hB
  exact (not_lt_of_ge hdist) (hgap _ hy)

/-- Compactness gives a positive uniform separation between two graph sections that never agree.
The resulting common tube radius makes their closed tubes disjoint. In the §7.3 face argument,
the compact base is the part left after trimming away the shared lower-dimensional face. -/
theorem exists_disjoint_projectionFiberTube_of_compact_separated_centers
    {n : ℕ} {base : Set (Fin n → ℝ)}
    (centerA centerB : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base)
    (hcenterA : ContinuousOn centerA base) (hcenterB : ContinuousOn centerB base)
    (hneCenter : ∀ y ∈ base, centerA y ≠ centerB y) :
    ∃ radius : ℝ, 0 < radius ∧
      projectionFiberTube base centerA radius ∩
        projectionFiberTube base centerB radius = ∅ := by
  have hgapContinuous : ContinuousOn (fun y => |centerA y - centerB y|) base :=
    (hcenterA.sub hcenterB).abs
  have hgapPositive : ∀ y ∈ base, 0 < |centerA y - centerB y| := by
    intro y hy
    exact abs_pos.mpr (sub_ne_zero.mpr (hneCenter y hy))
  obtain ⟨δ, hδ, hδle⟩ := hbase.exists_forall_le'
    (a := 0) hgapContinuous hgapPositive
  refine ⟨δ / 3, by linarith, ?_⟩
  apply projectionFiberTube_inter_eq_empty_of_centers_separated
  intro y hy
  have hle := hδle y hy
  linarith

/-- If a binary-word fiber has width only in the final coordinate, its zero-bit
pre-blueprint is exactly the tube around the face's graph section. This is the critical
`11…110` face type in Craciun v3, §7.3. -/
theorem zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
    {n : ℕ} (face : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) (epsilon : List Bool → ℝ) (word : List Bool)
    (radius : ℝ)
    (hgraph : ∀ x ∈ face, center (forgetLastCoordinate n x) = x (Fin.last n))
    (hlift : ∀ y ∈ base,
      Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈ face)
    (hwidth : ∀ i : Fin (n + 1),
      epsilon (word.take (i.val + 1)) = if i = Fin.last n then radius else 0) :
    zeroBitPreBlueprintNeighborhood face base epsilon word =
      projectionFiberTube base center radius := by
  ext x
  constructor
  · rintro ⟨hthick, hproj⟩
    rcases Set.mem_add.mp hthick with ⟨a, ha, b, hb, hab⟩
    change forgetLastCoordinate n x ∈ base at hproj
    change b ∈ coordinateFiberBox
      (fun i : Fin (n + 1) => epsilon (word.take (i.val + 1))) at hb
    have hbbox := (mem_coordinateFiberBox_iff _ b).mp hb
    have hprojB : forgetLastCoordinate n b = 0 := by
      ext j
      have hwidthZero : epsilon (word.take ((j.castSucc).val + 1)) = 0 := by
        simpa using hwidth j.castSucc
      have hj := hbbox j.castSucc
      rw [hwidthZero] at hj
      have hzero : b j.castSucc = 0 := abs_eq_zero.mp
        (le_antisymm hj (abs_nonneg _))
      simp [forgetLastCoordinate, hzero]
    have hprojAB : forgetLastCoordinate n (a + b) = forgetLastCoordinate n a := by
      simp [map_add, hprojB]
    have hwidthLast : epsilon (word.take ((Fin.last n).val + 1)) = radius := by
      simpa [Fin.val_last] using hwidth (Fin.last n)
    have hbound : |b (Fin.last n)| ≤ radius := by
      have hbound := hbbox (Fin.last n)
      rw [hwidthLast] at hbound
      exact hbound
    have hlast : (a + b) (Fin.last n) -
        center (forgetLastCoordinate n (a + b)) = b (Fin.last n) := by
      rw [hprojAB, hgraph a ha]
      simp
    rw [mem_projectionFiberTube_iff]
    refine ⟨hproj, ?_⟩
    calc
      |x (Fin.last n) - center (forgetLastCoordinate n x)| =
          |(a + b) (Fin.last n) - center (forgetLastCoordinate n (a + b))| := by rw [hab]
      _ = |b (Fin.last n)| := by rw [hlast]
      _ ≤ radius := hbound
  · intro hx
    rw [mem_projectionFiberTube_iff] at hx
    obtain ⟨hy, hdist⟩ := hx
    let y := forgetLastCoordinate n x
    let a := Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y)
    let b := x - a
    have ha : a ∈ face := by exact hlift y hy
    have hb : b ∈ binaryWordFiberBox epsilon word := by
      change b ∈ coordinateFiberBox
        (fun i : Fin (n + 1) => epsilon (word.take (i.val + 1)))
      rw [mem_coordinateFiberBox_iff]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hwidthLast : epsilon (word.take ((Fin.last n).val + 1)) = radius := by
          simpa [Fin.val_last] using hwidth (Fin.last n)
        rw [hwidthLast]
        simpa [b, a, y] using hdist
      · have hwidthZero : epsilon (word.take ((j.castSucc).val + 1)) = 0 := by
          simpa using hwidth j.castSucc
        rw [hwidthZero]
        simp [b, a, y, forgetLastCoordinate]
    have hadd : a + b = x := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [a, b]
      · simp [a, b, y, forgetLastCoordinate]
    exact ⟨Set.mem_add.mpr ⟨a, ha, b, hb, hadd⟩, hy⟩

/-- A tube around a selected face lift lies inside the Craciun zero-bit pre-blueprint whenever
its last-coordinate radius is bounded by the final binary-prefix width. The other fiber
coordinates are zero, and nonnegative prefix widths absorb those coordinates. -/
theorem projectionFiberTube_subset_zeroBitPreBlueprintNeighborhood {n : ℕ}
    (face : Set (Fin (n + 1) → ℝ)) (base baseNeighborhood : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) (radius : ℝ)
    (epsilon : List Bool → ℝ) (word : List Bool)
    (hepsilon : ∀ p, 0 ≤ epsilon p)
    (hwidth : radius ≤ epsilon (word.take (n + 1)))
    (hbase : base ⊆ baseNeighborhood)
    (hlift : ∀ y ∈ base, Fin.snoc y (center y) ∈ face) :
    projectionFiberTube base center radius ⊆
      zeroBitPreBlueprintNeighborhood face baseNeighborhood epsilon word := by
  intro x hx
  rcases (mem_projectionFiberTube_iff base center radius x).mp hx with ⟨hy, hdist⟩
  let y := forgetLastCoordinate n x
  let p : Fin (n + 1) → ℝ := Fin.snoc y (center y)
  have hbox : x - p ∈ binaryWordFiberBox (n := n + 1) epsilon word := by
    change x - p ∈ coordinateFiberBox
      (fun i => epsilon (word.take (i.val + 1)))
    rw [mem_coordinateFiberBox_iff]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : (x - p) (Fin.last n) =
          x (Fin.last n) - center (forgetLastCoordinate n x) := by
        simp [p, y]
      rw [hlast, Fin.val_last]
      exact hdist.trans hwidth
    · have hzero : (x - p) j.castSucc = 0 := by
        simp [p, y, forgetLastCoordinate]
      rw [hzero]
      simpa using hepsilon (word.take (j.val + 1))
  refine ⟨Set.mem_add.mpr ⟨p, hlift y hy, x - p, hbox, ?_⟩, hbase hy⟩
  dsimp [p]
  abel

/-- A nonnegative-radius graph tube projects onto exactly its base. -/
theorem projectionFiberTube_projects_onto_base {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) {radius : ℝ} (hradius : 0 ≤ radius) :
    forgetLastCoordinate n '' projectionFiberTube base center radius = base := by
  apply projectionFiberBand_projects_onto_base
  intro y hy
  refine ⟨center y, ?_⟩
  change center y ∈ Set.Icc (center y - radius) (center y + radius)
  simp only [Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- An ambient interior point of a graph tube projects to the interior of its base. -/
theorem projectionFiberTube_interior_projects_into_interior_base {n : ℕ}
    (base : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ) (radius : ℝ)
    (hradius : 0 ≤ radius) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ interior (projectionFiberTube base center radius)) :
    forgetLastCoordinate n x ∈ interior base := by
  have himage := image_interior_subset_interior_image_of_isOpenMap
    (forgetLastCoordinate n) (forgetLastCoordinate_isOpenMap n)
    (projectionFiberTube base center radius)
  have hximage : forgetLastCoordinate n x ∈
      interior (forgetLastCoordinate n '' projectionFiberTube base center radius) :=
    himage ⟨x, hx, rfl⟩
  rwa [projectionFiberTube_projects_onto_base base center hradius] at hximage

/-- Graph tubes over projected bases with disjoint interiors have disjoint ambient interiors. -/
theorem disjoint_projectionFiberTube_ambientInteriors_of_disjoint_baseInteriors
    {n : ℕ} (base₁ base₂ : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (hbase : interior base₁ ∩ interior base₂ = ∅) :
    interior (projectionFiberTube base₁ center radius) ∩
      interior (projectionFiberTube base₂ center radius) = ∅ := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hy₁ := projectionFiberTube_interior_projects_into_interior_base
      base₁ center radius hradius hx₁
    have hy₂ := projectionFiberTube_interior_projects_into_interior_base
      base₂ center radius hradius hx₂
    have hy : forgetLastCoordinate n x ∈ interior base₁ ∩ interior base₂ := ⟨hy₁, hy₂⟩
    rw [hbase] at hy
    simpa using hy
  · simp

/-- The deleted-coordinate thickness of a graph tube is at most its prescribed radius. -/
theorem projectionFiberTube_thickness_le {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) {radius : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ projectionFiberTube base center radius) :
    |x (Fin.last n) - center (forgetLastCoordinate n x)| ≤ radius :=
  (mem_projectionFiberTube_iff base center radius x).mp hx |>.2

/-- Changing only the final coordinate by `d` moves a tuple by at most `|d|` in the product
sup norm. -/
theorem dist_snoc_same_base_le {n : ℕ} (y : Fin n → ℝ) (a b : ℝ) :
    dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y a)
      (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y b) ≤ |a - b| := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (abs_nonneg (a - b))]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Pi.sub_apply, Fin.snoc_last, Fin.snoc_last]
    exact le_rfl
  · rw [Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp

/-- If every graph point is at least `margin` from the origin, its radius-`radius` tube stays
outside the open ball of radius `margin - radius`. This is the separation transfer for a
zero-bit transverse thickening. -/
theorem projectionFiberTube_subset_compl_ball_of_graph_separated {n : ℕ}
    (base : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ) (radius margin : ℝ)
    (hseparated : ∀ y ∈ base,
      margin ≤ dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y))
        (0 : Fin (n + 1) → ℝ)) :
    projectionFiberTube base center radius ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) (margin - radius))ᶜ := by
  intro x hx
  rw [Set.mem_compl_iff, Metric.mem_ball]
  intro hxball
  obtain ⟨hy, hthick⟩ := (mem_projectionFiberTube_iff base center radius x).mp hx
  let y := forgetLastCoordinate n x
  have hxform : x = Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
      y (x (Fin.last n)) := by
    apply funext
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp [Fin.snoc_last]
    · simp [y, forgetLastCoordinate, Fin.snoc_castSucc]
  have hnear : dist x (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
      y (center y)) ≤ radius := by
    calc
      dist x (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y)) =
          dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (x (Fin.last n)))
            (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y)) := by
              exact congrArg (fun z => dist z
                (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y))) hxform
      _ ≤ |x (Fin.last n) - center y| :=
        dist_snoc_same_base_le y (x (Fin.last n)) (center y)
      _ ≤ radius := by simpa [y] using hthick
  have htriangle :
      dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
          y (center y)) 0 ≤
        radius + dist x 0 := by
    calc
      dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
          y (center y)) 0 ≤
        dist (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
            y (center y)) x + dist x 0 :=
          dist_triangle _ _ _
      _ = dist x (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
            y (center y)) + dist x 0 := by
          rw [dist_comm]
      _ ≤ radius + dist x 0 := by linarith
  have hgraph := hseparated y hy
  linarith

/-- A graph tube over a compact base is compact when its center varies continuously and its radius
is nonnegative. This gives compact patches for the finite local-chart cover in the zero-bit case. -/
theorem isCompact_projectionFiberTube {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) {radius : ℝ} (hbase : IsCompact base)
    (hcenter : Continuous center) (hradius : 0 ≤ radius) :
    IsCompact (projectionFiberTube base center radius) := by
  unfold projectionFiberTube
  apply isCompact_projectionFiberBand_bounded base (fun y => center y - radius)
    (fun y => center y + radius) hbase (hcenter.sub continuous_const)
    (hcenter.add continuous_const)
  intro y hy
  linarith

/-- A graph tube is still compact when its center is only continuous on the compact base. This
form is suited to graph sections obtained by inverting projection on one compact face: the
section is naturally defined on the projected face, with no need to extend it away from that
face. -/
theorem isCompact_projectionFiberTube_of_continuousOn {n : ℕ} (base : Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) {radius : ℝ} (hbase : IsCompact base)
    (hcenter : ContinuousOn center base) (hradius : 0 ≤ radius) :
    IsCompact (projectionFiberTube base center radius) := by
  let B := {y // y ∈ base}
  let I := Set.Icc (-radius) radius
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hbase
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let param : B × I → Fin (n + 1) → ℝ := fun q =>
    Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q.1.1
      (center q.1.1 + q.2.1)
  have hbaseCoord : Continuous fun q : B × I => (q.1.1 : Fin n → ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hcenterBase : Continuous fun y : B => center y.1 :=
    continuousOn_iff_continuous_domRestrict.mp hcenter
  have hcenterParam : Continuous fun q : B × I => center q.1.1 :=
    hcenterBase.comp continuous_fst
  have hfiberParam : Continuous fun q : B × I => (q.2.1 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hlast : Continuous fun q : B × I => center q.1.1 + q.2.1 :=
    hcenterParam.add hfiberParam
  have hparam : Continuous param := by
    change Continuous (fun q : B × I =>
      Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q.1.1
        (center q.1.1 + q.2.1))
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hlast
    · have hcoord : Continuous fun q : B × I => q.1.1 j := by
        exact (continuous_apply j).comp hbaseCoord
      simpa only [Fin.snoc_castSucc] using hcoord
  have hrange : Set.range param = projectionFiberTube base center radius := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      rw [mem_projectionFiberTube_iff]
      have hproj : forgetLastCoordinate n (param q) = q.1.1 := by
        ext i
        simp [param, forgetLastCoordinate]
      have hlast' : param q (Fin.last n) = center q.1.1 + q.2.1 := by
        simp [param]
      refine ⟨?_, ?_⟩
      · rw [hproj]
        exact q.1.2
      · rw [hproj, hlast']
        rw [abs_le]
        rcases q.2.2 with ⟨htlo, hthi⟩
        constructor <;> linarith
    · intro hx
      rcases (mem_projectionFiberTube_iff base center radius x).mp hx with
        ⟨hy, hdist⟩
      rw [abs_le] at hdist
      refine ⟨(⟨forgetLastCoordinate n x, hy⟩,
        ⟨x (Fin.last n) - center (forgetLastCoordinate n x), hdist⟩), ?_⟩
      apply funext
      refine Fin.lastCases ?_ (fun i => ?_)
      · simp [param, Fin.snoc_last]
      · simp [param, forgetLastCoordinate]
  have hcompactRange : IsCompact (Set.range param) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image hparam
  rw [← hrange]
  exact hcompactRange

/-- If the face projects into `base` and lies on the chosen graph, the graph tube contains the
face. A dimension-code zero supplies the uniqueness of this graph lift. -/
theorem subset_projectionFiberTube_of_graph {n : ℕ} (face : Set (Fin (n + 1) → ℝ))
    (base : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ) {radius : ℝ}
    (hradius : 0 ≤ radius)
    (hproject : ∀ x ∈ face, forgetLastCoordinate n x ∈ base)
    (hgraph : ∀ x ∈ face,
      center (forgetLastCoordinate n x) = x (Fin.last n)) :
    face ⊆ projectionFiberTube base center radius := by
  intro x hx
  rw [mem_projectionFiberTube_iff]
  refine ⟨hproject x hx, ?_⟩
  rw [hgraph x hx]
  simpa using hradius

/-- A compact face whose last-coordinate projection preserves its affine dimension is the graph
of a continuous function on its projected face. Its closed transverse tube is compact and contains
the face. This is the zero-bit graph thickening, now connected to the projection equivalence from
`ProjectedFaceDimensionCode`. -/
theorem exists_compact_zeroBitGraphTube {n : ℕ}
    (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    {radius : ℝ} (hradius : 0 ≤ radius) :
    ∃ center : (Fin n → ℝ) → ℝ,
      ContinuousOn center (chain.face (Fin.last n).castSucc) ∧
      IsCompact (projectionFiberTube (chain.face (Fin.last n).castSucc) center radius) ∧
      forgetLastCoordinate n ''
          projectionFiberTube (chain.face (Fin.last n).castSucc) center radius =
        chain.face (Fin.last n).castSucc ∧
      chain.face (Fin.last n).succ ⊆
        projectionFiberTube (chain.face (Fin.last n).castSucc) center radius ∧
      (∀ y ∈ chain.face (Fin.last n).castSucc,
        Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈
          chain.face (Fin.last n).succ) ∧
      (∀ x ∈ chain.face (Fin.last n).succ,
        center (forgetLastCoordinate n x) = x (Fin.last n)) := by
  classical
  let j : Fin (n + 1) := Fin.last n
  let face := chain.face j.succ
  let base := chain.face j.castSucc
  let A := {x // x ∈ face}
  let B := {y // y ∈ base}
  let e := chain.projectionEquiv_of_dimensionLetter_false j hbit
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hface
  have hbaseCompact : IsCompact base := by
    change IsCompact (chain.face j.castSucc)
    rw [← chain.projectedFace j]
    exact hface.image (forgetLastAffine j.val).continuous_of_finiteDimensional
  letI : T2Space B := inferInstance
  have hprojectMem : ∀ x : A, forgetLastCoordinate n x.1 ∈ base := by
    intro x
    have hx : forgetLastAffine j.val x.1 ∈ forgetLastAffine j.val '' face :=
      Set.mem_image_of_mem _ x.2
    rw [chain.projectedFace j] at hx
    simpa [j, face, base, forgetLastAffine] using hx
  have heq : (fun x : A => e x) =
      (fun x => (⟨forgetLastCoordinate n x.1, hprojectMem x⟩ : B)) := by
    funext x
    apply Subtype.ext
    simpa [e, j, forgetLastAffine] using
      (chain.projectionEquiv_of_dimensionLetter_false_apply j hbit x)
  have hmap : Continuous (fun x : A => forgetLastCoordinate n x.1) := by
    change Continuous (fun x : {x // x ∈ face} => forgetLastCoordinate n x.1)
    exact (forgetLastCoordinate n).continuous_of_finiteDimensional.comp continuous_subtype_val
  have hforward : Continuous (fun x : A => e x) := by
    rw [heq]
    exact Continuous.subtype_mk hmap hprojectMem
  have hsection : Continuous fun y : B => (e.symm y).1 (Fin.last n) := by
    have hinv : Continuous e.symm :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 hforward
    exact (continuous_apply (Fin.last n)).comp
      (continuous_subtype_val.comp hinv)
  let center : (Fin n → ℝ) → ℝ := fun y =>
    if hy : y ∈ base then (e.symm ⟨y, hy⟩).1 (Fin.last n) else 0
  have hcenter : ContinuousOn center base := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun y : B => center y.1)
    have hcenterEq : (fun y : B => center y.1) =
        (fun y => (e.symm y).1 (Fin.last n)) := by
      funext y
      simp [center]
    rw [hcenterEq]
    exact hsection
  have hproject : ∀ x ∈ face, forgetLastCoordinate n x ∈ base := by
    intro x hx
    have hx' : forgetLastAffine j.val x ∈ forgetLastAffine j.val '' face :=
      Set.mem_image_of_mem _ hx
    rw [chain.projectedFace j] at hx'
    simpa [j, face, base, forgetLastAffine] using hx'
  have hgraph : ∀ x ∈ face,
      center (forgetLastCoordinate n x) = x (Fin.last n) := by
    intro x hx
    let xA : A := ⟨x, hx⟩
    have hprojection : (e xA).1 = forgetLastCoordinate n x := by
      simpa [e, j, forgetLastAffine] using
        (chain.projectionEquiv_of_dimensionLetter_false_apply j hbit xA)
    have heqPoint : e xA = ⟨forgetLastCoordinate n x, hproject x hx⟩ :=
      Subtype.ext hprojection
    have hinverse : e.symm ⟨forgetLastCoordinate n x, hproject x hx⟩ = xA := by
      rw [← heqPoint]
      exact e.symm_apply_apply xA
    simp [center, hproject x hx, hinverse, xA]
  have hgraphPoint : ∀ y ∈ base,
      Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈ face := by
    intro y hy
    let yB : B := ⟨y, hy⟩
    let xA : A := e.symm yB
    have hprojection : forgetLastCoordinate n xA.1 = y := by
      have heqVal : (e xA).1 = y := congrArg Subtype.val (e.apply_symm_apply yB)
      have happly :=
        chain.projectionEquiv_of_dimensionLetter_false_apply j hbit xA
      have hproj := happly.symm.trans heqVal
      simpa [e, j, forgetLastAffine] using hproj
    have hlast : xA.1 (Fin.last n) = center y := by
      simp [center, hy, yB, xA]
    have hcoordinates :
        Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) = xA.1 := by
      apply funext
      refine Fin.lastCases ?_ (fun i => ?_)
      · simpa [hlast]
      · have hi := congrFun hprojection i
        simpa [forgetLastCoordinate, Fin.snoc_castSucc] using hi.symm
    rw [hcoordinates]
    exact xA.2
  refine ⟨center, hcenter, ?_, ?_, ?_, hgraphPoint, hgraph⟩
  · exact isCompact_projectionFiberTube_of_continuousOn base center
      hbaseCompact hcenter hradius
  · exact projectionFiberTube_projects_onto_base base center hradius
  · exact subset_projectionFiberTube_of_graph face base center hradius hproject hgraph

/-- A compact zero-bit graph patch inherits an explicit origin-avoidance margin: if every point
of its face lies outside the radius-`margin` ball, a transverse tube of radius less than `margin`
is compact, projects exactly onto the same base, contains the face, and stays outside the
radius-`(margin - radius)` ball. -/
theorem exists_compact_separated_zeroBitGraphTube {n : ℕ}
    (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    (margin radius : ℝ)
    (hfaceSeparated : chain.face (Fin.last n).succ ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) margin)ᶜ)
    (hradius : 0 ≤ radius) (hsmall : radius < margin) :
    ∃ center : (Fin n → ℝ) → ℝ,
      ContinuousOn center (chain.face (Fin.last n).castSucc) ∧
      IsCompact (projectionFiberTube (chain.face (Fin.last n).castSucc) center radius) ∧
      forgetLastCoordinate n ''
          projectionFiberTube (chain.face (Fin.last n).castSucc) center radius =
        chain.face (Fin.last n).castSucc ∧
      chain.face (Fin.last n).succ ⊆
        projectionFiberTube (chain.face (Fin.last n).castSucc) center radius ∧
      0 < margin - radius ∧
      projectionFiberTube (chain.face (Fin.last n).castSucc) center radius ⊆
        (Metric.ball (0 : Fin (n + 1) → ℝ) (margin - radius))ᶜ ∧
      (∀ y ∈ chain.face (Fin.last n).castSucc,
        Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈
          chain.face (Fin.last n).succ) ∧
      (∀ x ∈ chain.face (Fin.last n).succ,
        center (forgetLastCoordinate n x) = x (Fin.last n)) := by
  obtain ⟨center, hcenter, hcompact, hprojects, hfaceTube, hgraphPoint, hgraph⟩ :=
    exists_compact_zeroBitGraphTube chain hbit hface hradius
  refine ⟨center, hcenter, hcompact, hprojects, hfaceTube, sub_pos.mpr hsmall, ?_,
    hgraphPoint, hgraph⟩
  apply projectionFiberTube_subset_compl_ball_of_graph_separated
    (chain.face (Fin.last n).castSucc) center radius margin
  intro y hy
  have hnotball : ¬ dist
      (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y))
      (0 : Fin (n + 1) → ℝ) < margin := by
    simpa only [Set.mem_compl_iff, Metric.mem_ball] using
      hfaceSeparated (hgraphPoint y hy)
  exact le_of_not_gt hnotball

/-- Restricting a graph tube to a projected tile gives precisely the graph tube over that tile.
This is the set-level restriction needed to lift each member of a finite lower-dimensional
blueprint separately. -/
theorem projectionFiberTube_restrict_to_tile {n : ℕ}
    (base tile : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ) (radius : ℝ)
    (htile : tile ⊆ base) :
    projectionFiberTube base center radius ∩
        {x : Fin (n + 1) → ℝ | forgetLastCoordinate n x ∈ tile} =
      projectionFiberTube tile center radius := by
  unfold projectionFiberTube
  exact projectionFiberBand_restrict_to_tile base tile
    (fun y => some (center y - radius))
    (fun y => some (center y + radius)) htile

/-- A finite cover of the projected base induces an exact cover of its graph tube by the
corresponding tile tubes. This records the cover-preserving part of the zero-bit blueprint lift. -/
theorem projectionFiberTube_eq_iUnion_of_base_cover {n : ℕ} {ι : Type*} [Fintype ι]
    (base : Set (Fin n → ℝ)) (tile : ι → Set (Fin n → ℝ))
    (center : (Fin n → ℝ) → ℝ) (radius : ℝ)
    (hcover : base = ⋃ i, tile i) :
    projectionFiberTube base center radius =
      ⋃ i, projectionFiberTube (tile i) center radius := by
  ext x
  simp only [mem_projectionFiberTube_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hbase, hwidth⟩
    rw [hcover] at hbase
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbase
    exact ⟨i, hi, hwidth⟩
  · rintro ⟨i, hi, hwidth⟩
    refine ⟨?_, hwidth⟩
    rw [hcover]
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- A zero-bit graph tube can be restricted to any compact tile in its projected face. The
restricted patch remains compact, projects exactly onto that tile, contains the face points above
it, and inherits the same origin-avoidance margin. This is the local tile constructor for the
dimension-increasing step; the piecewise-smooth surface and seam data are separate obligations. -/
theorem exists_compact_separated_zeroBitGraphTube_over_tile {n : ℕ}
    (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    (tile : Set (Fin n → ℝ))
    (htileCompact : IsCompact tile)
    (htile : tile ⊆ chain.face (Fin.last n).castSucc)
    (margin radius : ℝ)
    (hfaceSeparated : chain.face (Fin.last n).succ ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) margin)ᶜ)
    (hradius : 0 ≤ radius) (hsmall : radius < margin) :
    ∃ center : (Fin n → ℝ) → ℝ,
      ContinuousOn center (chain.face (Fin.last n).castSucc) ∧
      IsCompact (projectionFiberTube tile center radius) ∧
      forgetLastCoordinate n '' projectionFiberTube tile center radius = tile ∧
      (chain.face (Fin.last n).succ ∩
        {x : Fin (n + 1) → ℝ | forgetLastCoordinate n x ∈ tile}) ⊆
        projectionFiberTube tile center radius ∧
      0 < margin - radius ∧
      projectionFiberTube tile center radius ⊆
        (Metric.ball (0 : Fin (n + 1) → ℝ) (margin - radius))ᶜ ∧
      (∀ y ∈ tile,
        Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈
          chain.face (Fin.last n).succ) ∧
      (∀ x ∈ chain.face (Fin.last n).succ,
        center (forgetLastCoordinate n x) = x (Fin.last n)) := by
  obtain ⟨center, hcenter, hcompact, hprojects, hfaceTube, hpositive, hseparated,
      hbasepoint, hcenterGraph⟩ :=
    exists_compact_separated_zeroBitGraphTube chain hbit hface margin radius
      hfaceSeparated hradius hsmall
  have hcenterTile : ContinuousOn center tile := hcenter.mono htile
  have hrestrict := projectionFiberTube_restrict_to_tile
    (chain.face (Fin.last n).castSucc) tile center radius htile
  refine ⟨center, hcenter, ?_, ?_, ?_, hpositive, ?_, ?_, hcenterGraph⟩
  · exact isCompact_projectionFiberTube_of_continuousOn tile center
      htileCompact hcenterTile hradius
  · exact projectionFiberTube_projects_onto_base tile center hradius
  · intro x hx
    rw [← hrestrict]
    exact ⟨hfaceTube hx.1, hx.2⟩
  · intro x hx
    rw [← hrestrict] at hx
    exact hseparated hx.1
  · intro y hy
    exact hbasepoint y (htile hy)

/-- Two graph tubes with the same center and radius intersect exactly over the intersection of
their projected bases. This gives the set-level seam identity for a zero-bit finite cover. -/
theorem projectionFiberTube_inter_of_same_center {n : ℕ}
    (base₁ base₂ : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ) (radius : ℝ) :
    projectionFiberTube base₁ center radius ∩ projectionFiberTube base₂ center radius =
      projectionFiberTube (base₁ ∩ base₂) center radius := by
  ext x
  simp only [Set.mem_inter_iff, mem_projectionFiberTube_iff]
  constructor
  · rintro ⟨⟨h₁, hw₁⟩, h₂, hw₂⟩
    exact ⟨⟨h₁, h₂⟩, hw₁⟩
  · rintro ⟨⟨h₁, h₂⟩, hw⟩
    exact ⟨⟨h₁, hw⟩, h₂, hw⟩

/-- The zero-bit counterpart of a finite fiber-patch cover: one continuous graph section is shared
across all lower tiles, while each tile receives its own compact separated tube. -/
structure CompactZeroBitFiberPatchCover {n : ℕ} {ι : Type*} [Fintype ι]
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (baseTile : ι → Set (Fin n → ℝ)) (margin radius : ℝ) where
  /-- The graph section selected by the dimension-preserving face projection. -/
  center : (Fin n → ℝ) → ℝ
  center_continuous : ContinuousOn center base
  facePatch_compact : IsCompact facePatch
  /-- The lower-dimensional tiles cover the projected face, as in the inductive blueprint. -/
  baseTile_cover : base = ⋃ i, baseTile i
  /-- The whole face patch lies in the separated tube over its projected face. -/
  facePatch_subset_tube : facePatch ⊆ projectionFiberTube base center radius
  /-- The parent tube is exactly covered by tubes over the lower-dimensional tiles. -/
  facePatch_subset_iUnion_tileTubes :
    facePatch ⊆ ⋃ i, projectionFiberTube (baseTile i) center radius
  /-- Each tile tube is compact and projects exactly onto its base tile. -/
  tile_tube_compact : ∀ i, IsCompact (projectionFiberTube (baseTile i) center radius)
  tile_tube_projects : ∀ i,
    forgetLastCoordinate n '' projectionFiberTube (baseTile i) center radius = baseTile i
  /-- The projected lower-dimensional tiles have pairwise disjoint interiors. This is retained
  explicitly so two such covers can be crossed to form a common refinement for a one-bit fill. -/
  baseTile_interiors_disjoint : ∀ i j, i ≠ j →
    interior (baseTile i) ∩ interior (baseTile j) = ∅
  /-- Distinct projected tiles with disjoint interiors lift to tube patches with disjoint ambient
  interiors. -/
  tile_tube_interiors_disjoint : ∀ i j, i ≠ j →
    interior (projectionFiberTube (baseTile i) center radius) ∩
      interior (projectionFiberTube (baseTile j) center radius) = ∅
  /-- Patches meet exactly in the tube over the common part of their projected bases. -/
  tile_tube_intersection : ∀ i j,
    projectionFiberTube (baseTile i) center radius ∩
      projectionFiberTube (baseTile j) center radius =
        projectionFiberTube (baseTile i ∩ baseTile j) center radius
  /-- The part of the face patch above each lower tile lies in that tile's tube. -/
  tile_facePatch_subset : ∀ i,
    (facePatch ∩ {x | forgetLastCoordinate n x ∈ baseTile i}) ⊆
      projectionFiberTube (baseTile i) center radius
  /-- Every lower-dimensional basepoint has its chosen center lift on the higher-dimensional
  face. Projection of this `Fin.snoc` lift recovers the original basepoint exactly, as required by
  Craciun v3, §7.4.3, Case 1.1. -/
  tile_basepoint_lift : ∀ i y, y ∈ baseTile i →
    Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (center y) ∈ facePatch
  /-- The center section is the graph of the face itself. This Case 1.1 invariant makes
  independently constructed zero-bit face patches agree on a projected common face. -/
  center_graph_on_face : ∀ x, x ∈ facePatch →
    center (forgetLastCoordinate n x) = x (Fin.last n)
  /-- Every tile tube retains the parent origin-avoidance margin. -/
  positive_margin : 0 < margin - radius
  radius_nonneg : 0 ≤ radius
  tile_tube_separated : ∀ i,
    projectionFiberTube (baseTile i) center radius ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) (margin - radius))ᶜ

/-- Craciun v3, §7.4.3, Case 1.1: every lower-dimensional basepoint has a chosen lift on the
higher face, inside the corresponding restricted graph tube, and the coordinate projection of
that lifted point is exactly the original basepoint. -/
theorem CompactZeroBitFiberPatchCover.tile_basepoint_lift_mem_restrictedTube
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover facePatch base baseTile margin radius)
    (i : ι) (y : Fin n → ℝ) (hy : y ∈ baseTile i) :
    Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y) ∈
        facePatch ∩ projectionFiberTube (baseTile i) cover.center radius ∧
      forgetLastCoordinate n
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y)) = y := by
  constructor
  · refine ⟨cover.tile_basepoint_lift i y hy, ?_⟩
    rw [mem_projectionFiberTube_iff]
    constructor
    · simpa [forgetLastCoordinate] using hy
    · simp [forgetLastCoordinate, cover.radius_nonneg]
  · simp [forgetLastCoordinate]

/-- Every tile tube from a zero-bit cover lies inside the corresponding Craciun
pre-blueprint when its base tile is already inside the lower-dimensional neighborhood
and the tube radius fits the final binary-prefix width. This combines the Case 1.1
basepoint lift with the §7.3 Minkowski construction. -/
theorem CompactZeroBitFiberPatchCover.tile_tube_subset_zeroBitPreBlueprintNeighborhood
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover facePatch base baseTile margin radius)
    (baseNeighborhood : Set (Fin n → ℝ)) (epsilon : List Bool → ℝ) (word : List Bool)
    (i : ι) (hepsilon : ∀ p, 0 ≤ epsilon p)
    (hwidth : radius ≤ epsilon (word.take (n + 1)))
    (htile : baseTile i ⊆ baseNeighborhood) :
    projectionFiberTube (baseTile i) cover.center radius ⊆
      zeroBitPreBlueprintNeighborhood facePatch baseNeighborhood epsilon word := by
  exact projectionFiberTube_subset_zeroBitPreBlueprintNeighborhood
    facePatch (baseTile i) baseNeighborhood cover.center radius epsilon word
    hepsilon hwidth htile (fun y hy => cover.tile_basepoint_lift i y hy)

/-- Every point of the projected face belongs to some lower tile and therefore has its selected
center lift on the face patch, inside that tile's restricted graph tube, with projection exactly
equal to the original point. This is the tile-to-face incidence statement used by Case 1.1. -/
theorem CompactZeroBitFiberPatchCover.exists_tile_basepoint_incidence
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover facePatch base baseTile margin radius)
    (y : Fin n → ℝ) (hy : y ∈ base) :
    ∃ i, Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y) ∈
        facePatch ∩ projectionFiberTube (baseTile i) cover.center radius ∧
      forgetLastCoordinate n
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y)) = y := by
  rw [cover.baseTile_cover] at hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  exact ⟨i, cover.tile_basepoint_lift_mem_restrictedTube i y hi⟩

/-- The center lift of a basepoint on a shared lower-dimensional face lies in the common tube
patch, so the tile-to-face incidence agrees on overlaps of neighboring zero-bit patches. -/
theorem CompactZeroBitFiberPatchCover.shared_basepoint_incidence
    {n : ℕ} {ι : Type*} [Fintype ι]
    {facePatch : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover facePatch base baseTile margin radius)
    (i j : ι) (y : Fin n → ℝ)
    (hy : y ∈ baseTile i ∩ baseTile j) :
    Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y) ∈
        facePatch ∩ projectionFiberTube (baseTile i ∩ baseTile j) cover.center radius ∧
      forgetLastCoordinate n
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y)) = y := by
  have hi := cover.tile_basepoint_lift_mem_restrictedTube i y hy.1
  have hj := cover.tile_basepoint_lift_mem_restrictedTube j y hy.2
  have hcommon : Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y) ∈
      projectionFiberTube (baseTile i ∩ baseTile j) cover.center radius := by
    rw [← cover.tile_tube_intersection i j]
    exact ⟨hi.1.2, hj.1.2⟩
  exact ⟨⟨hi.1.1, hcommon⟩, hi.2⟩

/-- Craciun v3, §7.4.3, Case 1.1: independently constructed graph lifts agree over a shared
face. The shared-face incidence supplies one point in both face patches above the projected
basepoint; each graph section must therefore select that point's final coordinate. This is the
basepoint compatibility needed when the face recursion meets along a common zero-bit face. -/
theorem CompactZeroBitFiberPatchCover.centers_agree_on_shared_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tileA : ιA → Set (Fin n → ℝ)} {tileB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tileA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tileB marginB radiusB)
    {y : Fin n → ℝ}
    (hy : y ∈ forgetLastCoordinate n '' (faceA ∩ faceB)) :
    coverA.center y = coverB.center y := by
  rcases hy with ⟨x, hx, hxy⟩
  subst y
  rw [coverA.center_graph_on_face x hx.1, coverB.center_graph_on_face x hx.2]

/-- Increasing a graph tube's transverse radius can only enlarge the tube. -/
theorem projectionFiberTube_subset_of_radius_le
    {n : ℕ} (base : Set (Fin n → ℝ)) (center : (Fin n → ℝ) → ℝ)
    {radius₁ radius₂ : ℝ} (hradius : radius₁ ≤ radius₂) :
    projectionFiberTube base center radius₁ ⊆ projectionFiberTube base center radius₂ := by
  intro x hx
  rw [mem_projectionFiberTube_iff] at hx ⊢
  exact ⟨hx.1, hx.2.trans hradius⟩

/-- Compact graph sections with no intersections have disjoint tubes at a radius that can be
chosen below any prescribed positive scale. This is the scale-order form used by the recursive
face construction. -/
theorem exists_disjoint_projectionFiberTube_of_compact_separated_centers_below
    {n : ℕ} {base : Set (Fin n → ℝ)}
    (centerA centerB : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base)
    (hcenterA : ContinuousOn centerA base) (hcenterB : ContinuousOn centerB base)
    (hneCenter : ∀ y ∈ base, centerA y ≠ centerB y)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      projectionFiberTube base centerA radius ∩
        projectionFiberTube base centerB radius = ∅ := by
  obtain ⟨radius₀, hradius₀, hdisjoint₀⟩ :=
    exists_disjoint_projectionFiberTube_of_compact_separated_centers
      centerA centerB hbase hcenterA hcenterB hneCenter
  let radius := min radius₀ (cap / 2)
  have hradius : 0 < radius := lt_min hradius₀ (by linarith)
  have hradiusCap : radius < cap :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsubA : projectionFiberTube base centerA radius ⊆
      projectionFiberTube base centerA radius₀ :=
    projectionFiberTube_subset_of_radius_le base centerA (min_le_left _ _)
  have hsubB : projectionFiberTube base centerB radius ⊆
      projectionFiberTube base centerB radius₀ :=
    projectionFiberTube_subset_of_radius_le base centerB (min_le_left _ _)
  have hdisjoint : projectionFiberTube base centerA radius ∩
      projectionFiberTube base centerB radius = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx₀ : x ∈ projectionFiberTube base centerA radius₀ ∩
        projectionFiberTube base centerB radius₀ := ⟨hsubA hx.1, hsubB hx.2⟩
    rw [hdisjoint₀] at hx₀
    exact hx₀.elim
  exact ⟨radius, hradius, hradiusCap, hdisjoint⟩

/-- Every projected basepoint has its selected graph lift on the face, independent of which
member of the finite tile cover contains it. -/
theorem CompactZeroBitFiberPatchCover.center_lift_mem_face
    {n : ℕ} {ι : Type*} [Fintype ι]
    {face : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover face base baseTile margin radius)
    {y : Fin n → ℝ} (hy : y ∈ base) :
    Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y) ∈ face := by
  rw [cover.baseTile_cover] at hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  exact cover.tile_basepoint_lift i y hi

/-- A compact zero-bit cover has a compact projected base: the base is exactly the projection of
its compact face patch, since every basepoint has a chosen graph lift on the face. -/
theorem CompactZeroBitFiberPatchCover.base_isCompact
    {n : ℕ} {ι : Type*} [Fintype ι]
    {face : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover face base baseTile margin radius) :
    IsCompact base := by
  have himage : forgetLastCoordinate n '' face = base := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_projectionFiberTube_iff base cover.center radius x).mp
        (cover.facePatch_subset_tube hx) |>.1
    · intro hy
      refine ⟨Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (cover.center y),
        cover.center_lift_mem_face hy, ?_⟩
      simp [forgetLastCoordinate]
  rw [← himage]
  exact cover.facePatch_compact.image (forgetLastCoordinate n).continuous_of_finiteDimensional

/-- A graph section on a compact projected face extends to a continuous function on the full
coordinate space. The extension preserves every selected Case 1.1 basepoint on the projected
face, so independently chosen lower-face sections can serve as the boundary graphs of a Case 1.2
fiber fill. -/
theorem CompactZeroBitFiberPatchCover.exists_continuous_center_extension
    {n : ℕ} {ι : Type*} [Fintype ι]
    {face : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {tiles : ι → Set (Fin n → ℝ)} {margin faceRadius : ℝ}
    (cover : CompactZeroBitFiberPatchCover face base tiles margin faceRadius) :
    ∃ centerExtension : C(Fin n → ℝ, ℝ),
      ∀ y ∈ base, centerExtension y = cover.center y := by
  let centerOnBase : C(base, ℝ) :=
    ⟨base.domRestrict cover.center,
      continuousOn_iff_continuous_domRestrict.mp cover.center_continuous⟩
  obtain ⟨centerExtension, hext⟩ := centerOnBase.exists_extension
    (cover.base_isCompact.isClosed.isClosedEmbedding_subtypeVal)
  refine ⟨centerExtension, ?_⟩
  intro y hy
  have h := congrArg (fun f : C(base, ℝ) => f ⟨y, hy⟩) hext
  simpa [centerOnBase] using h

/-- Equal-projection face tubes separate on any compact part of the shared projected base that
avoids the projection of the common face. The graph lifts force the two center sections to differ
there, and compactness makes the gap uniform. -/
theorem CompactZeroBitFiberPatchCover.exists_disjoint_faceTubes_on_compact_base
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB cap : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (tile : Set (Fin n → ℝ)) (htileCompact : IsCompact tile)
    (htileA : tile ⊆ baseA) (htileB : tile ⊆ baseB)
    (havoid : tile ∩ forgetLastCoordinate n '' (faceA ∩ faceB) = ∅)
    (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      projectionFiberTube tile coverA.center radius ∩
        projectionFiberTube tile coverB.center radius = ∅ := by
  have hcenters : ∀ y ∈ tile, coverA.center y ≠ coverB.center y := by
    intro y hy heq
    have hfaceA := coverA.center_lift_mem_face (htileA hy)
    have hfaceB : Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (coverA.center y) ∈ faceB := by
      rw [heq]
      exact coverB.center_lift_mem_face (htileB hy)
    have himage : y ∈ forgetLastCoordinate n '' (faceA ∩ faceB) := by
      exact ⟨Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) y (coverA.center y),
        ⟨hfaceA, hfaceB⟩, by simp [forgetLastCoordinate]⟩
    have hbad : y ∈ tile ∩ forgetLastCoordinate n '' (faceA ∩ faceB) := ⟨hy, himage⟩
    rw [havoid] at hbad
    exact hbad.elim
  exact exists_disjoint_projectionFiberTube_of_compact_separated_centers_below
    coverA.center coverB.center htileCompact
    (coverA.center_continuous.mono htileA)
    (coverB.center_continuous.mono htileB) hcenters cap hcap

/-- Craciun v3, §7.3, equal-projection face case away from the shared lower face. The compact
common projected base is trimmed by a positive distance from the projected intersection; its two
graph tubes then admit one positive width below any prescribed parent scale, with disjoint closed
sets. -/
theorem CompactZeroBitFiberPatchCover.exists_disjoint_faceTubes_away_from_shared_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB eta cap : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (heta : 0 < eta) (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      projectionFiberTube
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
          (forgetLastCoordinate n '' (faceA ∩ faceB))}) coverA.center radius ∩
      projectionFiberTube
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
          (forgetLastCoordinate n '' (faceA ∩ faceB))}) coverB.center radius = ∅ := by
  let shared := forgetLastCoordinate n '' (faceA ∩ faceB)
  let tile := (baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y shared}
  have hdistContinuous : Continuous fun y : Fin n → ℝ => Metric.infDist y shared :=
    (Metric.lipschitz_infDist_pt shared).continuous
  have hclosed : IsClosed {y | eta ≤ Metric.infDist y shared} :=
    isClosed_Ici.preimage hdistContinuous
  have htileCompact : IsCompact tile := by
    dsimp [tile]
    exact (coverA.base_isCompact.inter coverB.base_isCompact).inter_right hclosed
  have havoid : tile ∩ shared = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨⟨⟨_, _⟩, hdist⟩, hyShared⟩ := hy
    change eta ≤ Metric.infDist y shared at hdist
    have hzero : Metric.infDist y shared = 0 := Metric.infDist_zero_of_mem hyShared
    rw [hzero] at hdist
    exact (not_le_of_gt heta) hdist
  have htileA : tile ⊆ baseA := by
    intro y hy
    exact hy.1.1
  have htileB : tile ⊆ baseB := by
    intro y hy
    exact hy.1.2
  simpa [tile, shared] using coverA.exists_disjoint_faceTubes_on_compact_base
    coverB tile htileCompact htileA htileB (by simpa [shared] using havoid) hcap

/-- The critical facet type `11…110` has zero width in every earlier coordinate and positive
width only in the final coordinate. This is the binary scale case in Theorem 7.1 whose two
projected graph tubes are separated away from their shared ridge. -/
def criticalFacetBinaryWord (n : ℕ) : List Bool := List.replicate n true ++ [false]

theorem craciunCriticalFacetWord_prefix_width (n : ℕ) (radius : ℝ) :
    ∀ i : Fin (n + 1),
      (fun p => if p = criticalFacetBinaryWord n then radius else 0)
          ((criticalFacetBinaryWord n).take (i.val + 1)) =
        if i = Fin.last n then radius else 0 := by
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    simp [criticalFacetBinaryWord]
  · have hval : i.val < n := by
      have hne : i.val ≠ n := by
        intro h
        apply hi
        apply Fin.ext
        simpa using h
      omega
    have hlenTake :
        ((criticalFacetBinaryWord n).take (i.val + 1)).length = i.val + 1 := by
      simp only [criticalFacetBinaryWord, List.length_take, List.length_append,
        List.length_replicate, List.length_cons, List.length_nil]
      omega
    have hlenWord : (criticalFacetBinaryWord n).length = n + 1 := by
      simp [criticalFacetBinaryWord]
    have hnotEq : (criticalFacetBinaryWord n).take (i.val + 1) ≠
        criticalFacetBinaryWord n := by
      intro heq
      have hlen := congrArg List.length heq
      omega
    simp [hnotEq, hi]

/-- Restricting two zero-bit pre-blueprints to their common projected base does not change their
intersection. This is the set-level identity used to make pairwise face collars compatible with a
single family of projected bases. -/
theorem zeroBitPreBlueprintNeighborhood_inter_eq_commonBase {n : ℕ}
    (faceA faceB : Set (Fin (n + 1) → ℝ))
    (baseA baseB : Set (Fin n → ℝ)) (epsilon : List Bool → ℝ) (word : List Bool) :
    zeroBitPreBlueprintNeighborhood faceA baseA epsilon word ∩
        zeroBitPreBlueprintNeighborhood faceB baseB epsilon word =
      zeroBitPreBlueprintNeighborhood faceA (baseA ∩ baseB) epsilon word ∩
        zeroBitPreBlueprintNeighborhood faceB (baseA ∩ baseB) epsilon word := by
  ext x
  simp [zeroBitPreBlueprintNeighborhood, and_assoc, and_left_comm, and_comm]

/-- The critical-facet pre-blueprint grows monotonically with its final width. This lets a single
finite-family scale inherit every pairwise lower-face collar. -/
theorem CompactZeroBitFiberPatchCover.criticalFacetPreBlueprint_subset_of_radius_le
    {n : ℕ} {ι : Type*} [Fintype ι]
    {face : Set (Fin (n + 1) → ℝ)} {base : Set (Fin n → ℝ)}
    {tiles : ι → Set (Fin n → ℝ)} {margin faceRadius : ℝ}
    (cover : CompactZeroBitFiberPatchCover face base tiles margin faceRadius)
    (baseNeighborhood : Set (Fin n → ℝ))
    (hbaseNeighborhood : baseNeighborhood ⊆ base) {radius₁ radius₂ : ℝ}
    (hradius : radius₁ ≤ radius₂) :
    zeroBitPreBlueprintNeighborhood face baseNeighborhood
        (fun p => if p = criticalFacetBinaryWord n then radius₁ else 0)
        (criticalFacetBinaryWord n) ⊆
      zeroBitPreBlueprintNeighborhood face baseNeighborhood
        (fun p => if p = criticalFacetBinaryWord n then radius₂ else 0)
        (criticalFacetBinaryWord n) := by
  rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      face baseNeighborhood cover.center
      (fun p => if p = criticalFacetBinaryWord n then radius₁ else 0)
      (criticalFacetBinaryWord n) radius₁ cover.center_graph_on_face
      (fun y hy => cover.center_lift_mem_face (hbaseNeighborhood hy))
      (craciunCriticalFacetWord_prefix_width n radius₁),
    zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      face baseNeighborhood cover.center
      (fun p => if p = criticalFacetBinaryWord n then radius₂ else 0)
      (criticalFacetBinaryWord n) radius₂ cover.center_graph_on_face
      (fun y hy => cover.center_lift_mem_face (hbaseNeighborhood hy))
      (craciunCriticalFacetWord_prefix_width n radius₂)]
  exact projectionFiberTube_subset_of_radius_le baseNeighborhood cover.center hradius

/-- Applying the critical `11…110` word to the graph-tube equality turns the compact gap into
actual disjoint §7.3 pre-blueprint neighborhoods. The selected final width remains below the
supplied parent-face scale, as required by the binary hierarchy. -/
theorem CompactZeroBitFiberPatchCover.exists_disjoint_preBlueprints_away_from_shared_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB eta cap : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (heta : 0 < eta) (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      zeroBitPreBlueprintNeighborhood faceA
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
          (forgetLastCoordinate n '' (faceA ∩ faceB))})
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) ∩
      zeroBitPreBlueprintNeighborhood faceB
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
          (forgetLastCoordinate n '' (faceA ∩ faceB))})
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) = ∅ := by
  obtain ⟨radius, hradius, hradiusCap, htubes⟩ :=
    coverA.exists_disjoint_faceTubes_away_from_shared_face coverB heta hcap
  have hwidth := craciunCriticalFacetWord_prefix_width n radius
  refine ⟨radius, hradius, hradiusCap, ?_⟩
  rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      faceA ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
        (forgetLastCoordinate n '' (faceA ∩ faceB))}) coverA.center
      (fun p => if p = criticalFacetBinaryWord n then radius else 0)
      (criticalFacetBinaryWord n) radius coverA.center_graph_on_face
      (fun y hy => coverA.center_lift_mem_face hy.1.1) hwidth,
    zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      faceB ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y
        (forgetLastCoordinate n '' (faceA ∩ faceB))}) coverB.center
      (fun p => if p = criticalFacetBinaryWord n then radius else 0)
      (criticalFacetBinaryWord n) radius coverB.center_graph_on_face
      (fun y hy => coverB.center_lift_mem_face hy.1.2) hwidth]
  exact htubes

/-- The pairwise §7.3 separation statement in collar form: after choosing the final width below
the parent scale, any overlap of the two critical-facet pre-blueprints projects within `eta` of
their shared lower-dimensional face. This is the interface needed for the recursive filler to
hand the remaining overlap to the already-constructed common-face neighborhood. -/
theorem CompactZeroBitFiberPatchCover.exists_preBlueprint_overlap_within_shared_face_collar
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB eta cap : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (hshared : (forgetLastCoordinate n '' (faceA ∩ faceB)).Nonempty)
    (heta : 0 < eta) (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      ∀ x,
        x ∈ zeroBitPreBlueprintNeighborhood faceA (baseA ∩ baseB)
          (fun p => if p = criticalFacetBinaryWord n then radius else 0)
          (criticalFacetBinaryWord n) →
        x ∈ zeroBitPreBlueprintNeighborhood faceB (baseA ∩ baseB)
          (fun p => if p = criticalFacetBinaryWord n then radius else 0)
          (criticalFacetBinaryWord n) →
        ∃ y ∈ forgetLastCoordinate n '' (faceA ∩ faceB),
          dist (forgetLastCoordinate n x) y < eta := by
  obtain ⟨radius, hradius, hradiusCap, hdisjoint⟩ :=
    coverA.exists_disjoint_faceTubes_away_from_shared_face coverB heta hcap
  refine ⟨radius, hradius, hradiusCap, ?_⟩
  intro x hxA hxB
  let shared := forgetLastCoordinate n '' (faceA ∩ faceB)
  have hcollar : Metric.infDist (forgetLastCoordinate n x) shared < eta := by
    by_contra hnot
    have hfar : eta ≤ Metric.infDist (forgetLastCoordinate n x) shared := le_of_not_gt hnot
    have hwidth := craciunCriticalFacetWord_prefix_width n radius
    rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
        faceA (baseA ∩ baseB) coverA.center
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) radius coverA.center_graph_on_face
        (fun y hy => coverA.center_lift_mem_face hy.1) hwidth] at hxA
    rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
        faceB (baseA ∩ baseB) coverB.center
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) radius coverB.center_graph_on_face
        (fun y hy => coverB.center_lift_mem_face hy.2) hwidth] at hxB
    rw [mem_projectionFiberTube_iff] at hxA hxB
    have hxTileA : x ∈ projectionFiberTube
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y shared}) coverA.center radius := by
      rw [mem_projectionFiberTube_iff]
      exact ⟨⟨hxA.1, hfar⟩, hxA.2⟩
    have hxTileB : x ∈ projectionFiberTube
        ((baseA ∩ baseB) ∩ {y | eta ≤ Metric.infDist y shared}) coverB.center radius := by
      rw [mem_projectionFiberTube_iff]
      exact ⟨⟨hxB.1, hfar⟩, hxB.2⟩
    have hxInter := Set.mem_inter hxTileA hxTileB
    rw [hdisjoint] at hxInter
    exact hxInter.elim
  exact (Metric.infDist_lt_iff hshared).mp hcollar

/-- A scale-compatible metric form of the same-projection face step: by making the critical
`11…110` width small enough, every overlap point of two pre-blueprints lies in any prescribed
ambient neighborhood of an actual point on their common lower face. The selected lifts agree on
that face, and compact uniform continuity controls their variation across the collar. -/
theorem CompactZeroBitFiberPatchCover.exists_preBlueprint_overlap_near_shared_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (hshared : (forgetLastCoordinate n '' (faceA ∩ faceB)).Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ radius : ℝ, 0 < radius ∧ radius < epsilon / 3 ∧
      ∀ x,
        x ∈ zeroBitPreBlueprintNeighborhood faceA (baseA ∩ baseB)
          (fun p => if p = criticalFacetBinaryWord n then radius else 0)
          (criticalFacetBinaryWord n) →
        x ∈ zeroBitPreBlueprintNeighborhood faceB (baseA ∩ baseB)
          (fun p => if p = criticalFacetBinaryWord n then radius else 0)
          (criticalFacetBinaryWord n) →
        ∃ q ∈ faceA ∩ faceB, dist x q < epsilon := by
  obtain ⟨eta₀, heta₀, hvariation⟩ := Metric.uniformContinuousOn_iff.mp
    (coverA.base_isCompact.uniformContinuousOn_of_continuous coverA.center_continuous)
    (epsilon / 3) (by linarith)
  let eta := min eta₀ (epsilon / 3)
  have heta : 0 < eta := lt_min heta₀ (by linarith)
  have heta₀bound : eta ≤ eta₀ := min_le_left _ _
  have hetaBound : eta ≤ epsilon / 3 := min_le_right _ _
  obtain ⟨radius, hradius, hradiusCap, hoverlap⟩ :=
    coverA.exists_preBlueprint_overlap_within_shared_face_collar coverB hshared heta
      (by linarith : 0 < epsilon / 3)
  refine ⟨radius, hradius, hradiusCap, ?_⟩
  intro x hxA hxB
  obtain ⟨z, hz, hdistBase⟩ := hoverlap x hxA hxB
  have hwidth := craciunCriticalFacetWord_prefix_width n radius
  rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      faceA (baseA ∩ baseB) coverA.center
      (fun p => if p = criticalFacetBinaryWord n then radius else 0)
      (criticalFacetBinaryWord n) radius coverA.center_graph_on_face
      (fun y hy => coverA.center_lift_mem_face hy.1) hwidth] at hxA
  rw [zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
      faceB (baseA ∩ baseB) coverB.center
      (fun p => if p = criticalFacetBinaryWord n then radius else 0)
      (criticalFacetBinaryWord n) radius coverB.center_graph_on_face
      (fun y hy => coverB.center_lift_mem_face hy.2) hwidth] at hxB
  rw [mem_projectionFiberTube_iff] at hxA hxB
  let y := forgetLastCoordinate n x
  obtain ⟨w, hw, hwproj⟩ := hz
  have hzShared : z ∈ forgetLastCoordinate n '' (faceA ∩ faceB) :=
    ⟨w, hw, hwproj⟩
  have hwTubeA := coverA.facePatch_subset_tube hw.1
  have hwTubeB := coverB.facePatch_subset_tube hw.2
  have hzA : z ∈ baseA := by
    have hwbase := (mem_projectionFiberTube_iff baseA coverA.center radiusA w).mp hwTubeA |>.1
    rw [hwproj] at hwbase
    exact hwbase
  have hzB : z ∈ baseB := by
    have hwbase := (mem_projectionFiberTube_iff baseB coverB.center radiusB w).mp hwTubeB |>.1
    rw [hwproj] at hwbase
    exact hwbase
  have hcenterEq := coverA.centers_agree_on_shared_face coverB hzShared
  let q := Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) z (coverA.center z)
  have hqA : q ∈ faceA := by
    exact coverA.center_lift_mem_face hzA
  have hqB : q ∈ faceB := by
    change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) z (coverA.center z) ∈ faceB
    rw [hcenterEq]
    exact coverB.center_lift_mem_face hzB
  have hvariation' : |coverA.center y - coverA.center z| < epsilon / 3 := by
    have hvar := hvariation y hxA.1.1 z hzA
      (lt_of_lt_of_le hdistBase heta₀bound)
    simpa [Real.dist_eq] using hvar
  have hbaseCoordinates : ∀ j : Fin n,
      dist (x j.castSucc) (q j.castSucc) < epsilon := by
    intro j
    have hcoord := dist_le_pi_dist y z j
    have hcoord' : dist (y j) (z j) < eta := lt_of_le_of_lt hcoord hdistBase
    calc
      dist (x j.castSucc) (q j.castSucc) = dist (y j) (z j) := by
        simp [y, q, forgetLastCoordinate]
      _ < eta := hcoord'
      _ ≤ epsilon / 3 := hetaBound
      _ < epsilon := by linarith
  have hlastAbs : |x (Fin.last n) - coverA.center z| < epsilon := by
    calc
      |x (Fin.last n) - coverA.center z| ≤
          |x (Fin.last n) - coverA.center y| +
            |coverA.center y - coverA.center z| := abs_sub_le _ _ _
      _ ≤ radius + |coverA.center y - coverA.center z| :=
        add_le_add hxA.2 le_rfl
      _ < radius + epsilon / 3 := by linarith
      _ < epsilon := by linarith
  have hlastDistance : dist (x (Fin.last n)) (q (Fin.last n)) < epsilon := by
    simpa [Real.dist_eq, q] using hlastAbs
  have hdist : dist x q < epsilon := by
    rw [dist_pi_lt_iff hepsilon]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [q, Fin.snoc_last] using hlastDistance
    · simpa [q, Fin.snoc_castSucc] using hbaseCoordinates j
  exact ⟨q, ⟨hqA, hqB⟩, hdist⟩

/-- If an inherited lower-face neighborhood is open, then the two critical-facet pre-blueprints
can be chosen so that their entire intersection is already inside that neighborhood. Thus the
equal-projection face step reduces precisely to the recursive construction on the common face. -/
theorem CompactZeroBitFiberPatchCover.exists_preBlueprint_intersection_subset_of_open_shared_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (hshared : (forgetLastCoordinate n '' (faceA ∩ faceB)).Nonempty)
    {neighborhood : Set (Fin (n + 1) → ℝ)} (hneighborhood : IsOpen neighborhood)
    (hface : faceA ∩ faceB ⊆ neighborhood) :
    ∃ radius : ℝ, 0 < radius ∧
      zeroBitPreBlueprintNeighborhood faceA (baseA ∩ baseB)
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) ∩
      zeroBitPreBlueprintNeighborhood faceB (baseA ∩ baseB)
        (fun p => if p = criticalFacetBinaryWord n then radius else 0)
        (criticalFacetBinaryWord n) ⊆ neighborhood := by
  have hfaceCompact : IsCompact (faceA ∩ faceB) :=
    coverA.facePatch_compact.inter coverB.facePatch_compact
  obtain ⟨epsilon, hepsilon, hthick⟩ :=
    hfaceCompact.exists_thickening_subset_open hneighborhood hface
  obtain ⟨radius, hradius, _hradiusEpsilon, hoverlap⟩ :=
    coverA.exists_preBlueprint_overlap_near_shared_face coverB hshared hepsilon
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  rcases hx with ⟨hxA, hxB⟩
  obtain ⟨q, hq, hdist⟩ := hoverlap x hxA hxB
  have hxThick : x ∈ Metric.thickening epsilon (faceA ∩ faceB) :=
    Metric.mem_thickening_iff.mpr ⟨q, hq, hdist⟩
  exact hthick hxThick

/-- For arbitrary binary words, the full Craciun prefix profile admits a ratio making two compact
pre-blueprints intersect only in any prescribed open neighborhood of their actual common face.
Every prefix box is contained in an ambient `2q`-thickening because all Craciun widths are at most
`q`; compactness then transfers overlap to the common face. -/
theorem CompactZeroBitFiberPatchCover.exists_craciunPreBlueprint_intersection_subset_of_open_face
    {n : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {faceA faceB : Set (Fin (n + 1) → ℝ)}
    {baseA baseB : Set (Fin n → ℝ)}
    {tilesA : ιA → Set (Fin n → ℝ)} {tilesB : ιB → Set (Fin n → ℝ)}
    {marginA radiusA marginB radiusB : ℝ}
    (coverA : CompactZeroBitFiberPatchCover faceA baseA tilesA marginA radiusA)
    (coverB : CompactZeroBitFiberPatchCover faceB baseB tilesB marginB radiusB)
    (wordA wordB : List Bool)
    {neighborhood : Set (Fin (n + 1) → ℝ)} (hneighborhood : IsOpen neighborhood)
    (hface : faceA ∩ faceB ⊆ neighborhood) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      zeroBitPreBlueprintNeighborhood faceA baseA
          (craciunBinaryWordEpsilon (n + 1) q) wordA ∩
        zeroBitPreBlueprintNeighborhood faceB baseB
          (craciunBinaryWordEpsilon (n + 1) q) wordB ⊆ neighborhood := by
  obtain ⟨delta, hdelta, hcompact⟩ := isCompact_inter_thickenings_subset_open
    coverA.facePatch_compact coverB.facePatch_compact hneighborhood hface
  let q := min (delta / 4) (1 / 2)
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  have hq1 : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2q : 2 * q ≤ delta := by
    dsimp [q]
    calc
      2 * min (delta / 4) (1 / 2) ≤ 2 * (delta / 4) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = delta / 2 := by ring
      _ ≤ delta := by linarith
  have hpreA : zeroBitPreBlueprintNeighborhood faceA baseA
      (craciunBinaryWordEpsilon (n + 1) q) wordA ⊆
        Metric.thickening (2 * q) faceA := by
    intro x hx
    exact face_add_binaryWordFiberBox_subset_thickening_of_width_le
      faceA (craciunBinaryWordEpsilon (n + 1) q) wordA hq
      (by intro i; exact craciunBinaryWordEpsilon_le_q hq hq1 _) hx.1
  have hpreB : zeroBitPreBlueprintNeighborhood faceB baseB
      (craciunBinaryWordEpsilon (n + 1) q) wordB ⊆
        Metric.thickening (2 * q) faceB := by
    intro x hx
    exact face_add_binaryWordFiberBox_subset_thickening_of_width_le
      faceB (craciunBinaryWordEpsilon (n + 1) q) wordB hq
      (by intro i; exact craciunBinaryWordEpsilon_le_q hq hq1 _) hx.1
  refine ⟨q, hq, hq1, ?_⟩
  intro x hx
  apply hcompact
  exact ⟨Metric.thickening_mono h2q faceA (hpreA hx.1),
    Metric.thickening_mono h2q faceB (hpreB hx.2)⟩

/-- A finite family of compact zero-bit faces admits one Craciun ratio for arbitrary binary-word
pre-blueprints, with every pairwise overlap confined to its inherited open face neighborhood.
Each ordered face pair first receives a compactness scale; a finite minimum then works for the
whole family because lowering the ratio only shrinks every prefix box. -/
theorem CompactZeroBitFiberPatchCover.exists_common_craciunRatio_scale
    {n : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]
    (face : ι → Set (Fin (n + 1) → ℝ))
    (base : ι → Set (Fin n → ℝ))
    (tiles : ι → τ → Set (Fin n → ℝ))
    (margin faceRadius : ι → ℝ)
    (cover : ∀ i, CompactZeroBitFiberPatchCover (face i) (base i) (tiles i)
      (margin i) (faceRadius i))
    (word : ι → List Bool)
    (neighborhood : ι → ι → Set (Fin (n + 1) → ℝ))
    (hOpen : ∀ i j, i ≠ j → IsOpen (neighborhood i j))
    (hFace : ∀ i j, i ≠ j → face i ∩ face j ⊆ neighborhood i j)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q < cap ∧
      ∀ i j, i ≠ j →
        zeroBitPreBlueprintNeighborhood (face i) (base i)
            (craciunBinaryWordEpsilon (n + 1) q) (word i) ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j)
            (craciunBinaryWordEpsilon (n + 1) q) (word j) ⊆ neighborhood i j := by
  classical
  have pairScale : ∀ i j, i ≠ j →
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q < cap ∧
        zeroBitPreBlueprintNeighborhood (face i) (base i)
            (craciunBinaryWordEpsilon (n + 1) q) (word i) ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j)
            (craciunBinaryWordEpsilon (n + 1) q) (word j) ⊆ neighborhood i j := by
    intro i j hij
    obtain ⟨q₀, hq₀, hq₀one, hoverlap⟩ :=
      (cover i).exists_craciunPreBlueprint_intersection_subset_of_open_face
        (cover j) (word i) (word j) (hOpen i j hij) (hFace i j hij)
    let q := min q₀ (cap / 2)
    have hq : 0 < q := lt_min hq₀ (by linarith)
    have hqone : q < 1 := (min_le_left _ _).trans_lt hq₀one
    have hqcap : q < cap := (min_le_right _ _).trans_lt (by linarith)
    have hqle : q ≤ q₀ := min_le_left _ _
    have hmonoA := zeroBitPreBlueprintNeighborhood_mono_of_craciunRatio_le_at_depth
      (ambient := n) (depth := n + 1) (face i) (base₁ := base i) (base₂ := base i)
      Set.Subset.rfl hq.le hqle (word i)
    have hmonoB := zeroBitPreBlueprintNeighborhood_mono_of_craciunRatio_le_at_depth
      (ambient := n) (depth := n + 1) (face j) (base₁ := base j) (base₂ := base j)
      Set.Subset.rfl hq.le hqle (word j)
    refine ⟨q, hq, hqone, hqcap, ?_⟩
    exact (Set.inter_subset_inter hmonoA hmonoB).trans hoverlap
  let diagonal : ℝ := min (1 / 2) (cap / 2)
  have hdiagonal : 0 < diagonal ∧ diagonal < 1 ∧ diagonal < cap := by
    dsimp [diagonal]
    exact ⟨lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num),
      (min_le_right _ _).trans_lt (by linarith)⟩
  by_cases hι : Nonempty ι
  · let pairScaleValue : ι × ι → ℝ := fun ij =>
      if h : ij.1 ≠ ij.2 then Classical.choose (pairScale ij.1 ij.2 h) else diagonal
    have pairScaleValue_spec (ij : ι × ι) :
        0 < pairScaleValue ij ∧ pairScaleValue ij < 1 ∧ pairScaleValue ij < cap ∧
          (ij.1 ≠ ij.2 →
            zeroBitPreBlueprintNeighborhood (face ij.1) (base ij.1)
                (craciunBinaryWordEpsilon (n + 1) (pairScaleValue ij)) (word ij.1) ∩
              zeroBitPreBlueprintNeighborhood (face ij.2) (base ij.2)
                (craciunBinaryWordEpsilon (n + 1) (pairScaleValue ij)) (word ij.2) ⊆
                  neighborhood ij.1 ij.2) := by
      by_cases h : ij.1 ≠ ij.2
      · simpa [pairScaleValue, h] using Classical.choose_spec (pairScale ij.1 ij.2 h)
      · have hvalue : pairScaleValue ij = diagonal := by simp [pairScaleValue, h]
        rw [hvalue]
        refine ⟨hdiagonal.1, hdiagonal.2.1, hdiagonal.2.2, ?_⟩
        intro hneq
        exact (h hneq).elim
    obtain ⟨i₀⟩ := hι
    let scales : Finset ℝ := Finset.univ.image pairScaleValue
    have hscales : scales.Nonempty :=
      Finset.image_nonempty.mpr ⟨(i₀, i₀), Finset.mem_univ _⟩
    let q := scales.min' hscales
    have hqmem : q ∈ scales := Finset.min'_mem scales hscales
    obtain ⟨ij₀, _, hqeq⟩ := Finset.mem_image.mp hqmem
    have hq : 0 < q := by rw [← hqeq]; exact (pairScaleValue_spec ij₀).1
    have hqone : q < 1 := by rw [← hqeq]; exact (pairScaleValue_spec ij₀).2.1
    have hqcap : q < cap := by rw [← hqeq]; exact (pairScaleValue_spec ij₀).2.2.1
    refine ⟨q, hq, hqone, hqcap, ?_⟩
    intro i j hij
    have hqle : q ≤ pairScaleValue (i, j) :=
      Finset.min'_le scales (pairScaleValue (i, j))
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have hmonoA := zeroBitPreBlueprintNeighborhood_mono_of_craciunRatio_le_at_depth
      (ambient := n) (depth := n + 1) (face i) (base₁ := base i) (base₂ := base i)
      Set.Subset.rfl hq.le hqle (word i)
    have hmonoB := zeroBitPreBlueprintNeighborhood_mono_of_craciunRatio_le_at_depth
      (ambient := n) (depth := n + 1) (face j) (base₁ := base j) (base₂ := base j)
      Set.Subset.rfl hq.le hqle (word j)
    have hpairAtMin :
        zeroBitPreBlueprintNeighborhood (face i) (base i)
            (craciunBinaryWordEpsilon (n + 1) q) (word i) ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j)
            (craciunBinaryWordEpsilon (n + 1) q) (word j) ⊆
        zeroBitPreBlueprintNeighborhood (face i) (base i)
            (craciunBinaryWordEpsilon (n + 1) (pairScaleValue (i, j))) (word i) ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j)
            (craciunBinaryWordEpsilon (n + 1) (pairScaleValue (i, j))) (word j) :=
      Set.inter_subset_inter hmonoA hmonoB
    exact hpairAtMin.trans ((pairScaleValue_spec (i, j)).2.2.2 hij)
  · refine ⟨diagonal, hdiagonal.1, hdiagonal.2.1, hdiagonal.2.2, ?_⟩
    intro i j hij
    exact (hι ⟨i⟩).elim

/-- A finite zero-bit face family admits one critical-facet width satisfying every inherited
common-face neighborhood constraint. For a nonempty projected shared face, the selected graph
tubes overlap only inside the already-built open neighborhood; away from that face, compact
center separation makes the tubes disjoint. Taking the minimum over the finite face-pair family
preserves all these constraints at one scale, as required before the next §7.4.3 fill stage. -/
theorem CompactZeroBitFiberPatchCover.exists_common_criticalFacet_scale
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
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ radius : ℝ, 0 < radius ∧ radius < cap ∧
      ∀ i j, i ≠ j →
        zeroBitPreBlueprintNeighborhood (face i) (base i)
            (fun p => if p = criticalFacetBinaryWord n then radius else 0)
            (criticalFacetBinaryWord n) ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j)
            (fun p => if p = criticalFacetBinaryWord n then radius else 0)
            (criticalFacetBinaryWord n) ⊆ neighborhood i j := by
  classical
  let word := criticalFacetBinaryWord n
  let width := fun (r : ℝ) (p : List Bool) => if p = word then r else 0
  have pairScale : ∀ i j, i ≠ j →
      ∃ r : ℝ, 0 < r ∧ r < cap ∧
        zeroBitPreBlueprintNeighborhood (face i) (base i) (width r) word ∩
          zeroBitPreBlueprintNeighborhood (face j) (base j) (width r) word ⊆
            neighborhood i j := by
    intro i j hij
    let shared := forgetLastCoordinate n '' (face i ∩ face j)
    by_cases hshared : shared.Nonempty
    · obtain ⟨r₀, hr₀, hinherited⟩ :=
        (cover i).exists_preBlueprint_intersection_subset_of_open_shared_face
          (cover j) hshared (hOpen i j hij) (hFace i j hij)
      let r := min r₀ (cap / 2)
      have hr : 0 < r := lt_min hr₀ (by linarith)
      have hrcap : r < cap :=
        (min_le_right r₀ (cap / 2)).trans_lt (by linarith)
      have hrle : r ≤ r₀ := min_le_left _ _
      have hmonoA : zeroBitPreBlueprintNeighborhood (face i) (base i ∩ base j)
          (width r) word ⊆ zeroBitPreBlueprintNeighborhood (face i) (base i ∩ base j)
            (width r₀) word :=
        (cover i).criticalFacetPreBlueprint_subset_of_radius_le (base i ∩ base j)
          Set.inter_subset_left hrle
      have hmonoB : zeroBitPreBlueprintNeighborhood (face j) (base i ∩ base j)
          (width r) word ⊆ zeroBitPreBlueprintNeighborhood (face j) (base i ∩ base j)
            (width r₀) word :=
        (cover j).criticalFacetPreBlueprint_subset_of_radius_le (base i ∩ base j)
          Set.inter_subset_right hrle
      have hrestrict := zeroBitPreBlueprintNeighborhood_inter_eq_commonBase
        (face i) (face j) (base i) (base j) (width r) word
      refine ⟨r, hr, hrcap, ?_⟩
      rw [hrestrict]
      exact (Set.inter_subset_inter hmonoA hmonoB).trans hinherited
    · have hsharedEmpty : shared = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hshared ⟨y, hy⟩
      let tile := base i ∩ base j
      have htileCompact : IsCompact tile :=
        (cover i).base_isCompact.inter (cover j).base_isCompact
      have havoid : tile ∩ shared = ∅ := by
        rw [hsharedEmpty]
        simp [tile]
      obtain ⟨r, hr, hrcap, hdisjoint⟩ :=
        (cover i).exists_disjoint_faceTubes_on_compact_base (cover j) tile htileCompact
          Set.inter_subset_left Set.inter_subset_right havoid hcap
      have hwidth := craciunCriticalFacetWord_prefix_width n r
      have htubeA : zeroBitPreBlueprintNeighborhood (face i) tile (width r) word =
          projectionFiberTube tile (cover i).center r := by
        exact zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
          (face i) tile (cover i).center (width r) word r
          (cover i).center_graph_on_face
          (fun y hy => (cover i).center_lift_mem_face hy.1) (by simpa [width, word] using hwidth)
      have htubeB : zeroBitPreBlueprintNeighborhood (face j) tile (width r) word =
          projectionFiberTube tile (cover j).center r := by
        exact zeroBitPreBlueprintNeighborhood_eq_projectionFiberTube_of_last_width
          (face j) tile (cover j).center (width r) word r
          (cover j).center_graph_on_face
          (fun y hy => (cover j).center_lift_mem_face hy.2) (by simpa [width, word] using hwidth)
      have hrestrict := zeroBitPreBlueprintNeighborhood_inter_eq_commonBase
        (face i) (face j) (base i) (base j) (width r) word
      refine ⟨r, hr, hrcap, ?_⟩
      rw [hrestrict, htubeA, htubeB, hdisjoint]
      exact Set.empty_subset _
  by_cases hι : Nonempty ι
  · let pairScaleValue : ι × ι → ℝ := fun ij =>
      if h : ij.1 ≠ ij.2 then Classical.choose (pairScale ij.1 ij.2 h) else cap / 2
    have pairScaleValue_spec (ij : ι × ι) :
        0 < pairScaleValue ij ∧ pairScaleValue ij < cap ∧
          (ij.1 ≠ ij.2 →
            zeroBitPreBlueprintNeighborhood (face ij.1) (base ij.1)
                (width (pairScaleValue ij)) word ∩
              zeroBitPreBlueprintNeighborhood (face ij.2) (base ij.2)
                (width (pairScaleValue ij)) word ⊆ neighborhood ij.1 ij.2) := by
      by_cases h : ij.1 ≠ ij.2
      · simpa [pairScaleValue, h] using Classical.choose_spec (pairScale ij.1 ij.2 h)
      · constructor
        · have hvalue : pairScaleValue ij = cap / 2 := by simp [pairScaleValue, h]
          rw [hvalue]
          linarith
        · constructor
          · have hvalue : pairScaleValue ij = cap / 2 := by simp [pairScaleValue, h]
            rw [hvalue]
            linarith
          · intro hneq
            exact (h hneq).elim
    obtain ⟨i₀⟩ := hι
    let scales : Finset ℝ := Finset.univ.image pairScaleValue
    have hscales : scales.Nonempty :=
      Finset.image_nonempty.mpr ⟨(i₀, i₀), Finset.mem_univ _⟩
    let radius := scales.min' hscales
    have hradiusMem : radius ∈ scales := Finset.min'_mem scales hscales
    obtain ⟨ij₀, _, hradiusEq⟩ := Finset.mem_image.mp hradiusMem
    have hradius : 0 < radius := by
      rw [← hradiusEq]
      exact (pairScaleValue_spec ij₀).1
    have hrcap : radius < cap := by
      rw [← hradiusEq]
      exact (pairScaleValue_spec ij₀).2.1
    refine ⟨radius, hradius, hrcap, ?_⟩
    intro i j hij
    have hradiusLe : radius ≤ pairScaleValue (i, j) := by
      exact Finset.min'_le scales (pairScaleValue (i, j))
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have hmonoA := (cover i).criticalFacetPreBlueprint_subset_of_radius_le
      (base i) Set.Subset.rfl hradiusLe
    have hmonoB := (cover j).criticalFacetPreBlueprint_subset_of_radius_le
      (base j) Set.Subset.rfl hradiusLe
    have hpairAtMin :
        zeroBitPreBlueprintNeighborhood (face i) (base i) (width radius) word ∩
            zeroBitPreBlueprintNeighborhood (face j) (base j) (width radius) word ⊆
          zeroBitPreBlueprintNeighborhood (face i) (base i)
              (width (pairScaleValue (i, j))) word ∩
            zeroBitPreBlueprintNeighborhood (face j) (base j)
              (width (pairScaleValue (i, j))) word :=
      Set.inter_subset_inter hmonoA hmonoB
    exact hpairAtMin.trans ((pairScaleValue_spec (i, j)).2.2 hij)
  · refine ⟨cap / 2, by linarith, by linarith, ?_⟩
    intro i j hij
    exact (hι ⟨i⟩).elim

/-- Construct zero-bit graph tubes over a finite compact cover of the projected face whose tile
interiors are pairwise disjoint. The same continuous section is used on every tile; openness of
the projection lifts the lower-dimensional disjointness to ambient tube interiors. -/
noncomputable def compactZeroBitFiberPatchCover_of_compactBaseCover {n : ℕ} {ι : Type*}
    [Fintype ι] (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    (baseTile : ι → Set (Fin n → ℝ)) (htileCompact : ∀ i, IsCompact (baseTile i))
    (htileInteriorsDisjoint : ∀ i j, i ≠ j →
      interior (baseTile i) ∩ interior (baseTile j) = ∅)
    (hbaseCover : chain.face (Fin.last n).castSucc = ⋃ i, baseTile i)
    (margin radius : ℝ)
    (hfaceSeparated : chain.face (Fin.last n).succ ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) margin)ᶜ)
    (hradius : 0 ≤ radius) (hsmall : radius < margin) :
    CompactZeroBitFiberPatchCover (chain.face (Fin.last n).succ)
      (chain.face (Fin.last n).castSucc) baseTile margin radius := by
  let hcenterExists := exists_compact_separated_zeroBitGraphTube chain hbit hface margin radius
    hfaceSeparated hradius hsmall
  let center := Classical.choose hcenterExists
  have hcenterData := Classical.choose_spec hcenterExists
  rcases hcenterData with
    ⟨hcenter, _, _, hfaceTube, hpositive, hseparated, hbasepoint, hcenterGraph⟩
  have htileBase : ∀ i, baseTile i ⊆ chain.face (Fin.last n).castSucc := by
    intro i y hy
    rw [hbaseCover]
    exact Set.mem_iUnion.mpr ⟨i, hy⟩
  refine ⟨center, hcenter, hface, hbaseCover, hfaceTube, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcenterGraph, hpositive, hradius, ?_⟩
  · rw [← projectionFiberTube_eq_iUnion_of_base_cover
      (chain.face (Fin.last n).castSucc) baseTile center radius hbaseCover]
    exact hfaceTube
  · intro i
    exact isCompact_projectionFiberTube_of_continuousOn (baseTile i) center
      (htileCompact i) (hcenter.mono (htileBase i)) hradius
  · intro i
    exact projectionFiberTube_projects_onto_base (baseTile i) center hradius
  · exact htileInteriorsDisjoint
  · intro i j hij
    exact disjoint_projectionFiberTube_ambientInteriors_of_disjoint_baseInteriors
      (baseTile i) (baseTile j) center radius hradius (htileInteriorsDisjoint i j hij)
  · intro i j
    exact projectionFiberTube_inter_of_same_center
      (baseTile i) (baseTile j) center radius
  · intro i x hx
    have hrestrict := projectionFiberTube_restrict_to_tile
      (chain.face (Fin.last n).castSucc) (baseTile i) center radius (htileBase i)
    rw [← hrestrict]
    exact ⟨hfaceTube hx.1, hx.2⟩
  · intro i y hy
    exact hbasepoint y (htileBase i hy)
  · intro i x hx
    have hrestrict := projectionFiberTube_restrict_to_tile
      (chain.face (Fin.last n).castSucc) (baseTile i) center radius (htileBase i)
    rw [← hrestrict] at hx
    exact hseparated hx.1

/-- A finite compact zero-bit cover over the projected face fits wholly inside the next
recursively defined pre-blueprint, provided each tube radius fits the new binary-prefix scale.
The previous stage contains the projected face, hence every lower tile; the graph-lift incidence
then places every tile tube in the zero-bit Minkowski thickening. -/
theorem CoordinateProjectedFaceChain.compactZeroBitFiberPatchCover_tubes_subset_preBlueprint
    {n : ℕ} {ι : Type*} [Fintype ι]
    (chain : CoordinateProjectedFaceChain (n + 1))
    {baseTile : ι → Set (Fin n → ℝ)} {margin radius : ℝ}
    (cover : CompactZeroBitFiberPatchCover
      (chain.face (Fin.last n).succ) (chain.face (Fin.last n).castSucc)
      baseTile margin radius)
    (epsilon : List Bool → ℝ) (word : List Bool)
    (hepsilon : ∀ p, 0 ≤ epsilon p)
    (hwidth : radius ≤ epsilon (word.take (n + 1)))
    (hbase : chain.face (Fin.last n).castSucc ⊆
      chain.preBlueprintNeighborhood epsilon word n) :
    (⋃ i : ι, projectionFiberTube (baseTile i) cover.center radius) ⊆
      chain.preBlueprintNeighborhood epsilon word (n + 1) := by
  have hrec : chain.preBlueprintNeighborhood epsilon word (n + 1) =
      zeroBitPreBlueprintNeighborhood (chain.face (Fin.last n).succ)
        (chain.preBlueprintNeighborhood epsilon word n) epsilon (word.take (n + 1)) := by
    simp [CoordinateProjectedFaceChain.preBlueprintNeighborhood, Fin.last]
  rw [hrec]
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
  apply cover.tile_tube_subset_zeroBitPreBlueprintNeighborhood
    (chain.preBlueprintNeighborhood epsilon word n) epsilon (word.take (n + 1))
    i hepsilon (by simpa [List.take_take] using hwidth)
  · intro y hy
    apply hbase
    rw [cover.baseTile_cover]
    exact Set.mem_iUnion.mpr ⟨i, hy⟩
  · exact hi

/-- The zero-bit Case 1.1 cover in Craciun v3, §7.4.3 needs no user-supplied projected tiling:
compactness of the projected face gives a finite compact cover with disjoint interiors, and the
graph-tube construction lifts it to the face patch. `patchRadius` controls the projected patch
diameters independently of the tube radius used for boundary separation. -/
theorem compactZeroBitFiberPatchCover_of_compactProjectedFace {n : ℕ}
    (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    (margin radius patchRadius : ℝ)
    (hfaceSeparated : chain.face (Fin.last n).succ ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) margin)ᶜ)
    (hradius : 0 ≤ radius) (hsmall : radius < margin)
    (hpatchRadius : 0 < patchRadius) :
    ∃ (cover : CompactFinitePatchCover (chain.face (Fin.last n).castSucc) patchRadius),
      letI : Fintype cover.Index := cover.fintypeIndex
      Nonempty (CompactZeroBitFiberPatchCover (chain.face (Fin.last n).succ)
        (chain.face (Fin.last n).castSucc) cover.patch margin radius) := by
  classical
  have hbaseCompact : IsCompact (chain.face (Fin.last n).castSucc) := by
    rw [← chain.projectedFace (Fin.last n)]
    exact hface.image (forgetLastAffine n).continuous_of_finiteDimensional
  let cover := compactFinitePatchCover_of_compact
    (chain.face (Fin.last n).castSucc) hbaseCompact hpatchRadius
  refine ⟨cover, ?_⟩
  letI : Fintype cover.Index := cover.fintypeIndex
  exact ⟨compactZeroBitFiberPatchCover_of_compactBaseCover chain hbit hface
    cover.patch cover.patch_compact cover.patch_interiors_disjoint cover.cover margin radius
    hfaceSeparated hradius hsmall⟩

/- A zero-bit local blueprint keeps the projected chamber label and chooses a representative on
the shared graph section for every nonempty face patch above a base tile. -/
structure CompactZeroBitLabeledFiberPatchCover {n : ℕ} {ι : Type*} [Fintype ι]
    (facePatch : Set (Fin (n + 1) → ℝ)) (base : Set (Fin n → ℝ))
    (baseTile : ι → Set (Fin n → ℝ)) (margin radius : ℝ)
    {κ : Type*} [Fintype κ] (region : κ → Set (Fin n → ℝ)) where
  cover : CompactZeroBitFiberPatchCover facePatch base baseTile margin radius
  label : ι → κ
  baseTile_subset_region : ∀ i, baseTile i ⊆ region (label i)
  basepoint : ∀ i,
    (facePatch ∩ {x | forgetLastCoordinate n x ∈ baseTile i}).Nonempty →
      Fin (n + 1) → ℝ
  basepoint_mem_tube : ∀ i hp,
    basepoint i hp ∈ projectionFiberTube (baseTile i) cover.center radius
  basepoint_projects_into_baseTile : ∀ i hp,
    forgetLastCoordinate n (basepoint i hp) ∈ baseTile i
  basepoint_projects_into_region : ∀ i hp,
    forgetLastCoordinate n (basepoint i hp) ∈ region (label i)

theorem compactZeroBitLabeledFiberPatchCover_of_openChambers {n : ℕ}
    (chain : CoordinateProjectedFaceChain (n + 1))
    (hbit : faceProjectionDimensionLetter
      (fun k => Module.finrank ℝ ((affineSpan ℝ (chain.face k)).direction))
      (Fin.last n) = false)
    (hface : IsCompact (chain.face (Fin.last n).succ))
    {κ : Type*} [Fintype κ] (region : κ → Set (Fin n → ℝ))
    (hregionOpen : ∀ i, IsOpen (region i))
    (hregionCover : chain.face (Fin.last n).castSucc ⊆ ⋃ i, region i)
    (maxMesh margin radius : ℝ) (hmaxMesh : 0 < maxMesh)
    (hfaceSeparated : chain.face (Fin.last n).succ ⊆
      (Metric.ball (0 : Fin (n + 1) → ℝ) margin)ᶜ)
    (hradius : 0 ≤ radius) (hsmall : radius < margin) :
    ∃ mesh : ℝ, 0 < mesh ∧ mesh ≤ maxMesh ∧
      ∃ labeled : CompactLabeledPatchCover
          (chain.face (Fin.last n).castSucc) mesh region,
        letI : Fintype labeled.cover.Index := labeled.cover.fintypeIndex
        Nonempty (CompactZeroBitLabeledFiberPatchCover
          (chain.face (Fin.last n).succ) (chain.face (Fin.last n).castSucc)
          labeled.cover.patch margin radius region) := by
  have hbaseCompact : IsCompact (chain.face (Fin.last n).castSucc) := by
    rw [← chain.projectedFace (Fin.last n)]
    exact hface.image (forgetLastAffine n).continuous_of_finiteDimensional
  obtain ⟨mesh, hmesh, hmeshBound, hlabeled⟩ :=
    compactLabeledPatchCover_of_finiteOpenCover
      (chain.face (Fin.last n).castSucc) hbaseCompact region hregionOpen
      hregionCover maxMesh hmaxMesh
  obtain ⟨labeled⟩ := hlabeled
  letI : Fintype labeled.cover.Index := labeled.cover.fintypeIndex
  let cover := compactZeroBitFiberPatchCover_of_compactBaseCover chain hbit hface
    labeled.cover.patch labeled.cover.patch_compact labeled.cover.patch_interiors_disjoint
    labeled.cover.cover margin radius hfaceSeparated hradius hsmall
  let basepoint : (i : labeled.cover.Index) →
      (chain.face (Fin.last n).succ ∩
        {x | forgetLastCoordinate n x ∈ labeled.cover.patch i}).Nonempty →
      Fin (n + 1) → ℝ := fun i hi =>
    let x := Classical.choose hi
    let y := forgetLastCoordinate n x
    Fin.snoc y (cover.center y)
  let basepointProjection : ∀ (i : labeled.cover.Index)
      (hi : (chain.face (Fin.last n).succ ∩
        {x | forgetLastCoordinate n x ∈ labeled.cover.patch i}).Nonempty),
      forgetLastCoordinate n (basepoint i hi) ∈ labeled.cover.patch i := by
    intro i hi
    let x := Classical.choose hi
    have hx := Classical.choose_spec hi
    have hy : forgetLastCoordinate n x ∈ labeled.cover.patch i := hx.2
    simpa [basepoint, x, forgetLastCoordinate] using hy
  refine ⟨mesh, hmesh, hmeshBound, labeled, ?_⟩
  refine ⟨⟨cover, labeled.label, labeled.patch_subset_region, basepoint, ?_,
    basepointProjection, ?_⟩⟩
  · intro i hi
    have hy := basepointProjection i hi
    rw [mem_projectionFiberTube_iff]
    refine ⟨hy, ?_⟩
    simpa [basepoint, forgetLastCoordinate] using cover.radius_nonneg
  · intro i hi
    exact labeled.patch_subset_region i (basepointProjection i hi)


/-- Every equal-width subtile of a compact bounded fiber band is compact when the base is compact
and the endpoint graphs are continuous. Closedness of the subtile is inherited from the
closed-base theorem above. -/
theorem isCompact_projectionFiberSubdivisionTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (horder : ∀ y ∈ base, lower y ≤ upper y) (i : Fin (m + 1)) :
    IsCompact (projectionFiberSubdivisionTile base lower upper i) := by
  exact IsCompact.of_isClosed_subset
    (isCompact_projectionFiberBand_bounded base lower upper hbase hlower hupper horder)
    (isClosed_projectionFiberSubdivisionTile base lower upper hbase.isClosed hlower hupper i)
    (projectionFiberSubdivisionTile_subset_band base lower upper horder i)

/-- The center of one equal-width strip in each projected vertical fiber. -/
noncomputable def projectionFiberSubdivisionCenter {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 1)) (y : Fin n → ℝ) : ℝ :=
  (projectionFiberSubdivisionEndpoint lower upper i.castSucc y +
    projectionFiberSubdivisionEndpoint lower upper i.succ y) / 2

/-- The center graph of a subdivided fiber tile is continuous when both boundary graphs are. -/
theorem continuous_projectionFiberSubdivisionCenter {n m : ℕ}
    (lower upper : (Fin n → ℝ) → ℝ) (i : Fin (m + 1))
    (hlower : Continuous lower) (hupper : Continuous upper) :
    Continuous (projectionFiberSubdivisionCenter lower upper i) := by
  have hleft := continuous_projectionFiberSubdivisionEndpoint lower upper i.castSucc
    hlower hupper
  have hright := continuous_projectionFiberSubdivisionEndpoint lower upper i.succ
    hlower hupper
  change Continuous (fun y =>
    (projectionFiberSubdivisionEndpoint lower upper i.castSucc y +
      projectionFiberSubdivisionEndpoint lower upper i.succ y) / 2)
  exact (hleft.add hright).div_const 2

/-- The center graph meets every fiber of its subdivision tile. -/
theorem projectionFiberSubdivisionCenter_mem_tile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (i : Fin (m + 1)) (y : Fin n → ℝ) (hy : y ∈ base) :
    Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y) ∈
      projectionFiberSubdivisionTile base lower upper i := by
  have hendpoints :
      projectionFiberSubdivisionEndpoint lower upper i.castSucc y ≤
        projectionFiberSubdivisionEndpoint lower upper i.succ y := by
    exact (tileScaleInterpolation_monotone_of_le (horder y hy))
      (Fin.castSucc_le_succ i)
  rw [mem_projectionFiberSubdivisionTile_snoc_iff]
  refine ⟨hy, ?_, ?_⟩
  · dsimp [projectionFiberSubdivisionCenter]
    linarith
  · dsimp [projectionFiberSubdivisionCenter]
    linarith

/-- On a nondegenerate fiber above an interior basepoint, the selected strip center lies in the
ordinary ambient interior of that strip. This is the local geometric fact behind the faithful
basepoint criterion in Craciun v3, §7.4.3, Step 2 and Remarks 7.5–7.7. -/
theorem projectionFiberSubdivisionCenter_mem_interior_tile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (i : Fin (m + 1)) (y : Fin n → ℝ) (hy : y ∈ interior base) :
    Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y) ∈
      interior (projectionFiberSubdivisionTile base lower upper i) := by
  let p := forgetLastCoordinate n
  let lo := projectionFiberSubdivisionEndpoint lower upper i.castSucc
  let hi := projectionFiberSubdivisionEndpoint lower upper i.succ
  have hybase : y ∈ base := interior_subset hy
  have hgap : lo y < hi y := by
    have hgapEq : hi y - lo y =
        (upper y - lower y) / ((m + 1 : ℕ) : ℝ) := by
      simpa [hi, lo] using projectionFiberSubdivisionEndpoint_gap lower upper i y
    have hgapPos : 0 < (upper y - lower y) / ((m + 1 : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr (horderStrict y hybase)) (by positivity)
    linarith
  have hcenterLo : lo y < projectionFiberSubdivisionCenter lower upper i y := by
    dsimp [projectionFiberSubdivisionCenter, lo, hi]
    linarith
  have hcenterHi : projectionFiberSubdivisionCenter lower upper i y < hi y := by
    dsimp [projectionFiberSubdivisionCenter, lo, hi]
    linarith
  have hp : Continuous p := (forgetLastCoordinate n).continuous_of_finiteDimensional
  have hlo : Continuous (fun x : Fin (n + 1) → ℝ => lo (p x)) :=
    (continuous_projectionFiberSubdivisionEndpoint lower upper i.castSucc hlower hupper).comp hp
  have hhi : Continuous (fun x : Fin (n + 1) → ℝ => hi (p x)) :=
    (continuous_projectionFiberSubdivisionEndpoint lower upper i.succ hlower hupper).comp hp
  have hlast : Continuous (fun x : Fin (n + 1) → ℝ => x (Fin.last n)) :=
    continuous_apply (Fin.last n)
  let U : Set (Fin (n + 1) → ℝ) :=
    p ⁻¹' interior base ∩ {x | lo (p x) < x (Fin.last n)} ∩
      {x | x (Fin.last n) < hi (p x)}
  have hUopen : IsOpen U := by
    change IsOpen ((p ⁻¹' interior base ∩ {x | lo (p x) < x (Fin.last n)}) ∩
      {x | x (Fin.last n) < hi (p x)})
    exact ((isOpen_interior.preimage hp).inter (isOpen_lt hlo hlast)).inter
      (isOpen_lt hlast hhi)
  have hUsub : U ⊆ projectionFiberSubdivisionTile base lower upper i := by
    intro x hx
    change x ∈ (p ⁻¹' interior base ∩ {x | lo (p x) < x (Fin.last n)}) ∩
      {x | x (Fin.last n) < hi (p x)} at hx
    rcases hx with ⟨⟨hbaseInt, hloX⟩, hhiX⟩
    change p x ∈ base ∧ lo (p x) ≤ x (Fin.last n) ∧
      x (Fin.last n) ≤ hi (p x)
    exact ⟨interior_subset hbaseInt, le_of_lt hloX, le_of_lt hhiX⟩
  rw [mem_interior]
  refine ⟨U, hUsub, hUopen, ?_⟩
  have hproj : p (Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y)) = y := by
    simp [p, forgetLastCoordinate]
  have hlastVal :
      (Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y) :
        Fin (n + 1) → ℝ) (Fin.last n) =
        projectionFiberSubdivisionCenter lower upper i y := by
    rw [Fin.snoc_last]
  let xc : Fin (n + 1) → ℝ := Fin.snoc y
    (projectionFiberSubdivisionCenter lower upper i y)
  have hcenterInU : xc ∈ U := by
    change ((p xc ∈ interior base) ∧ lo (p xc) < xc (Fin.last n)) ∧
      xc (Fin.last n) < hi (p xc)
    exact ⟨⟨by simpa [xc, hproj] using hy,
      by simpa [xc, hproj, hlastVal] using hcenterLo⟩,
      by simpa [xc, hproj, hlastVal] using hcenterHi⟩
  exact hcenterInU

/-- The graph of the selected center representatives over a projected tile. -/
def projectionFiberSubdivisionCenterGraph {n m : ℕ}
    (base : Set (Fin n → ℝ))
    (center : Fin (m + 1) → (Fin n → ℝ) → ℝ) (i : Fin (m + 1)) :
    Set (Fin (n + 1) → ℝ) :=
  {x | ∃ y ∈ base, x = Fin.snoc y (center i y)}

/-- Craciun v3, §7.4.3, Case 1.1 and Step 2: the graph of the selected representatives lies in
its strip and projects onto the entire intended base tile. Thus every lower-dimensional basepoint
has its chosen lift in the corresponding higher-dimensional tile, and projection of that lift
recovers the same point. -/
theorem projectionFiberSubdivisionCenterGraph_incidence {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (center : Fin (m + 1) → (Fin n → ℝ) → ℝ)
    (hcenterMem : ∀ i y, y ∈ base →
      Fin.snoc y (center i y) ∈ projectionFiberSubdivisionTile base lower upper i)
    (i : Fin (m + 1)) :
    projectionFiberSubdivisionCenterGraph base center i ⊆
        projectionFiberSubdivisionTile base lower upper i ∧
      forgetLastCoordinate n '' projectionFiberSubdivisionCenterGraph base center i = base := by
  constructor
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hcenterMem i y hy
  · ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, hproj⟩
      have hproj' : forgetLastCoordinate n (Fin.snoc z (center i z)) = z := by
        simp [forgetLastCoordinate]
      rw [hproj'] at hproj
      simpa [hproj] using hz
    · intro hy
      refine ⟨Fin.snoc y (center i y), ?_, ?_⟩
      · exact ⟨y, hy, rfl⟩
      · simp [forgetLastCoordinate]

/-- The center section over the interior of a projected base lies entirely in the ambient
interior of its lifted strip and still projects onto that full interior. This is the face-local
tile incidence used by the faithful-basepoint criterion of Craciun v3, §7.4.3, Remarks 7.5–7.7. -/
theorem projectionFiberSubdivisionCenterGraph_interior_incidence {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hlower : Continuous lower) (hupper : Continuous upper)
    (horderStrict : ∀ y ∈ base, lower y < upper y) (i : Fin (m + 1)) :
    projectionFiberSubdivisionCenterGraph (interior base)
        (fun _ => projectionFiberSubdivisionCenter lower upper i) i ⊆
        interior (projectionFiberSubdivisionTile base lower upper i) ∧
      forgetLastCoordinate n ''
        projectionFiberSubdivisionCenterGraph (interior base)
          (fun _ => projectionFiberSubdivisionCenter lower upper i) i = interior base := by
  constructor
  · rintro x ⟨y, hy, rfl⟩
    exact projectionFiberSubdivisionCenter_mem_interior_tile base lower upper hlower hupper
      horderStrict i y hy
  · ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, hproj⟩
      have hproj' : forgetLastCoordinate n
          (Fin.snoc z (projectionFiberSubdivisionCenter lower upper i z)) = z := by
        simp [forgetLastCoordinate]
      rw [hproj'] at hproj
      simpa [hproj] using hz
    · intro hy
      refine ⟨Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y), ?_, ?_⟩
      · exact ⟨y, hy, rfl⟩
      · simp [forgetLastCoordinate]

/-- A center selected in a positive-height fiber belongs to no other closed strip over the same
basepoint. Thus center representatives lie away from the shared endpoint seams of the equal-width
subdivision in Craciun v3, §7.4.3, Step 2. -/
theorem projectionFiberSubdivisionCenter_not_mem_otherTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horderStrict : ∀ y ∈ base, lower y < upper y)
    (i j : Fin (m + 1)) (hij : i ≠ j) {y : Fin n → ℝ} (hy : y ∈ base) :
    Fin.snoc y (projectionFiberSubdivisionCenter lower upper i y) ∉
      projectionFiberSubdivisionTile base lower upper j := by
  intro hmem
  have htile := (mem_projectionFiberSubdivisionTile_snoc_iff
    base lower upper j y (projectionFiberSubdivisionCenter lower upper i y)).mp hmem
  have hmidLo : projectionFiberSubdivisionEndpoint lower upper i.castSucc y <
      projectionFiberSubdivisionCenter lower upper i y := by
    dsimp [projectionFiberSubdivisionCenter]
    have hgap := projectionFiberSubdivisionEndpoint_gap lower upper i y
    have hgapPos : 0 < (upper y - lower y) / ((m + 1 : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr (horderStrict y hy)) (by positivity)
    linarith
  have hmidHi : projectionFiberSubdivisionCenter lower upper i y <
      projectionFiberSubdivisionEndpoint lower upper i.succ y := by
    dsimp [projectionFiberSubdivisionCenter]
    have hgap := projectionFiberSubdivisionEndpoint_gap lower upper i y
    have hgapPos : 0 < (upper y - lower y) / ((m + 1 : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr (horderStrict y hy)) (by positivity)
    linarith
  have hstrict := strictMono_tileScaleInterpolation (n := m) (horderStrict y hy)
  have hmono := hstrict.monotone
  by_cases hji : j.val < i.val
  · have hidx : j.succ ≤ i.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      simp
      omega
    have hendpoint := hmono hidx
    have hendpoint' : projectionFiberSubdivisionEndpoint lower upper j.succ y ≤
        projectionFiberSubdivisionEndpoint lower upper i.castSucc y := by
      simpa [projectionFiberSubdivisionEndpoint] using hendpoint
    exact (not_lt_of_ge (le_trans htile.2.2 hendpoint')) hmidLo
  · have hijval : i.val < j.val := by
      have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    have hidx : i.succ ≤ j.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      simp
      omega
    have hendpoint := hmono hidx
    have hendpoint' : projectionFiberSubdivisionEndpoint lower upper i.succ y ≤
        projectionFiberSubdivisionEndpoint lower upper j.castSucc y := by
      simpa [projectionFiberSubdivisionEndpoint] using hendpoint
    exact (not_lt_of_ge (le_trans hendpoint' htile.2.1)) hmidHi

/-- On a compact projected base, each continuous subdivision endpoint has a uniform
continuity modulus. This lets the projected tiling scale control endpoint variation uniformly. -/
theorem exists_uniform_projectionFiberSubdivisionEndpoint_variation {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (i : Fin (m + 2)) {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ base, ∀ z ∈ base,
      dist y z < η →
        dist (projectionFiberSubdivisionEndpoint lower upper i y)
          (projectionFiberSubdivisionEndpoint lower upper i z) < tolerance := by
  have hendpoint : Continuous (projectionFiberSubdivisionEndpoint lower upper i) :=
    continuous_projectionFiberSubdivisionEndpoint lower upper i hlower hupper
  exact (Metric.uniformContinuousOn_iff.mp
    (hbase.uniformContinuousOn_of_continuous hendpoint.continuousOn)) tolerance htolerance

/-- A strip with narrow fibers over a sufficiently small projected patch has small ambient
 diameter. The only variation term is the upper endpoint graph: comparing two points by way of
that common upper graph and each point's own lower endpoint costs at most `epsilon + tolerance`.
This is the quantitative bridge from the one-bit subdivision to the small-patch wall-chart lemma. -/
theorem projectionFiberSubdivisionTile_pair_dist_lt {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (epsilon tolerance δ η : ℝ)
    (i : Fin (m + 1)) (x y : Fin (n + 1) → ℝ)
    (hx : x ∈ projectionFiberSubdivisionTile base lower upper i)
    (hy : y ∈ projectionFiberSubdivisionTile base lower upper i)
    (hbaseSmall : dist (forgetLastCoordinate n x) (forgetLastCoordinate n y) < η)
    (hendpointVariation : ∀ a ∈ base, ∀ b ∈ base, dist a b < η →
      dist (projectionFiberSubdivisionEndpoint lower upper i.succ a)
        (projectionFiberSubdivisionEndpoint lower upper i.succ b) < tolerance)
    (hwidth : ∀ z ∈ base,
      projectionFiberSubdivisionEndpoint lower upper i.succ z -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc z ≤ epsilon)
    (hηsmall : η < δ) (hsmall : epsilon + tolerance < δ) (hδ : 0 < δ) :
    dist x y < δ := by
  let xbase := forgetLastCoordinate n x
  let ybase := forgetLastCoordinate n y
  let xlast := x (Fin.last n)
  let ylast := y (Fin.last n)
  have hxform : Fin.snoc xbase xlast = x := by
    ext j
    cases j using Fin.lastCases with
    | cast k => simp [xbase, forgetLastCoordinate, Fin.snoc_castSucc]
    | last => simp [xlast, Fin.snoc_last]
  have hyform : Fin.snoc ybase ylast = y := by
    ext j
    cases j using Fin.lastCases with
    | cast k => simp [ybase, forgetLastCoordinate, Fin.snoc_castSucc]
    | last => simp [ylast, Fin.snoc_last]
  have hxmem : Fin.snoc xbase xlast ∈
      projectionFiberSubdivisionTile base lower upper i := by simpa [hxform] using hx
  have hymem : Fin.snoc ybase ylast ∈
      projectionFiberSubdivisionTile base lower upper i := by simpa [hyform] using hy
  have hxm := (mem_projectionFiberSubdivisionTile_snoc_iff
    base lower upper i xbase xlast).mp hxmem
  have hym := (mem_projectionFiberSubdivisionTile_snoc_iff
    base lower upper i ybase ylast).mp hymem
  have hvarXY := hendpointVariation xbase hxm.1 ybase hym.1 hbaseSmall
  have hvarYX := hendpointVariation ybase hym.1 xbase hxm.1 (by simpa [dist_comm] using hbaseSmall)
  have hvarXY' : |projectionFiberSubdivisionEndpoint lower upper i.succ xbase -
      projectionFiberSubdivisionEndpoint lower upper i.succ ybase| < tolerance := by
    simpa [Real.dist_eq] using hvarXY
  have hvarYX' : |projectionFiberSubdivisionEndpoint lower upper i.succ ybase -
      projectionFiberSubdivisionEndpoint lower upper i.succ xbase| < tolerance := by
    simpa [Real.dist_eq] using hvarYX
  have hxwidth := hwidth xbase hxm.1
  have hywidth := hwidth ybase hym.1
  have hvarXYle : projectionFiberSubdivisionEndpoint lower upper i.succ xbase -
      projectionFiberSubdivisionEndpoint lower upper i.succ ybase ≤ tolerance :=
    (le_abs_self _).trans hvarXY'.le
  have hvarYXle : projectionFiberSubdivisionEndpoint lower upper i.succ ybase -
      projectionFiberSubdivisionEndpoint lower upper i.succ xbase ≤ tolerance :=
    (le_abs_self _).trans hvarYX'.le
  have hlastUpper : xlast - ylast ≤ epsilon + tolerance := by
    calc
      xlast - ylast ≤
          projectionFiberSubdivisionEndpoint lower upper i.succ xbase -
            projectionFiberSubdivisionEndpoint lower upper i.castSucc ybase := by
              linarith [hxm.2.2, hym.2.1]
      _ = (projectionFiberSubdivisionEndpoint lower upper i.succ xbase -
            projectionFiberSubdivisionEndpoint lower upper i.succ ybase) +
          (projectionFiberSubdivisionEndpoint lower upper i.succ ybase -
            projectionFiberSubdivisionEndpoint lower upper i.castSucc ybase) := by ring
      _ ≤ tolerance + epsilon := by linarith [hvarXYle, hywidth]
      _ = epsilon + tolerance := by ring
  have hlastLower : ylast - xlast ≤ epsilon + tolerance := by
    calc
      ylast - xlast ≤
          projectionFiberSubdivisionEndpoint lower upper i.succ ybase -
            projectionFiberSubdivisionEndpoint lower upper i.castSucc xbase := by
              linarith [hym.2.2, hxm.2.1]
      _ = (projectionFiberSubdivisionEndpoint lower upper i.succ ybase -
            projectionFiberSubdivisionEndpoint lower upper i.succ xbase) +
          (projectionFiberSubdivisionEndpoint lower upper i.succ xbase -
            projectionFiberSubdivisionEndpoint lower upper i.castSucc xbase) := by ring
      _ ≤ tolerance + epsilon := by linarith [hvarYXle, hxwidth]
      _ = epsilon + tolerance := by ring
  have hlastAbs : |xlast - ylast| ≤ epsilon + tolerance := by
    apply abs_le.mpr
    constructor
    · linarith [hlastLower]
    · exact hlastUpper
  have hlastNorm : ‖xlast - ylast‖ < δ := by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt hlastAbs hsmall
  rw [dist_eq_norm]
  apply (pi_norm_lt_iff hδ).2
  intro j
  cases j using Fin.lastCases with
  | cast k =>
      have hcoord : ‖(xbase - ybase) k‖ ≤ ‖xbase - ybase‖ := norm_le_pi_norm _ k
      have hcoord' : ‖(x - y) k.castSucc‖ = ‖(xbase - ybase) k‖ := by
        simp [xbase, ybase, forgetLastCoordinate]
      rw [hcoord']
      have hbaseNorm : ‖xbase - ybase‖ < δ := by
        calc
          ‖xbase - ybase‖ = dist xbase ybase := by rw [dist_eq_norm]
          _ < η := by simpa [xbase, ybase] using hbaseSmall
          _ < δ := hηsmall
      exact lt_of_le_of_lt hcoord hbaseNorm
  | last =>
      simpa [xlast, ylast] using hlastNorm

/-- A compact base gives each refined strip a projected-diameter threshold that guarantees
ambient diameter below `δ`. The threshold is chosen from uniform continuity of the strip's upper
endpoint; the strip-width and endpoint-variation budgets add to less than `δ`. -/
theorem exists_projectionFiberSubdivisionTile_modulus_of_compactBase {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (hbase : IsCompact base) (hlower : Continuous lower) (hupper : Continuous upper)
    (epsilon tolerance δ : ℝ) (hepsilon : 0 < tolerance)
    (i : Fin (m + 1))
    (hwidth : ∀ z ∈ base,
      projectionFiberSubdivisionEndpoint lower upper i.succ z -
        projectionFiberSubdivisionEndpoint lower upper i.castSucc z ≤ epsilon)
    (hbudget : epsilon + tolerance < δ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧ ∀ x y,
      x ∈ projectionFiberSubdivisionTile base lower upper i →
      y ∈ projectionFiberSubdivisionTile base lower upper i →
      dist (forgetLastCoordinate n x) (forgetLastCoordinate n y) < η → dist x y < δ := by
  obtain ⟨η₀, hη₀, hvariation⟩ :=
    exists_uniform_projectionFiberSubdivisionEndpoint_variation
      base lower upper hbase hlower hupper i.succ hepsilon
  let η := min η₀ (δ / 2)
  have hη : 0 < η := lt_min hη₀ (half_pos hδ)
  have hηδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨η, hη, hηδ, ?_⟩
  intro x y hx hy hprojected
  have hvariation' : ∀ a ∈ base, ∀ b ∈ base, dist a b < η →
      dist (projectionFiberSubdivisionEndpoint lower upper i.succ a)
        (projectionFiberSubdivisionEndpoint lower upper i.succ b) < tolerance := by
    intro a ha b hb hab
    exact hvariation a ha b hb (lt_of_lt_of_le hab (min_le_left _ _))
  exact projectionFiberSubdivisionTile_pair_dist_lt base lower upper epsilon tolerance δ η i x y
    hx hy hprojected hvariation' hwidth hηδ hbudget hδ

/-- Points strictly between the two endpoints of a subdivision strip, fiber by fiber. This
captures non-overlap of the strip interiors in the newly subdivided coordinate. -/
def projectionFiberSubdivisionFiberInteriorTile {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (i : Fin (m + 1)) : Set (Fin (n + 1) → ℝ) :=
  {x | let y := forgetLastCoordinate n x
    y ∈ base ∧
      projectionFiberSubdivisionEndpoint lower upper i.castSucc y < x (Fin.last n) ∧
      x (Fin.last n) <
        projectionFiberSubdivisionEndpoint lower upper i.succ y}

/-- Membership in a fiberwise interior strip is strict membership between adjacent endpoints. -/
theorem mem_projectionFiberSubdivisionFiberInteriorTile_iff {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (i : Fin (m + 1)) (x : Fin (n + 1) → ℝ) :
    x ∈ projectionFiberSubdivisionFiberInteriorTile base lower upper i ↔
      forgetLastCoordinate n x ∈ base ∧
        projectionFiberSubdivisionEndpoint lower upper i.castSucc
          (forgetLastCoordinate n x) < x (Fin.last n) ∧
        x (Fin.last n) <
          projectionFiberSubdivisionEndpoint lower upper i.succ
            (forgetLastCoordinate n x) := by
  simp [projectionFiberSubdivisionFiberInteriorTile]

/-- Distinct equal-width subtiles have disjoint interiors along each projected fiber. Their closed
sets may share endpoint seams, which are intentionally excluded here. -/
theorem disjoint_projectionFiberSubdivisionFiberInteriorTiles {n m : ℕ}
    (base : Set (Fin n → ℝ)) (lower upper : (Fin n → ℝ) → ℝ)
    (horder : ∀ y ∈ base, lower y ≤ upper y)
    (i j : Fin (m + 1)) (hij : i ≠ j) :
    projectionFiberSubdivisionFiberInteriorTile base lower upper i ∩
      projectionFiberSubdivisionFiberInteriorTile base lower upper j = ∅ := by
  ext x
  constructor
  · rintro ⟨hxi, hxj⟩
    obtain ⟨hy, hlefti, hrighti⟩ :=
      (mem_projectionFiberSubdivisionFiberInteriorTile_iff
        base lower upper i x).mp hxi
    obtain ⟨_, hleftj, hrightj⟩ :=
      (mem_projectionFiberSubdivisionFiberInteriorTile_iff
        base lower upper j x).mp hxj
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · have hidx : i.succ ≤ j.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simp
        omega
      have hendpoints :
          projectionFiberSubdivisionEndpoint lower upper i.succ
              (forgetLastCoordinate n x) ≤
            projectionFiberSubdivisionEndpoint lower upper j.castSucc
              (forgetLastCoordinate n x) := by
        exact (tileScaleInterpolation_monotone_of_le (horder _ hy)) hidx
      exact (not_lt_of_ge hendpoints) (lt_trans hleftj hrighti)
    · have hidx : j.succ ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simp
        omega
      have hendpoints :
          projectionFiberSubdivisionEndpoint lower upper j.succ
              (forgetLastCoordinate n x) ≤
            projectionFiberSubdivisionEndpoint lower upper i.castSucc
              (forgetLastCoordinate n x) := by
        exact (tileScaleInterpolation_monotone_of_le (horder _ hy)) hidx
      exact (not_lt_of_ge hendpoints) (lt_trans hlefti hrightj)
  · simp


end ZeroSeparatingInduction
end CRNT
