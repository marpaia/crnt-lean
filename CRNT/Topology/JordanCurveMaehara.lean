import CRNT.Topology.PlanarJaniszewski

/-!
# The Jordan Curve Theorem in `ℝ²` (Maehara–Janiszewski proof)

This module proves `CRNT.Planar.jordanSeparationTarget : SimplePlanarLoop.JordanSeparationTarget`,
the complete Jordan Curve Theorem in `Phase2 = EuclideanSpace ℝ (Fin 2)`:

Every `L : SimplePlanarLoop` separates `Phase2 \ L.trace` into exactly two nonempty open connected
components:
- a **bounded** component `interior` (with `interior ⊆ convexHull ℝ L.trace`), and
- an **unbounded** component `exterior`,
whose common topological frontier is `L.trace`.

## Proof architecture (0 sorries, 0 custom axioms)

1. **Two-arc decomposition & nontrivial horizontal span**
   (`SimplePlanarLoop.exists_two_arcs_between`, `SimplePlanarLoop.exists_xmin_lt_xmax`):
   any two distinct points on `L.trace` split `L.trace` into two simple arcs meeting only at those
   endpoints, and by IVT `min_{L} x₀ < max_{L} x₀`.
2. **Stub-rectangle arc separation** (`stubArc_rectangle_split`):
   for a tight bounding rectangle `R_+ = [x_min - 1, x_max + 1] × [y_min - 1, y_max + 1]` and a
   simple arc `γ` from `a` (on `x = x_min`) to `b` (on `x = x_max`) extended by horizontal stubs
   `e_a, e_b` to `∂ R_+`, `R_+ \ A_ext` splits into **exactly two** connected components `N`
   (containing the upper boundary) and `S` (containing the lower boundary), by `rectangle_crossing`
   and `arc_non_separation`.
3. **Existence of bounded interior and connected unbounded exterior**
   (`SimplePlanarLoop.exists_bounded_exterior_partition`):
   applying `stubArc_rectangle_split` to both arcs `J₁, J₂` between `a, b` and using the vertical
   midline in `R_+ \ (e_a ∪ e_b)` yields (after swapping if needed) `J₂° ⊆ S₁`, `J₁° ⊆ N₂`,
   nonempty open bounded `D := S₁ ∩ N₂`, and open connected unbounded `E := L.traceᶜ \ D`.
4. **Connectedness of `D` (uniqueness of bounded component)**
   (`SimplePlanarLoop.isConnected_boundedPart`):
   if `D` had two distinct components `D₁, D₂`, shooting vertical rays from `p₁ ∈ D₁` to first hits
   `s₁, n₁ ∈ L.trace` gives a vertical cross-cut `V₁` inside `D₁`, splitting `L` into two loops
   `K₁ = A₁ ∪ V₁`, `K₂ = A₂ ∪ V₁` with `K₁.trace ∩ K₂.trace = V₁` connected. Both `E` and `D₂` lie
   in the unbounded components of `K₁ᶜ` and `K₂ᶜ`, so `janiszewski_unbounded` forces `D₂` to be
   unbounded, a contradiction.
5. **Convex-hull containment** (`open_subset_convexHull_of_ray_escape`):
   nearest-point projection onto `closure (convexHull ℝ L.trace)` puts `D ⊆ closure (convexHull ℝ L.trace)`,
   and 2D Cramer's rule on an open triangle around any `x ∈ D` upgrades `D ⊆ convexHull ℝ L.trace`.
-/

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace CRNT
namespace Planar

/-! ## 1. Helper lemmas on `Phase2`, convex subsets, and simple planar loops -/

/-- Construct a `Phase2` point from its two coordinates. -/
def mkP2 (x y : ℝ) : Phase2 := WithLp.toLp 2 ![x, y]

@[simp] theorem mkP2_zero (x y : ℝ) : (mkP2 x y) 0 = x := rfl
@[simp] theorem mkP2_one (x y : ℝ) : (mkP2 x y) 1 = y := rfl

theorem eq_of_coords {p q : Phase2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem continuous_mkP2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => mkP2 (f x) (g x) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> [exact hf; exact hg])

theorem continuous_seg (p q : Phase2) : Continuous fun t : ℝ => (1 - t) • p + t • q :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem isPreconnected_seg (p q : Phase2) :
    IsPreconnected ((fun t : ℝ => (1 - t) • p + t • q) '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ (continuous_seg p q).continuousOn

/-- A subset of `Phase2` that is open in a convex set `C` is locally path-connected:
its connected components in `C` are relatively open in `C` and path-connected. -/
theorem isOpen_in_convex_connectedComponentIn {C U : Set Phase2} (hC : Convex ℝ C)
    (hU_open : ∃ W : Set Phase2, IsOpen W ∧ U = C ∩ W) (p : Phase2) :
    ∃ W' : Set Phase2, IsOpen W' ∧ connectedComponentIn U p = C ∩ W' := by
  obtain ⟨W, hW_open, rfl⟩ := hU_open
  let V : Set Phase2 := connectedComponentIn (C ∩ W) p
  -- For every `x ∈ V`, there is `r > 0` with `ball x r ⊆ W`, and then `C ∩ ball x r` is convex
  -- (hence connected!) and lies in `C ∩ W`, so `C ∩ ball x r ⊆ V`!
  have hball : ∀ x ∈ V, ∃ r > (0 : ℝ), ball x r ⊆ W ∧ C ∩ ball x r ⊆ V := by
    intro x hx
    have hxCW : x ∈ C ∩ W := connectedComponentIn_subset (C ∩ W) p hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open x hxCW.2
    refine ⟨r, hr_pos, hr_sub, ?_⟩
    have hconv : Convex ℝ (C ∩ ball x r) := hC.inter (convex_ball x r)
    have hsub : C ∩ ball x r ⊆ C ∩ W := inter_subset_inter_right C hr_sub
    have hx_in : x ∈ C ∩ ball x r := ⟨hxCW.1, mem_ball_self hr_pos⟩
    have hVx : V = connectedComponentIn (C ∩ W) x := connectedComponentIn_eq hx
    rw [hVx]
    exact hconv.isPreconnected.subset_connectedComponentIn hx_in hsub
  let W' : Set Phase2 := ⋃ x : ↥V, ball x.1 (hball x.1 x.2).choose
  refine ⟨W', isOpen_iUnion fun x => isOpen_ball, subset_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨(connectedComponentIn_subset (C ∩ W) p hx).1, ?_⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hball x hx).choose_spec.1⟩
  · rintro y ⟨hyC, hyW'⟩
    obtain ⟨⟨x, hxV⟩, hy_ball⟩ := mem_iUnion.mp hyW'
    exact (hball x hxV).choose_spec.2.2 ⟨hyC, hy_ball⟩

/-- A connected set `V ⊆ C` that is relatively open in a convex set `C ⊆ Phase2` is path-connected. -/
theorem isPathConnected_of_isConnected_relOpen_convex {C V : Set Phase2} (hC : Convex ℝ C)
    (hV_conn : IsConnected V) (hV_relOpen : ∃ W : Set Phase2, IsOpen W ∧ V = C ∩ W) :
    IsPathConnected V := by
  obtain ⟨W, hW_open, rfl⟩ := hV_relOpen
  obtain ⟨x₀, hx₀⟩ := hV_conn.nonempty
  let P : Set Phase2 := {y | JoinedIn (C ∩ W) x₀ y}
  have hP_sub : P ⊆ C ∩ W := fun y hy => hy.target_mem
  have hP_ball : ∀ x ∈ C ∩ W, ∃ r > (0 : ℝ), C ∩ ball x r ⊆ C ∩ W ∧
      ∀ y ∈ C ∩ ball x r, JoinedIn (C ∩ W) x y := by
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open x hx.2
    refine ⟨r, hr_pos, inter_subset_inter_right C hr_sub, fun y hy => ?_⟩
    have hseg : ∀ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ C ∩ ball x r := fun t =>
      (hC.inter (convex_ball x r)) ⟨hx.1, mem_ball_self hr_pos⟩ hy
        (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    exact ⟨{
      toFun := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y
      continuous_toFun := by continuity
      source' := by simp
      target' := by simp }, fun t => inter_subset_inter_right C hr_sub (hseg t)⟩
  -- Both `P` and `(C ∩ W) \ P` are relatively open in `C ∩ W`, so connectedness forces `P = C ∩ W`.
  let W₁ : Set Phase2 := ⋃ x : ↥P, ball x.1 (hP_ball x.1 (hP_sub x.2)).choose
  let W₂ : Set Phase2 := ⋃ x : ↥((C ∩ W) \ P), ball x.1 (hP_ball x.1 x.2.1).choose
  have hW₁_open : IsOpen W₁ := isOpen_iUnion fun _ => isOpen_ball
  have hW₂_open : IsOpen W₂ := isOpen_iUnion fun _ => isOpen_ball
  have hcover : C ∩ W ⊆ W₁ ∪ W₂ := fun x hx => by
    by_cases hxP : x ∈ P
    · exact Or.inl (mem_iUnion.mpr ⟨⟨x, hxP⟩, mem_ball_self (hP_ball x hx).choose_spec.1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨x, ⟨hx, hxP⟩⟩, mem_ball_self (hP_ball x hx).choose_spec.1⟩)
  have hdisj : Disjoint (C ∩ W ∩ W₁) (C ∩ W ∩ W₂) := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨hyC, _⟩, hyW₁⟩ ⟨_, hyW₂⟩
    obtain ⟨⟨x₁, hx₁P⟩, hy_b1⟩ := mem_iUnion.mp hyW₁
    obtain ⟨⟨x₂, hx₂_mem, hx₂_notP⟩, hy_b2⟩ := mem_iUnion.mp hyW₂
    have hyP : JoinedIn (C ∩ W) x₀ y :=
      hx₁P.trans ((hP_ball x₁ (hP_sub hx₁P)).choose_spec.2.2 y ⟨hyC, hy_b1⟩)
    have hx₂y : JoinedIn (C ∩ W) x₂ y :=
      (hP_ball x₂ hx₂_mem).choose_spec.2.2 y ⟨hyC, hy_b2⟩
    exact hx₂_notP (hyP.trans hx₂y.symm)
  have hmeet : ((C ∩ W) ∩ W₁).Nonempty :=
    ⟨x₀, hx₀, mem_iUnion.mpr ⟨⟨x₀, JoinedIn.refl hx₀⟩, mem_ball_self (hP_ball x₀ hx₀).choose_spec.1⟩⟩
  have hsub_W₁ : C ∩ W ⊆ W₁ := by
    by_contra hnot
    obtain ⟨y, hyCW, hy_notW₁⟩ := Set.not_subset.mp hnot
    have hyW₂ : y ∈ W₂ := (hcover hyCW).resolve_left hy_notW₁
    have hne := hV_conn.isPreconnected W₁ W₂ hW₁_open hW₂_open hcover hmeet ⟨y, hyCW, hyW₂⟩
    obtain ⟨z, hzCW, hzW₁, hzW₂⟩ := hne
    exact Set.disjoint_left.mp hdisj ⟨hzCW, hzW₁⟩ ⟨hzCW, hzW₂⟩
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  obtain ⟨⟨x₁, hx₁P⟩, hy_b1⟩ := mem_iUnion.mp (hsub_W₁ hy)
  exact hx₁P.trans ((hP_ball x₁ (hP_sub hx₁P)).choose_spec.2.2 y ⟨hy.1, hy_b1⟩)

/-- **Two-arc decomposition of a `SimplePlanarLoop`**: any two distinct points `a, b ∈ L.trace`
split `L.trace` into two simple arcs `γ₁, γ₂ : [0, 1] → Phase2` joining `a` to `b` whose traces
union to `L.trace` and intersect solely at `{a, b}`. -/
theorem SimplePlanarLoop.exists_two_arcs_between (L : SimplePlanarLoop) {a b : Phase2}
    (ha : a ∈ L.trace) (hb : b ∈ L.trace) (hab : a ≠ b) :
    ∃ (γ₁ γ₂ : ℝ → Phase2),
      ContinuousOn γ₁ (Icc (0 : ℝ) 1) ∧ InjOn γ₁ (Icc (0 : ℝ) 1) ∧
      γ₁ 0 = a ∧ γ₁ 1 = b ∧
      ContinuousOn γ₂ (Icc (0 : ℝ) 1) ∧ InjOn γ₂ (Icc (0 : ℝ) 1) ∧
      γ₂ 0 = a ∧ γ₂ 1 = b ∧
      (γ₁ '' Icc (0 : ℝ) 1) ∪ (γ₂ '' Icc (0 : ℝ) 1) = L.trace ∧
      (γ₁ '' Icc (0 : ℝ) 1) ∩ (γ₂ '' Icc (0 : ℝ) 1) = {a, b} := by
  have hex_Ico : ∀ p ∈ L.trace, ∃ t ∈ Ico (0 : ℝ) 1, L.curve t = p := by
    rintro p ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, L.closes⟩
    · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := hex_Ico a ha
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := hex_Ico b hb
  have hs_ne : s₁ ≠ s₂ := fun h => hab (by rw [← hs₁_eq, ← hs₂_eq, h])
  let d : ℝ := if s₁ < s₂ then s₂ - s₁ else s₂ + 1 - s₁
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · linarith
    · linarith [hs₁.2, hs₂.1]
  have hd_lt : d < 1 := by
    dsimp only [d]; split_ifs with h
    · linarith [hs₁.1, hs₂.2]
    · have : s₂ < s₁ := lt_of_le_of_ne (not_lt.mp h) hs_ne.symm
      linarith
  have hc_s₁ : L.periodicCurve s₁ = a := by rw [L.periodicCurve_eq ⟨hs₁.1, hs₁.2.le⟩, hs₁_eq]
  have hc_s₁d : L.periodicCurve (s₁ + d) = b := by
    dsimp only [d]; split_ifs with h
    · have : s₁ + (s₂ - s₁) = s₂ := by ring
      rw [this, L.periodicCurve_eq ⟨hs₂.1, hs₂.2.le⟩, hs₂_eq]
    · have : s₁ + (s₂ + 1 - s₁) = s₂ + 1 := by ring
      rw [this, L.periodicCurve_add_one, L.periodicCurve_eq ⟨hs₂.1, hs₂.2.le⟩, hs₂_eq]
  have hc_s₁sub : L.periodicCurve (s₁ - (1 - d)) = b := by
    have : s₁ + d = (s₁ - (1 - d)) + 1 := by ring
    rw [← hc_s₁d, this, L.periodicCurve_add_one]
  let γ₁ : ℝ → Phase2 := fun t => L.periodicCurve (s₁ + t * d)
  let γ₂ : ℝ → Phase2 := fun t => L.periodicCurve (s₁ - t * (1 - d))
  have hper_inj : ∀ u₁ u₂ : ℝ, L.periodicCurve u₁ = L.periodicCurve u₂ → |u₁ - u₂| < 1 → u₁ = u₂ := by
    intro u₁ u₂ heq hdiff
    have hfr : Int.fract u₁ = Int.fract u₂ :=
      L.injective_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ heq
    have hk : u₁ - u₂ = ((Int.floor u₁ - Int.floor u₂ : ℤ) : ℝ) := by
      push_cast; linarith [Int.fract_add_floor u₁, Int.fract_add_floor u₂]
    rw [hk] at hdiff
    set k : ℤ := Int.floor u₁ - Int.floor u₂
    have hk1 : k < 1 := Int.cast_lt.mp ((le_abs_self (k : ℝ)).trans_lt hdiff)
    have hk2 : -1 < k := Int.cast_lt.mp (by exact_mod_cast (by linarith [(neg_le_abs (k : ℝ)).trans_lt hdiff] : (-1 : ℝ) < k))
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    linarith
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 1) :=
    (L.continuous_periodicCurve.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 1) :=
    (L.continuous_periodicCurve.comp (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
  have hγ₁_inj : InjOn γ₁ (Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hdiff : |(s₁ + t₁ * d) - (s₁ + t₂ * d)| < 1 := by
      have h1 : (s₁ + t₁ * d) - (s₁ + t₂ * d) = (t₁ - t₂) * d := by ring
      rw [h1, abs_mul, abs_of_pos hd_pos]
      have ht : |t₁ - t₂| ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
      nlinarith
    have hu := hper_inj _ _ heq hdiff
    have : (t₁ - t₂) * d = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd_pos.ne')
  have hγ₂_inj : InjOn γ₂ (Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1d : 0 < 1 - d := by linarith
    have hdiff : |(s₁ - t₁ * (1 - d)) - (s₁ - t₂ * (1 - d))| < 1 := by
      have h1 : (s₁ - t₁ * (1 - d)) - (s₁ - t₂ * (1 - d)) = (t₂ - t₁) * (1 - d) := by ring
      rw [h1, abs_mul, abs_of_pos h1d]
      have ht : |t₂ - t₁| ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
      nlinarith
    have hu := hper_inj _ _ heq hdiff
    have : (t₁ - t₂) * (1 - d) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1d.ne')
  have hγ₁0 : γ₁ 0 = a := by simp [γ₁, hc_s₁]
  have hγ₁1 : γ₁ 1 = b := by simp [γ₁, hc_s₁d]
  have hγ₂0 : γ₂ 0 = a := by simp [γ₂, hc_s₁]
  have hγ₂1 : γ₂ 1 = b := by simp [γ₂, hc_s₁sub]
  have hunion : (γ₁ '' Icc (0 : ℝ) 1) ∪ (γ₂ '' Icc (0 : ℝ) 1) = L.trace := by
    refine subset_antisymm ?_ ?_
    · rintro _ (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
      · exact ⟨Int.fract _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
      · exact ⟨Int.fract _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      -- Shift `s` into `[s₁, s₁ + 1]`.
      let u : ℝ := if s₁ ≤ s then s else s + 1
      have hcu : L.periodicCurve u = L.curve s := by
        dsimp only [u]; split_ifs with h
        · exact L.periodicCurve_eq hs
        · rw [L.periodicCurve_add_one, L.periodicCurve_eq hs]
      have hu_ge : s₁ ≤ u := by
        dsimp only [u]; split_ifs with h
        · exact h
        · linarith [hs.1, hs₁.2]
      have hu_le : u ≤ s₁ + 1 := by
        dsimp only [u]; split_ifs with h
        · linarith [hs.2, hs₁.1]
        · linarith
      by_cases hmid : u ≤ s₁ + d
      · left
        refine ⟨(u - s₁) / d, ⟨div_nonneg (by linarith) hd_pos.le,
          (div_le_one hd_pos).mpr (by linarith)⟩, ?_⟩
        dsimp only [γ₁]
        rw [div_mul_cancel₀ _ hd_pos.ne', add_sub_cancel, hcu]
      · right
        have h1d : 0 < 1 - d := by linarith
        refine ⟨(s₁ + 1 - u) / (1 - d), ⟨div_nonneg (by linarith) h1d.le,
          (div_le_one h1d).mpr (by linarith)⟩, ?_⟩
        dsimp only [γ₂]
        rw [div_mul_cancel₀ _ h1d.ne']
        have hshift : s₁ - (s₁ + 1 - u) + 1 = u := by ring
        rw [← L.periodicCurve_add_one, hshift, hcu]
  have hinter : (γ₁ '' Icc (0 : ℝ) 1) ∩ (γ₂ '' Icc (0 : ℝ) 1) = {a, b} := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h2⟩⟩
      let u₁ : ℝ := s₁ + t₁ * d
      let u₂ : ℝ := s₁ - t₂ * (1 - d)
      have hfr : Int.fract u₁ = Int.fract u₂ :=
        L.injective_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h2.symm
      set k : ℤ := Int.floor u₁ - Int.floor u₂
      have hk : u₁ - u₂ = (k : ℝ) := by
        dsimp only [k]; push_cast; linarith [Int.fract_add_floor u₁, Int.fract_add_floor u₂]
      have hsum : u₁ - u₂ = t₁ * d + t₂ * (1 - d) := by dsimp only [u₁, u₂]; ring
      have hge0 : (0 : ℝ) ≤ (k : ℝ) := by rw [← hk, hsum]; nlinarith [ht₁.1, ht₂.1, hd_pos, hd_lt]
      have hle1 : (k : ℝ) ≤ 1 := by rw [← hk, hsum]; nlinarith [ht₁.2, ht₂.2, hd_pos, hd_lt]
      have hk01 : k = 0 ∨ k = 1 := by
        have h1 : (0 : ℤ) ≤ k := by exact_mod_cast hge0
        have h2' : k ≤ (1 : ℤ) := by exact_mod_cast hle1
        omega
      rcases hk01 with hk0 | hk1
      · left
        have h0 : t₁ * d + t₂ * (1 - d) = 0 := by rw [← hsum, hk, hk0, Int.cast_zero]
        have ht1d_nn : 0 ≤ t₁ * d := mul_nonneg ht₁.1 hd_pos.le
        have ht2d_nn : 0 ≤ t₂ * (1 - d) := mul_nonneg ht₂.1 (by linarith)
        have ht1d0 : t₁ * d = 0 := by linarith
        have ht10 : t₁ = 0 := (mul_eq_zero.mp ht1d0).resolve_right hd_pos.ne'
        rw [ht10, hγ₁0]
      · right
        have h1 : t₁ * d + t₂ * (1 - d) = 1 := by rw [← hsum, hk, hk1, Int.cast_one]
        have ht1d_le : t₁ * d ≤ d := mul_le_of_le_one_left hd_pos.le ht₁.2
        have ht2d_le : t₂ * (1 - d) ≤ 1 - d := mul_le_of_le_one_left (by linarith) ht₂.2
        have ht1d_eq : t₁ * d = d := by linarith
        have ht11 : t₁ = 1 := by
          have : (t₁ - 1) * d = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd_pos.ne')
        rw [ht11, hγ₁1]; rfl
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hγ₁0⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₂0⟩⟩
      · exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, hγ₁1⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ₂1⟩⟩
  exact ⟨γ₁, γ₂, hγ₁_cont, hγ₁_inj, hγ₁0, hγ₁1, hγ₂_cont, hγ₂_inj, hγ₂0, hγ₂1, hunion, hinter⟩

/-- Every `SimplePlanarLoop` has strictly positive horizontal span `x_min < x_max`, attained at
some `a, b ∈ L.trace`, and vertical bounds `y_min ≤ y_max`. -/
theorem SimplePlanarLoop.exists_bounding_box (L : SimplePlanarLoop) :
    ∃ (a b : Phase2) (y_min y_max : ℝ),
      a ∈ L.trace ∧ b ∈ L.trace ∧ a 0 < b 0 ∧ y_min ≤ y_max ∧
      ∀ p ∈ L.trace, p 0 ∈ Icc (a 0) (b 0) ∧ p 1 ∈ Icc y_min y_max := by
  have hcomp : IsCompact L.trace := isCompact_Icc.image_of_continuousOn L.continuous
  have hne : L.trace.Nonempty := ⟨L.curve 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h0_cont : Continuous (fun p : Phase2 => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1_cont : Continuous (fun p : Phase2 => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  obtain ⟨a, ha, ha_min⟩ := hcomp.exists_isMinOn hne h0_cont.continuousOn
  obtain ⟨b, hb, hb_max⟩ := hcomp.exists_isMaxOn hne h0_cont.continuousOn
  obtain ⟨p_lo, hp_lo, hlo_min⟩ := hcomp.exists_isMinOn hne h1_cont.continuousOn
  obtain ⟨p_hi, hp_hi, hhi_max⟩ := hcomp.exists_isMaxOn hne h1_cont.continuousOn
  have hab_lt : a 0 < b 0 := by
    have hle : a 0 ≤ b 0 := ha_min hb
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      -- If `p 0 = a 0` constantly on `L.trace`, then `g t = L.curve t 1` is continuous on `[0, 1]`,
      -- `g 0 = g 1`, and injective on `[0, 1)`, impossible by IVT!
      have hx_const : ∀ t ∈ Icc (0 : ℝ) 1, L.curve t 0 = a 0 := fun t ht =>
        le_antisymm ((hb_max ⟨t, ht, rfl⟩).trans heq.symm.le) (ha_min ⟨t, ht, rfl⟩)
      let g : ℝ → ℝ := fun t => L.curve t 1
      have hg_cont : ContinuousOn g (Icc 0 1) := h1_cont.comp_continuousOn L.continuous
      have hg_inj : InjOn g (Ico 0 1) := by
        intro t₁ ht₁ t₂ ht₂ hgeq
        refine L.injective_Ico ht₁ ht₂ ?_
        ext i; fin_cases i
        · show L.curve t₁ 0 = L.curve t₂ 0
          rw [hx_const t₁ ⟨ht₁.1, ht₁.2.le⟩, hx_const t₂ ⟨ht₂.1, ht₂.2.le⟩]
        · exact hgeq
      have hg01 : g 0 = g 1 := by simp only [g, L.closes]
      have hne_half : g 0 ≠ g (1 / 2) := fun h => by
        have := hg_inj ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ h
        norm_num at this
      let mid : ℝ := (g 0 + g (1 / 2)) / 2
      rcases lt_or_gt_of_ne hne_half with hlt' | hgt'
      · have h1 := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (hg_cont.mono (Icc_subset_Icc_right (by norm_num)))
        obtain ⟨t₁, ht₁, hgt₁⟩ := h1 (show mid ∈ Icc (g 0) (g (1 / 2)) by dsimp only [mid]; constructor <;> linarith)
        have h2 := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (hg_cont.mono (Icc_subset_Icc_left (by norm_num)))
        obtain ⟨t₂, ht₂, hgt₂⟩ := h2 (show mid ∈ Icc (g 1) (g (1 / 2)) by rw [← hg01]; dsimp only [mid]; constructor <;> linarith)
        have ht₁_lt : t₁ < 1 / 2 := lt_of_le_of_ne ht₁.2 (fun h => by rw [h] at hgt₁; dsimp only [mid] at hgt₁; linarith)
        have ht₂_gt : 1 / 2 < t₂ := lt_of_le_of_ne ht₂.1 (fun h => by rw [← h] at hgt₂; dsimp only [mid] at hgt₂; linarith)
        have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂.2 (fun h => by rw [h, ← hg01] at hgt₂; dsimp only [mid] at hgt₂; linarith)
        have := hg_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂_lt⟩ (hgt₁.trans hgt₂.symm)
        linarith
      · have h1 := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (hg_cont.mono (Icc_subset_Icc_right (by norm_num)))
        obtain ⟨t₁, ht₁, hgt₁⟩ := h1 (show mid ∈ Icc (g (1 / 2)) (g 0) by dsimp only [mid]; constructor <;> linarith)
        have h2 := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (hg_cont.mono (Icc_subset_Icc_left (by norm_num)))
        obtain ⟨t₂, ht₂, hgt₂⟩ := h2 (show mid ∈ Icc (g (1 / 2)) (g 1) by rw [← hg01]; dsimp only [mid]; constructor <;> linarith)
        have ht₁_lt : t₁ < 1 / 2 := lt_of_le_of_ne ht₁.2 (fun h => by rw [h] at hgt₁; dsimp only [mid] at hgt₁; linarith)
        have ht₂_gt : 1 / 2 < t₂ := lt_of_le_of_ne ht₂.1 (fun h => by rw [← h] at hgt₂; dsimp only [mid] at hgt₂; linarith)
        have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂.2 (fun h => by rw [h, ← hg01] at hgt₂; dsimp only [mid] at hgt₂; linarith)
        have := hg_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂_lt⟩ (hgt₁.trans hgt₂.symm)
        linarith
    · exact hlt
  exact ⟨a, b, p_lo 1, p_hi 1, ha, hb, hab_lt, hlo_min hp_hi,
    fun p hp => ⟨⟨ha_min hp, hb_max hp⟩, ⟨hlo_min hp, hhi_max hp⟩⟩⟩

/-! ## 2. Stub-rectangle arc separation (`R_+ \ A_ext = N ⊔ S`) -/

/-- Closed rectangle `[x₁, x₂] × [y₁, y₂]` in `Phase2`. -/
def rectSet (x₁ x₂ y₁ y₂ : ℝ) : Set Phase2 :=
  {p : Phase2 | p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂}

/-- Open rectangle `(x₁, x₂) × (y₁, y₂)` in `Phase2`. -/
def openRectSet (x₁ x₂ y₁ y₂ : ℝ) : Set Phase2 :=
  {p : Phase2 | p 0 ∈ Ioo x₁ x₂ ∧ p 1 ∈ Ioo y₁ y₂}

theorem convex_rectSet (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (rectSet x₁ x₂ y₁ y₂) := by
  intro p hp q hq a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · calc x₁ = a * x₁ + b * x₁ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * p 0 + b * q 0 := add_le_add (mul_le_mul_of_nonneg_left hp.1.1 ha) (mul_le_mul_of_nonneg_left hq.1.1 hb)
  · calc a * p 0 + b * q 0 ≤ a * x₂ + b * x₂ := add_le_add (mul_le_mul_of_nonneg_left hp.1.2 ha) (mul_le_mul_of_nonneg_left hq.1.2 hb)
      _ = x₂ := by rw [← add_mul, hab, one_mul]
  · calc y₁ = a * y₁ + b * y₁ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * p 1 + b * q 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
  · calc a * p 1 + b * q 1 ≤ a * y₂ + b * y₂ := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb)
      _ = y₂ := by rw [← add_mul, hab, one_mul]

theorem isClosed_rectSet (x₁ x₂ y₁ y₂ : ℝ) : IsClosed (rectSet x₁ x₂ y₁ y₂) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem isOpen_openRectSet (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (openRectSet x₁ x₂ y₁ y₂) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem isBounded_rectSet (x₁ x₂ y₁ y₂ : ℝ) : Bornology.IsBounded (rectSet x₁ x₂ y₁ y₂) := by
  let M : ℝ := max (max |x₁| |x₂|) (max |y₁| |y₂|)
  refine (isBounded_closedBall (x := (0 : Phase2)) (r := 2 * M + 1)).subset fun p hp => ?_
  rw [mem_closedBall, dist_zero_right]
  have h0 : |p 0| ≤ M := by
    have : |p 0| ≤ max |x₁| |x₂| := abs_le.mpr ⟨by linarith [neg_abs_le x₁, le_max_left |x₁| |x₂|, hp.1.1],
      by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hp.1.2]⟩
    exact this.trans (le_max_left _ _)
  have h1 : |p 1| ≤ M := by
    have : |p 1| ≤ max |y₁| |y₂| := abs_le.mpr ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|, hp.2.1],
      by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hp.2.2]⟩
    exact this.trans (le_max_right _ _)
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by simpa [sq] using norm_sq_coords p
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h0sq : (p 0) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h0]
  have h1sq : (p 1) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h1]
  nlinarith [norm_nonneg p]

/-- The exterior `(openRectSet x₁ x₂ y₁ y₂)ᶜ` of an open rectangle (`x₁ < x₂`, `y₁ < y₂`) is
connected and unbounded. -/
theorem isConnected_compl_openRectSet {x₁ x₂ y₁ y₂ : ℝ} (_hx : x₁ < x₂) (_hy : y₁ < y₂) :
    IsConnected (openRectSet x₁ x₂ y₁ y₂)ᶜ := by
  let c : Phase2 := WithLp.toLp 2 ![(x₁ + x₂) / 2, (y₁ + y₂) / 2]
  obtain ⟨R₀, hR₀⟩ := (isBounded_rectSet x₁ x₂ y₁ y₂).subset_closedBall (0 : Phase2)
  let R : ℝ := max R₀ 0 + 1
  have hball_sub : (closedBall (0 : Phase2) R)ᶜ ⊆ (openRectSet x₁ x₂ y₁ y₂)ᶜ := by
    intro p hp hpR
    have hp_rect : p ∈ rectSet x₁ x₂ y₁ y₂ := ⟨⟨hpR.1.1.le, hpR.1.2.le⟩, ⟨hpR.2.1.le, hpR.2.2.le⟩⟩
    have h1 : dist p 0 ≤ R₀ := hR₀ hp_rect
    rw [mem_compl_iff, mem_closedBall, not_le] at hp
    linarith [le_max_left R₀ 0]
  have hex_conn : IsConnected (closedBall (0 : Phase2) R)ᶜ := isConnected_compl_closedBall R
  obtain ⟨z₀, hz₀⟩ := hex_conn.nonempty
  refine ⟨⟨z₀, hball_sub hz₀⟩, ?_⟩
  -- Every `p ∈ (openRectSet x₁ x₂ y₁ y₂)ᶜ` joins by a coordinate-aligned ray in `(openRectSet)ᶜ` to `(closedBall 0 R)ᶜ`!
  have hjoin : ∀ p ∈ (openRectSet x₁ x₂ y₁ y₂)ᶜ,
      ∃ s : Set Phase2, IsConnected s ∧ s ⊆ (openRectSet x₁ x₂ y₁ y₂)ᶜ ∧ p ∈ s ∧
        (s ∩ (closedBall (0 : Phase2) R)ᶜ).Nonempty := by
    intro p hp
    have hcase : p 0 ≤ x₁ ∨ x₂ ≤ p 0 ∨ p 1 ≤ y₁ ∨ y₂ ≤ p 1 := by
      by_contra hnot
      push Not at hnot
      exact hp ⟨⟨hnot.1, hnot.2.1⟩, ⟨hnot.2.2.1, hnot.2.2.2⟩⟩
    have hray : ∀ (v : Phase2), v ≠ 0 →
        (∀ t : ℝ, 0 ≤ t → p + t • v ∈ (openRectSet x₁ x₂ y₁ y₂)ᶜ) →
        ∃ s : Set Phase2, IsConnected s ∧ s ⊆ (openRectSet x₁ x₂ y₁ y₂)ᶜ ∧ p ∈ s ∧
          (s ∩ (closedBall (0 : Phase2) R)ᶜ).Nonempty := by
      intro v hv_ne hv_stay
      let ray : Set Phase2 := (fun t : ℝ => p + t • v) '' Ici (0 : ℝ)
      have hray_conn : IsConnected ray :=
        isConnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hray_sub : ray ⊆ (openRectSet x₁ x₂ y₁ y₂)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩; exact hv_stay t ht
      have hp_ray : p ∈ ray := ⟨0, mem_Ici.mpr le_rfl, by simp⟩
      let t_big : ℝ := (R + ‖p‖ + 1) / ‖v‖
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have ht_big_nn : 0 ≤ t_big := by positivity
      have hbig_out : p + t_big • v ∈ (closedBall (0 : Phase2) R)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        have h1 : ‖t_big • v‖ = R + ‖p‖ + 1 := by
          rw [norm_smul, Real.norm_of_nonneg ht_big_nn]
          dsimp only [t_big]; field_simp
        have h2 : ‖t_big • v‖ - ‖p‖ ≤ ‖p + t_big • v‖ := by
          have := norm_sub_norm_le (t_big • v) (-p)
          simpa [sub_neg_eq_add, add_comm] using this
        linarith
      exact ⟨ray, hray_conn, hray_sub, hp_ray, ⟨p + t_big • v, ⟨t_big, ht_big_nn, rfl⟩, hbig_out⟩⟩
    rcases hcase with h | h | h | h
    · exact hray (mkP2 (-1) 0) (fun hz => by have := congrArg (fun q : Phase2 => q 0) hz; norm_num at this)
        (fun t ht hpR => by
          have h0 : (p + t • mkP2 (-1) 0) 0 = p 0 - t := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP2_zero]; ring
          linarith [hpR.1.1])
    · exact hray (mkP2 1 0) (fun hz => by have := congrArg (fun q : Phase2 => q 0) hz; norm_num at this)
        (fun t ht hpR => by
          have h0 : (p + t • mkP2 1 0) 0 = p 0 + t := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP2_zero]; ring
          linarith [hpR.1.2])
    · exact hray (mkP2 0 (-1)) (fun hz => by have := congrArg (fun q : Phase2 => q 1) hz; norm_num at this)
        (fun t ht hpR => by
          have h1 : (p + t • mkP2 0 (-1)) 1 = p 1 - t := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP2_one]; ring
          linarith [hpR.2.1])
    · exact hray (mkP2 0 1) (fun hz => by have := congrArg (fun q : Phase2 => q 1) hz; norm_num at this)
        (fun t ht hpR => by
          have h1 : (p + t • mkP2 0 1) 1 = p 1 + t := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP2_one]; ring
          linarith [hpR.2.2])
  -- Union of `(closedBall 0 R)ᶜ` and all rays equals `(openRectSet x₁ x₂ y₁ y₂)ᶜ`, hence is preconnected!
  have hunion : (openRectSet x₁ x₂ y₁ y₂)ᶜ =
      ⋃ p : ↥(openRectSet x₁ x₂ y₁ y₂)ᶜ, ((closedBall (0 : Phase2) R)ᶜ ∪ (hjoin p.1 p.2).choose) := by
    refine subset_antisymm ?_ ?_
    · intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, Or.inr (hjoin p hp).choose_spec.2.2.1⟩
    · refine iUnion_subset fun p => union_subset hball_sub (hjoin p.1 p.2).choose_spec.2.1
  rw [hunion]
  refine isPreconnected_iUnion ⟨z₀, mem_iInter.mpr fun _ => Or.inl hz₀⟩ ?_
  intro p
  obtain ⟨w, hw1, hw2⟩ := (hjoin p.1 p.2).choose_spec.2.2.2
  exact hex_conn.isPreconnected.union' ⟨w, hw2, hw1⟩ (hjoin p.1 p.2).choose_spec.1.isPreconnected

/-- **Stub-extended simple arc**: given a simple arc `γ : [0, 1] → [x_min, x_max] × [y_min, y_max]`
from `a` (`a 0 = x_min`) to `b` (`b 0 = x_max`) with `x_min < x_max`, extending by horizontal stubs
`e_a = [x_min - 1, x_min] × {a 1}` and `e_b = [x_max, x_max + 1] × {b 1}` yields a simple arc in
`R_+ = [x_min - 1, x_max + 1] × [y_min - 1, y_max + 1]` meeting `∂ R_+` solely at `a'` and `b'`,
whose complement in `R_+` has **exactly two** connected components `N` (north) and `S` (south). -/
theorem stubArc_rectangle_split {x_min x_max y_min y_max : ℝ}
    (hx : x_min < x_max) (hy : y_min ≤ y_max)
    {a b : Phase2} (ha0 : a 0 = x_min) (hb0 : b 0 = x_max)
    (ha1 : a 1 ∈ Icc y_min y_max) (hb1 : b 1 ∈ Icc y_min y_max)
    {γ : ℝ → Phase2} (hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_inj : InjOn γ (Icc (0 : ℝ) 1))
    (hγ_box : ∀ t ∈ Icc (0 : ℝ) 1, γ t 0 ∈ Icc x_min x_max ∧ γ t 1 ∈ Icc y_min y_max)
    (hγ0 : γ 0 = a) (hγ1 : γ 1 = b) :
    let R : Set Phase2 := rectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1)
    let e_a : Set Phase2 := {p : Phase2 | p 0 ∈ Icc (x_min - 1) x_min ∧ p 1 = a 1}
    let e_b : Set Phase2 := {p : Phase2 | p 0 ∈ Icc x_max (x_max + 1) ∧ p 1 = b 1}
    let A_ext : Set Phase2 := e_a ∪ (γ '' Icc (0 : ℝ) 1) ∪ e_b
    let x₀ : ℝ := (x_min + x_max) / 2
    let p_N : Phase2 := mkP2 x₀ (y_max + 1)
    let p_S : Phase2 := mkP2 x₀ (y_min - 1)
    let N : Set Phase2 := connectedComponentIn (R \ A_ext) p_N
    let S : Set Phase2 := connectedComponentIn (R \ A_ext) p_S
    (∃ W : Set Phase2, IsOpen W ∧ N = R ∩ W) ∧
    (∃ W : Set Phase2, IsOpen W ∧ S = R ∩ W) ∧
    IsConnected N ∧ IsConnected S ∧
    Disjoint N S ∧
    N ∪ S = R \ A_ext ∧
    (∀ p ∈ R, p 1 = y_max + 1 → p ∈ N) ∧
    (∀ p ∈ R, p 1 = y_min - 1 → p ∈ S) ∧
    (∀ p ∈ R, p 0 = x_min - 1 → a 1 < p 1 → p ∈ N) ∧
    (∀ p ∈ R, p 0 = x_min - 1 → p 1 < a 1 → p ∈ S) ∧
    (∀ p ∈ R, p 0 = x_max + 1 → b 1 < p 1 → p ∈ N) ∧
    (∀ p ∈ R, p 0 = x_max + 1 → p 1 < b 1 → p ∈ S) := by
  intro R e_a e_b A_ext x₀ p_N p_S N S
  -- Parameterize `A_ext` as a simple arc `η : [0, 1] → R` in 3 pieces: `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`.
  let η : ℝ → Phase2 := fun t =>
    if t ≤ 1 / 3 then mkP2 ((x_min - 1) + 3 * t) (a 1)
    else if t ≤ 2 / 3 then γ (3 * t - 1)
    else mkP2 (x_max + (3 * t - 2)) (b 1)
  have hη_cont : ContinuousOn η (Icc 0 1) := by
    let f1 : ℝ → Phase2 := fun t => mkP2 ((x_min - 1) + 3 * t) (a 1)
    let f2 : ℝ → Phase2 := fun t => γ (3 * t - 1)
    let f3 : ℝ → Phase2 := fun t => mkP2 (x_max + (3 * t - 2)) (b 1)
    have hf1 : ContinuousOn f1 (Icc 0 (1 / 3)) :=
      (continuous_mkP2 (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).continuousOn
    have hf2 : ContinuousOn f2 (Icc (1 / 3) (2 / 3)) :=
      hγ_cont.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hf3 : ContinuousOn f3 (Icc (2 / 3) 1) :=
      (continuous_mkP2 (continuous_const.add ((continuous_const.mul continuous_id).sub continuous_const)) continuous_const).continuousOn
    have hη1 : ContinuousOn η (Icc 0 (1 / 3)) := hf1.congr fun t ht => ite_eq_left ht.2
    have hη2 : ContinuousOn η (Icc (1 / 3) (2 / 3)) := hf2.congr fun t ht => by
      dsimp only [η, f2]
      by_cases h1 : t ≤ 1 / 3
      · have heq : t = 1 / 3 := le_antisymm h1 ht.1
        subst heq
        simp only [ite_eq_left le_rfl]
        have hzero : 3 * (1 / 3 : ℝ) - 1 = 0 := by norm_num
        rw [hzero, hγ0]
        exact eq_of_coords (by simp only [mkP2_zero, ha0]; ring) (by simp only [mkP2_one])
      · rw [ite_eq_right h1, ite_eq_left ht.2]
    have hη3 : ContinuousOn η (Icc (2 / 3) 1) := hf3.congr fun t ht => by
      dsimp only [η, f3]
      have hnot1 : ¬ t ≤ 1 / 3 := by linarith [ht.1]
      rw [ite_eq_right hnot1]
      by_cases h2 : t ≤ 2 / 3
      · have heq : t = 2 / 3 := le_antisymm h2 ht.1
        subst heq
        simp only [ite_eq_left le_rfl]
        have hone : 3 * (2 / 3 : ℝ) - 1 = 1 := by norm_num
        rw [hone, hγ1]
        exact eq_of_coords (by simp only [mkP2_zero, hb0]; ring) (by simp only [mkP2_one])
      · rw [ite_eq_right h2]
    have h12 : ContinuousOn η (Icc 0 (2 / 3)) := by
      have hu : Icc (0 : ℝ) (2 / 3) = Icc 0 (1 / 3) ∪ Icc (1 / 3) (2 / 3) :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [hu]; exact hη1.union_of_isClosed hη2 isClosed_Icc isClosed_Icc
    have hu2 : Icc (0 : ℝ) 1 = Icc 0 (2 / 3) ∪ Icc (2 / 3) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu2]; exact h12.union_of_isClosed hη3 isClosed_Icc isClosed_Icc
  have hη_inj : InjOn η (Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hcoord0 : η t₁ 0 = η t₂ 0 := congrArg (fun p : Phase2 => p 0) heq
    dsimp only [η] at heq hcoord0
    split_ifs at heq hcoord0 with h1 h2 h3 h4 h5 h6
    · simp only [mkP2_zero] at hcoord0; linarith
    · simp only [mkP2_zero] at hcoord0
      have ht2_mem : 3 * t₂ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hge : x_min ≤ γ (3 * t₂ - 1) 0 := (hγ_box _ ht2_mem).1.1
      have ht1_eq : t₁ = 1 / 3 := by linarith
      have hga : γ (3 * t₂ - 1) = a := by
        rw [← heq, ht1_eq]
        exact eq_of_coords (by simp only [mkP2_zero, ha0]; ring) (by simp only [mkP2_one])
      have ht2_zero : 3 * t₂ - 1 = 0 := hγ_inj ht2_mem ⟨le_rfl, zero_le_one⟩ (hga.trans hγ0.symm)
      linarith
    · simp only [mkP2_zero] at hcoord0; linarith
    · simp only [mkP2_zero] at hcoord0
      have ht1_mem : 3 * t₁ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hge : x_min ≤ γ (3 * t₁ - 1) 0 := (hγ_box _ ht1_mem).1.1
      have ht2_eq : t₂ = 1 / 3 := by linarith
      have hga : γ (3 * t₁ - 1) = a := by
        rw [heq, ht2_eq]
        exact eq_of_coords (by simp only [mkP2_zero, ha0]; ring) (by simp only [mkP2_one])
      have ht1_zero : 3 * t₁ - 1 = 0 := hγ_inj ht1_mem ⟨le_rfl, zero_le_one⟩ (hga.trans hγ0.symm)
      linarith
    · have ht1_mem : 3 * t₁ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ht2_mem : 3 * t₂ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have := hγ_inj ht1_mem ht2_mem heq
      linarith
    · simp only [mkP2_zero] at hcoord0
      have ht1_mem : 3 * t₁ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hle : γ (3 * t₁ - 1) 0 ≤ x_max := (hγ_box _ ht1_mem).1.2
      linarith
    · simp only [mkP2_zero] at hcoord0; linarith
    · simp only [mkP2_zero] at hcoord0
      have ht2_mem : 3 * t₂ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hle : γ (3 * t₂ - 1) 0 ≤ x_max := (hγ_box _ ht2_mem).1.2
      linarith
    · simp only [mkP2_zero] at hcoord0; linarith
  have hη_image : η '' Icc (0 : ℝ) 1 = A_ext := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only [η]; split_ifs with h1 h2
      · left; left; exact ⟨⟨by simp only [mkP2_zero]; linarith [ht.1], by simp only [mkP2_zero]; linarith⟩, rfl⟩
      · left; right; exact ⟨3 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
      · right; exact ⟨⟨by simp only [mkP2_zero]; linarith, by simp only [mkP2_zero]; linarith [ht.2]⟩, rfl⟩
    · rintro p ((⟨hx_ea, hy_ea⟩ | ⟨s, hs, rfl⟩) | ⟨hx_eb, hy_eb⟩)
      · refine ⟨(p 0 - (x_min - 1)) / 3, ⟨by linarith [hx_ea.1], by linarith [hx_ea.2]⟩, ?_⟩
        dsimp only [η]
        rw [ite_eq_left (by linarith [hx_ea.2])]
        exact eq_of_coords (by simp only [mkP2_zero]; ring) (by simp only [mkP2_one]; exact hy_ea.symm)
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
          dsimp only [η]; rw [ite_eq_left le_rfl, hγ0]
          exact eq_of_coords (by simp only [mkP2_zero, ha0]; ring) (by simp only [mkP2_one])
        · refine ⟨(s + 1) / 3, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
          dsimp only [η]
          rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hs.2])]
          congr 1; ring
      · rcases eq_or_lt_of_le hx_eb.1 with heq | hlt
        · refine ⟨2 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
          dsimp only [η]
          rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]
          have : 3 * (2 / 3 : ℝ) - 1 = 1 := by norm_num
          rw [this, hγ1]
          exact eq_of_coords (by rw [hb0, heq]) hy_eb.symm
        · refine ⟨(p 0 - x_max + 2) / 3, ⟨by linarith, by linarith [hx_eb.2]⟩, ?_⟩
          dsimp only [η]
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
          exact eq_of_coords (by simp only [mkP2_zero]; ring) (by simp only [mkP2_one]; exact hy_eb.symm)
  have hA_comp : IsCompact A_ext := by
    rw [← hη_image]; exact isCompact_Icc.image_of_continuousOn hη_cont
  have hA_sub_R : A_ext ⊆ R := by
    rintro p ((⟨hx_ea, hy_ea⟩ | ⟨s, hs, rfl⟩) | ⟨hx_eb, hy_eb⟩)
    · exact ⟨⟨hx_ea.1, by linarith [hx_ea.2]⟩, ⟨by linarith [ha1.1], by linarith [ha1.2]⟩⟩
    · exact ⟨⟨by linarith [(hγ_box s hs).1.1], by linarith [(hγ_box s hs).1.2]⟩,
             ⟨by linarith [(hγ_box s hs).2.1], by linarith [(hγ_box s hs).2.2]⟩⟩
    · exact ⟨⟨by linarith [hx_eb.1], hx_eb.2⟩, ⟨by linarith [hb1.1], by linarith [hb1.2]⟩⟩
  have hA_y : ∀ p ∈ A_ext, p 1 ∈ Icc y_min y_max := by
    rintro p ((⟨_, hy_ea⟩ | ⟨s, hs, rfl⟩) | ⟨_, hy_eb⟩)
    · rw [hy_ea]; exact ha1
    · exact (hγ_box s hs).2
    · rw [hy_eb]; exact hb1
  have hpN_0 : p_N 0 = x₀ := rfl
  have hpN_1 : p_N 1 = y_max + 1 := rfl
  have hpS_0 : p_S 0 = x₀ := rfl
  have hpS_1 : p_S 1 = y_min - 1 := rfl
  have hpN_mem : p_N ∈ R \ A_ext := by
    refine ⟨⟨⟨by rw [hpN_0]; dsimp only [x₀]; linarith, by rw [hpN_0]; dsimp only [x₀]; linarith⟩,
             ⟨by rw [hpN_1]; linarith, by rw [hpN_1]⟩⟩, fun hp => ?_⟩
    have := (hA_y p_N hp).2; rw [hpN_1] at this; linarith
  have hpS_mem : p_S ∈ R \ A_ext := by
    refine ⟨⟨⟨by rw [hpS_0]; dsimp only [x₀]; linarith, by rw [hpS_0]; dsimp only [x₀]; linarith⟩,
             ⟨by rw [hpS_1], by rw [hpS_1]; linarith⟩⟩, fun hp => ?_⟩
    have := (hA_y p_S hp).1; rw [hpS_1] at this; linarith
  have hRA_relOpen : ∃ W : Set Phase2, IsOpen W ∧ R \ A_ext = R ∩ W :=
    ⟨A_extᶜ, hA_comp.isClosed.isOpen_compl, rfl⟩
  have hN_relOpen := isOpen_in_convex_connectedComponentIn (convex_rectSet _ _ _ _) hRA_relOpen p_N
  have hS_relOpen := isOpen_in_convex_connectedComponentIn (convex_rectSet _ _ _ _) hRA_relOpen p_S
  have hN_conn : IsConnected N := isConnected_connectedComponentIn_iff.mpr hpN_mem
  have hS_conn : IsConnected S := isConnected_connectedComponentIn_iff.mpr hpS_mem
  -- Boundary containment: top/upper walls ⊆ `N`, bottom/lower walls ⊆ `S`.
  have htop_sub : ∀ p ∈ R, p 1 = y_max + 1 → p ∈ N := by
    intro p hpR hp1
    have hseg_sub : (fun t : ℝ => (1 - t) • p_N + t • p) '' Icc (0 : ℝ) 1 ⊆ R \ A_ext := by
      rintro _ ⟨t, ht, rfl⟩
      have hmemR := (convex_rectSet _ _ _ _) hpN_mem.1 hpR (sub_nonneg.mpr ht.2) ht.1 (by ring)
      refine ⟨hmemR, fun hA => ?_⟩
      have h1 := (hA_y _ hA).2
      have hy_eq : ((1 - t) • p_N + t • p) 1 = y_max + 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpN_1, hp1]; ring
      linarith
    exact (isPreconnected_seg p_N p).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hbot_sub : ∀ p ∈ R, p 1 = y_min - 1 → p ∈ S := by
    intro p hpR hp1
    have hseg_sub : (fun t : ℝ => (1 - t) • p_S + t • p) '' Icc (0 : ℝ) 1 ⊆ R \ A_ext := by
      rintro _ ⟨t, ht, rfl⟩
      have hmemR := (convex_rectSet _ _ _ _) hpS_mem.1 hpR (sub_nonneg.mpr ht.2) ht.1 (by ring)
      refine ⟨hmemR, fun hA => ?_⟩
      have h1 := (hA_y _ hA).1
      have hy_eq : ((1 - t) • p_S + t • p) 1 = y_min - 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpS_1, hp1]; ring
      linarith
    exact (isPreconnected_seg p_S p).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  -- Left and right walls above/below `a 1`, `b 1`: straight vertical segments to corners!
  have hA_left : ∀ p ∈ A_ext, p 0 = x_min - 1 → p 1 = a 1 := by
    rintro p ((⟨_, hy_ea⟩ | ⟨s, hs, rfl⟩) | ⟨hx_eb, _⟩) hp0
    · exact hy_ea
    · linarith [(hγ_box s hs).1.1]
    · linarith [hx_eb.1]
  have hA_right : ∀ p ∈ A_ext, p 0 = x_max + 1 → p 1 = b 1 := by
    rintro p ((⟨hx_ea, _⟩ | ⟨s, hs, rfl⟩) | ⟨_, hy_eb⟩) hp0
    · linarith [hx_ea.2]
    · linarith [(hγ_box s hs).1.2]
    · exact hy_eb
  have hwall : ∀ (p q_c : Phase2) (C_comp : Set Phase2),
      C_comp = connectedComponentIn (R \ A_ext) q_c → q_c ∈ C_comp →
      p ∈ R → q_c ∈ R →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q_c + t • p ∉ A_ext) → p ∈ C_comp := by
    intro p q_c C_comp hC hqc hpR hqcR havoid
    have hseg_sub : (fun t : ℝ => (1 - t) • q_c + t • p) '' Icc (0 : ℝ) 1 ⊆ R \ A_ext := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(convex_rectSet _ _ _ _) hqcR hpR (sub_nonneg.mpr ht.2) ht.1 (by ring), havoid t ht⟩
    rw [hC]
    exact (isPreconnected_seg q_c p).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hLU : ∀ p ∈ R, p 0 = x_min - 1 → a 1 < p 1 → p ∈ N := by
    intro p hpR hp0 hgt
    let c : Phase2 := mkP2 (x_min - 1) (y_max + 1)
    have hcR : c ∈ R := ⟨⟨le_rfl, by simp only [c, mkP2_zero]; linarith⟩, ⟨by simp only [c, mkP2_one]; linarith, le_rfl⟩⟩
    have hcN : c ∈ N := htop_sub c hcR rfl
    exact hwall p c N (connectedComponentIn_eq hcN) hcN hpR hcR fun t ht hA => by
      have hx0 : ((1 - t) • c + t • p) 0 = x_min - 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_zero, hp0]; ring
      have hy1 := hA_left _ hA hx0
      have hy_val : ((1 - t) • c + t • p) 1 = (1 - t) * (y_max + 1) + t * p 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_one]
      rw [hy_val] at hy1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, ha1.2, hgt]
  have hLL : ∀ p ∈ R, p 0 = x_min - 1 → p 1 < a 1 → p ∈ S := by
    intro p hpR hp0 hlt
    let c : Phase2 := mkP2 (x_min - 1) (y_min - 1)
    have hcR : c ∈ R := ⟨⟨le_rfl, by simp only [c, mkP2_zero]; linarith⟩, ⟨le_rfl, by simp only [c, mkP2_one]; linarith⟩⟩
    have hcS : c ∈ S := hbot_sub c hcR rfl
    exact hwall p c S (connectedComponentIn_eq hcS) hcS hpR hcR fun t ht hA => by
      have hx0 : ((1 - t) • c + t • p) 0 = x_min - 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_zero, hp0]; ring
      have hy1 := hA_left _ hA hx0
      have hy_val : ((1 - t) • c + t • p) 1 = (1 - t) * (y_min - 1) + t * p 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_one]
      rw [hy_val] at hy1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, ha1.1, hlt]
  have hRU : ∀ p ∈ R, p 0 = x_max + 1 → b 1 < p 1 → p ∈ N := by
    intro p hpR hp0 hgt
    let c : Phase2 := mkP2 (x_max + 1) (y_max + 1)
    have hcR : c ∈ R := ⟨⟨by simp only [c, mkP2_zero]; linarith, le_rfl⟩, ⟨by simp only [c, mkP2_one]; linarith, le_rfl⟩⟩
    have hcN : c ∈ N := htop_sub c hcR rfl
    exact hwall p c N (connectedComponentIn_eq hcN) hcN hpR hcR fun t ht hA => by
      have hx0 : ((1 - t) • c + t • p) 0 = x_max + 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_zero, hp0]; ring
      have hy1 := hA_right _ hA hx0
      have hy_val : ((1 - t) • c + t • p) 1 = (1 - t) * (y_max + 1) + t * p 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_one]
      rw [hy_val] at hy1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, hb1.2, hgt]
  have hRL : ∀ p ∈ R, p 0 = x_max + 1 → p 1 < b 1 → p ∈ S := by
    intro p hpR hp0 hlt
    let c : Phase2 := mkP2 (x_max + 1) (y_min - 1)
    have hcR : c ∈ R := ⟨⟨by simp only [c, mkP2_zero]; linarith, le_rfl⟩, ⟨le_rfl, by simp only [c, mkP2_one]; linarith⟩⟩
    have hcS : c ∈ S := hbot_sub c hcR rfl
    exact hwall p c S (connectedComponentIn_eq hcS) hcS hpR hcR fun t ht hA => by
      have hx0 : ((1 - t) • c + t • p) 0 = x_max + 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_zero, hp0]; ring
      have hy1 := hA_right _ hA hx0
      have hy_val : ((1 - t) • c + t • p) 1 = (1 - t) * (y_min - 1) + t * p 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkP2_one]
      rw [hy_val] at hy1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, hb1.1, hlt]
  -- Disjointness `Disjoint N S` via `rectangle_crossing`!
  have hdisj : Disjoint N S := by
    rw [Set.disjoint_left]
    intro z hzN hzS
    have hNS : N = S := (connectedComponentIn_eq hzN).trans (connectedComponentIn_eq hzS).symm
    have hpS_in_N : p_S ∈ N := hNS ▸ mem_connectedComponentIn hpS_mem
    have hpath := isPathConnected_of_isConnected_relOpen_convex (convex_rectSet _ _ _ _) hN_conn hN_relOpen
    obtain ⟨v, hv_mem⟩ := hpath.joinedIn p_S hpS_in_N p_N (mem_connectedComponentIn hpN_mem)
    let v_ext : ℝ → Phase2 := fun t => v (Set.projIcc 0 1 zero_le_one t)
    have hv_cont : ContinuousOn v_ext (Icc 0 1) := (v.continuous.comp continuous_projIcc).continuousOn
    have hv_rect : ∀ t ∈ Icc (0 : ℝ) 1, v_ext t 0 ∈ Icc (x_min - 1) (x_max + 1) ∧
        v_ext t 1 ∈ Icc (y_min - 1) (y_max + 1) := fun t _ =>
      (connectedComponentIn_subset (R \ A_ext) p_N (hv_mem (Set.projIcc 0 1 zero_le_one t))).1
    have hη_rect : ∀ s ∈ Icc (0 : ℝ) 1, η s 0 ∈ Icc (x_min - 1) (x_max + 1) ∧
        η s 1 ∈ Icc (y_min - 1) (y_max + 1) := fun s hs => hA_sub_R (hη_image ▸ ⟨s, hs, rfl⟩)
    have hη0_val : η 0 0 = x_min - 1 := by simp [η]
    have hη1_val : η 1 0 = x_max + 1 := by
      dsimp only [η]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      simp only [mkP2_zero]; ring
    have hv0_val : v_ext 0 1 = y_min - 1 := by
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp [Set.projIcc])
      dsimp only [v_ext]; rw [h0, v.source]; exact hpS_1
    have hv1_val : v_ext 1 1 = y_max + 1 := by
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp [Set.projIcc])
      dsimp only [v_ext]; rw [h1, v.target]; exact hpN_1
    obtain ⟨s, hs, t, ht, heq⟩ :=
      rectangle_crossing hη_cont hv_cont hη_rect hv_rect hη0_val hη1_val hv0_val hv1_val
    have hv_notA : v_ext t ∉ A_ext :=
      (connectedComponentIn_subset (R \ A_ext) p_N (hv_mem (Set.projIcc 0 1 zero_le_one t))).2
    exact hv_notA (heq ▸ hη_image ▸ ⟨s, hs, rfl⟩)
  -- Exhaustiveness `N ∪ S = R \ A_ext` via `arc_non_separation`!
  have hunion : N ∪ S = R \ A_ext := by
    refine subset_antisymm (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) ?_
    intro p hp
    by_contra hnot
    let V : Set Phase2 := connectedComponentIn (R \ A_ext) p
    have hV_relOpen := isOpen_in_convex_connectedComponentIn (convex_rectSet _ _ _ _) hRA_relOpen p
    have hV_sub_openRect : V ⊆ openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1) := by
      intro q hqV
      have hqRA : q ∈ R \ A_ext := connectedComponentIn_subset (R \ A_ext) p hqV
      have hqR : q ∈ R := hqRA.1
      have hqnotA : q ∉ A_ext := hqRA.2
      have hnotN : q ∉ N := fun hqN => hnot (Or.inl (by
        have hVN : V = N := (connectedComponentIn_eq hqV).trans (connectedComponentIn_eq hqN).symm
        exact hVN ▸ mem_connectedComponentIn hp))
      have hnotS : q ∉ S := fun hqS => hnot (Or.inr (by
        have hVS : V = S := (connectedComponentIn_eq hqV).trans (connectedComponentIn_eq hqS).symm
        exact hVS ▸ mem_connectedComponentIn hp))
      refine ⟨⟨lt_of_le_of_ne hqR.1.1 fun heq => ?_, lt_of_le_of_ne hqR.1.2 fun heq => ?_⟩,
              ⟨lt_of_le_of_ne hqR.2.1 fun heq => ?_, lt_of_le_of_ne hqR.2.2 fun heq => ?_⟩⟩
      · rcases lt_trichotomy (q 1) (a 1) with hlt | hq1 | hgt
        · exact hnotS (hLL q hqR heq.symm hlt)
        · exact hqnotA (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, hq1⟩))
        · exact hnotN (hLU q hqR heq.symm hgt)
      · rcases lt_trichotomy (q 1) (b 1) with hlt | hq1 | hgt
        · exact hnotS (hRL q hqR heq hlt)
        · exact hqnotA (Or.inr ⟨⟨by linarith, by linarith⟩, hq1⟩)
        · exact hnotN (hRU q hqR heq hgt)
      · exact hnotS (hbot_sub q hqR heq.symm)
      · exact hnotN (htop_sub q hqR heq)
    -- Hence `V` is open in `Phase2`, bounded, nonempty, and `frontier V ⊆ A_ext`, contradicting `arc_non_separation`!
    obtain ⟨WV, hWV_open, hV_eq⟩ := hV_relOpen
    have hV_open : IsOpen V := by
      have hV_eq' : V = openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1) ∩ WV := by
        refine subset_antisymm (fun x hx => ?_) (fun x hx => ?_)
        · have hxRW : x ∈ R ∩ WV := by change x ∈ connectedComponentIn (R \ A_ext) p at hx; rw [hV_eq] at hx; exact hx
          exact ⟨hV_sub_openRect hx, hxRW.2⟩
        · change x ∈ connectedComponentIn (R \ A_ext) p
          rw [hV_eq]
          exact ⟨⟨⟨hx.1.1.1.le, hx.1.1.2.le⟩, ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩, hx.2⟩
      rw [hV_eq']; exact (isOpen_openRectSet _ _ _ _).inter hWV_open
    have hV_front : frontier V ⊆ A_ext := by
      intro x hx
      rw [hV_open.frontier_eq] at hx
      have hxR : x ∈ R := (isClosed_rectSet _ _ _ _).closure_subset_iff.mpr
        ((connectedComponentIn_subset (R \ A_ext) p).trans Set.sdiff_subset) hx.1
      by_contra hxnotA
      have hVx : V = connectedComponentIn (R \ A_ext) x := by
        have hxRA : x ∈ R \ A_ext := ⟨hxR, hxnotA⟩
        obtain ⟨Wx, hWx_open, hVx_eq⟩ :=
          isOpen_in_convex_connectedComponentIn (convex_rectSet _ _ _ _) hRA_relOpen x
        have hxWx : x ∈ Wx := (hVx_eq ▸ mem_connectedComponentIn hxRA).2
        obtain ⟨y, hyWx, hyV⟩ := _root_.mem_closure_iff.mp hx.1 Wx hWx_open hxWx
        have hyR : y ∈ R := (connectedComponentIn_subset (R \ A_ext) p hyV).1
        have hyVx : y ∈ connectedComponentIn (R \ A_ext) x := hVx_eq ▸ ⟨hyR, hyWx⟩
        exact (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyVx).symm
      exact hx.2 (hVx ▸ mem_connectedComponentIn ⟨hxR, hxnotA⟩)
    have hA_conn : IsConnected A_extᶜ := hη_image ▸ arc_non_separation hη_cont hη_inj
    have hV_sub_Ac : V ⊆ A_extᶜ := fun x hx => (connectedComponentIn_subset (R \ A_ext) p hx).2
    have hAc_eq : A_extᶜ = V := eq_of_open_preconnected_frontier_disjoint
      hA_conn.isPreconnected hA_comp.isClosed.isOpen_compl hV_open ⟨p, mem_connectedComponentIn hp⟩
      hV_sub_Ac (disjoint_compl_left.mono_right hV_front)
    have hpN_in_V : p_N ∈ V := hAc_eq ▸ hpN_mem.2
    have hVN : V = N := connectedComponentIn_eq hpN_in_V
    exact hnot (Or.inl (hVN ▸ mem_connectedComponentIn hp))
  exact ⟨hN_relOpen, hS_relOpen, hN_conn, hS_conn, hdisj, hunion, htop_sub, hbot_sub, hLU, hLL, hRU, hRL⟩

/-! ## 3. Link 4: Existence of bounded open interior `D` and connected unbounded exterior `E` -/

set_option maxHeartbeats 800000 in
private theorem exists_bounded_exterior_of_ordered_arcs (L : SimplePlanarLoop)
    {a b : Phase2} {y_min y_max : ℝ}
    (ha : a ∈ L.trace) (hb : b ∈ L.trace) (hab_lt : a 0 < b 0) (hy_le : y_min ≤ y_max)
    (hbox : ∀ p ∈ L.trace, p 0 ∈ Icc (a 0) (b 0) ∧ p 1 ∈ Icc y_min y_max)
    {α₁ α₂ : ℝ → Phase2}
    (hα₁_cont : ContinuousOn α₁ (Icc (0 : ℝ) 1)) (hα₁_inj : InjOn α₁ (Icc (0 : ℝ) 1))
    (hα₁0 : α₁ 0 = a) (hα₁1 : α₁ 1 = b)
    (hα₁_box : ∀ t ∈ Icc (0 : ℝ) 1, α₁ t 0 ∈ Icc (a 0) (b 0) ∧ α₁ t 1 ∈ Icc y_min y_max)
    (hα₂_cont : ContinuousOn α₂ (Icc (0 : ℝ) 1)) (hα₂_inj : InjOn α₂ (Icc (0 : ℝ) 1))
    (hα₂0 : α₂ 0 = a) (hα₂1 : α₂ 1 = b)
    (hα₂_box : ∀ t ∈ Icc (0 : ℝ) 1, α₂ t 0 ∈ Icc (a 0) (b 0) ∧ α₂ t 1 ∈ Icc y_min y_max)
    (hα_un : (α₁ '' Icc (0 : ℝ) 1) ∪ (α₂ '' Icc (0 : ℝ) 1) = L.trace)
    (hJ2_S1 : α₂ '' Ioo (0 : ℝ) 1 ⊆
      connectedComponentIn (rectSet (a 0 - 1) (b 0 + 1) (y_min - 1) (y_max + 1) \
        ({p : Phase2 | p 0 ∈ Icc (a 0 - 1) (a 0) ∧ p 1 = a 1} ∪ (α₁ '' Icc 0 1) ∪
          {p : Phase2 | p 0 ∈ Icc (b 0) (b 0 + 1) ∧ p 1 = b 1}))
        (mkP2 ((a 0 + b 0) / 2) (y_min - 1)))
    (hJ1_N2 : α₁ '' Ioo (0 : ℝ) 1 ⊆
      connectedComponentIn (rectSet (a 0 - 1) (b 0 + 1) (y_min - 1) (y_max + 1) \
        ({p : Phase2 | p 0 ∈ Icc (a 0 - 1) (a 0) ∧ p 1 = a 1} ∪ (α₂ '' Icc 0 1) ∪
          {p : Phase2 | p 0 ∈ Icc (b 0) (b 0 + 1) ∧ p 1 = b 1}))
        (mkP2 ((a 0 + b 0) / 2) (y_max + 1))) :
    ∃ (D E : Set Phase2),
      IsOpen D ∧ IsOpen E ∧ D.Nonempty ∧ E.Nonempty ∧
      Bornology.IsBounded D ∧ ¬ Bornology.IsBounded E ∧ IsConnected E ∧
      Disjoint D L.trace ∧ Disjoint E L.trace ∧ Disjoint D E ∧
      D ∪ L.trace ∪ E = Set.univ := by
  let x_min : ℝ := a 0
  let x_max : ℝ := b 0
  let R : Set Phase2 := rectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1)
  let e_a : Set Phase2 := {p : Phase2 | p 0 ∈ Icc (x_min - 1) x_min ∧ p 1 = a 1}
  let e_b : Set Phase2 := {p : Phase2 | p 0 ∈ Icc x_max (x_max + 1) ∧ p 1 = b 1}
  let x₀ : ℝ := (x_min + x_max) / 2
  let p_N : Phase2 := mkP2 x₀ (y_max + 1)
  let p_S : Phase2 := mkP2 x₀ (y_min - 1)
  have ha1 : a 1 ∈ Icc y_min y_max := (hbox a ha).2
  have hb1 : b 1 ∈ Icc y_min y_max := (hbox b hb).2
  have hpN_R : p_N ∈ R := ⟨⟨by simp only [p_N, mkP2_zero, x₀]; linarith, by simp only [p_N, mkP2_zero, x₀]; linarith⟩,
    ⟨by simp only [p_N, mkP2_one]; linarith, by simp only [p_N, mkP2_one]; linarith⟩⟩
  have hpS_R : p_S ∈ R := ⟨⟨by simp only [p_S, mkP2_zero, x₀]; linarith, by simp only [p_S, mkP2_zero, x₀]; linarith⟩,
    ⟨by simp only [p_S, mkP2_one]; linarith, by simp only [p_S, mkP2_one]; linarith⟩⟩
  let B₁ : Set Phase2 := e_a ∪ (α₁ '' Icc (0 : ℝ) 1) ∪ e_b
  let B₂ : Set Phase2 := e_a ∪ (α₂ '' Icc (0 : ℝ) 1) ∪ e_b
  let N₁ := connectedComponentIn (R \ B₁) p_N
  let S₁ := connectedComponentIn (R \ B₁) p_S
  let N₂ := connectedComponentIn (R \ B₂) p_N
  let S₂ := connectedComponentIn (R \ B₂) p_S
  obtain ⟨hN₁_ro, hS₁_ro, hN₁_conn, hS₁_conn, hNS₁_disj, hNS₁_un, htop1, hbot1, hLU1, hLL1, hRU1, hRL1⟩ :=
    stubArc_rectangle_split hab_lt hy_le rfl rfl ha1 hb1 hα₁_cont hα₁_inj hα₁_box hα₁0 hα₁1
  obtain ⟨hN₂_ro, hS₂_ro, hN₂_conn, hS₂_conn, hNS₂_disj, hNS₂_un, htop2, hbot2, hLU2, hLL2, hRU2, hRL2⟩ :=
    stubArc_rectangle_split hab_lt hy_le rfl rfl ha1 hb1 hα₂_cont hα₂_inj hα₂_box hα₂0 hα₂1
  have hN₁_sub_N₂ : N₁ ⊆ N₂ := by
    have hN₁_avoid : N₁ ⊆ R \ B₂ := by
      intro x hxN₁
      have hx1 := connectedComponentIn_subset (R \ B₁) p_N hxN₁
      refine ⟨hx1.1, fun hxB₂ => ?_⟩
      rcases hxB₂ with (hx_ea | ⟨t, ht, rfl⟩) | hx_eb
      · exact hx1.2 (Or.inl (Or.inl hx_ea))
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact hx1.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hα₁0, hα₂0]⟩))
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact hx1.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hα₁1, hα₂1]⟩))
          · exact Set.disjoint_left.mp hNS₁_disj hxN₁ (hJ2_S1 ⟨t, ⟨ht0, ht1⟩, rfl⟩)
      · exact hx1.2 (Or.inr hx_eb)
    have hpN_mem1 : p_N ∈ N₁ := htop1 p_N hpN_R rfl
    exact hN₁_conn.isPreconnected.subset_connectedComponentIn hpN_mem1 hN₁_avoid
  have hS₂_sub_S₁ : S₂ ⊆ S₁ := by
    have hS₂_avoid : S₂ ⊆ R \ B₁ := by
      intro x hxS₂
      have hx2 := connectedComponentIn_subset (R \ B₂) p_S hxS₂
      refine ⟨hx2.1, fun hxB₁ => ?_⟩
      rcases hxB₁ with (hx_ea | ⟨t, ht, rfl⟩) | hx_eb
      · exact hx2.2 (Or.inl (Or.inl hx_ea))
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact hx2.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hα₁0, hα₂0]⟩))
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact hx2.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hα₁1, hα₂1]⟩))
          · exact Set.disjoint_left.mp hNS₂_disj (hJ1_N2 ⟨t, ⟨ht0, ht1⟩, rfl⟩) hxS₂
      · exact hx2.2 (Or.inr hx_eb)
    have hpS_mem2 : p_S ∈ S₂ := hbot2 p_S hpS_R rfl
    exact hS₂_conn.isPreconnected.subset_connectedComponentIn hpS_mem2 hS₂_avoid
  let D : Set Phase2 := S₁ ∩ N₂
  let E : Set Phase2 := L.traceᶜ \ D
  have hD_openRect : D ⊆ openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1) := by
    rintro p ⟨hpS₁, hpN₂⟩
    have hpR : p ∈ R := (connectedComponentIn_subset (R \ B₁) p_S hpS₁).1
    have hpnotB₁ : p ∉ B₁ := (connectedComponentIn_subset (R \ B₁) p_S hpS₁).2
    refine ⟨⟨lt_of_le_of_ne hpR.1.1 fun heq => ?_, lt_of_le_of_ne hpR.1.2 fun heq => ?_⟩,
            ⟨lt_of_le_of_ne hpR.2.1 fun heq => ?_, lt_of_le_of_ne hpR.2.2 fun heq => ?_⟩⟩
    · rcases lt_trichotomy (p 1) (a 1) with hlt | hp1 | hgt
      · exact Set.disjoint_left.mp hNS₂_disj hpN₂ (hLL2 p hpR heq.symm hlt)
      · exact hpnotB₁ (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, hp1⟩))
      · exact Set.disjoint_left.mp hNS₁_disj (hLU1 p hpR heq.symm hgt) hpS₁
    · rcases lt_trichotomy (p 1) (b 1) with hlt | hp1 | hgt
      · exact Set.disjoint_left.mp hNS₂_disj hpN₂ (hRL2 p hpR heq hlt)
      · exact hpnotB₁ (Or.inr ⟨⟨by linarith, by linarith⟩, hp1⟩)
      · exact Set.disjoint_left.mp hNS₁_disj (hRU1 p hpR heq hgt) hpS₁
    · exact Set.disjoint_left.mp hNS₂_disj hpN₂ (hbot2 p hpR heq.symm)
    · exact Set.disjoint_left.mp hNS₁_disj (htop1 p hpR heq) hpS₁
  obtain ⟨WS₁, hWS₁_open, hS₁_eq⟩ := hS₁_ro
  obtain ⟨WN₂, hWN₂_open, hN₂_eq⟩ := hN₂_ro
  have hD_open : IsOpen D := by
    have hEq : D = openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1) ∩ (WS₁ ∩ WN₂) := by
      refine subset_antisymm (fun p hp => ?_) (fun p hp => ?_)
      · have h1 : p ∈ R ∩ WS₁ := by have hp1 := hp.1; rw [show S₁ = R ∩ WS₁ from hS₁_eq] at hp1; exact hp1
        have h2 : p ∈ R ∩ WN₂ := by have hp2 := hp.2; rw [show N₂ = R ∩ WN₂ from hN₂_eq] at hp2; exact hp2
        exact ⟨hD_openRect hp, h1.2, h2.2⟩
      · have hpR : p ∈ R := ⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩, ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩
        refine ⟨?_, ?_⟩
        · rw [show S₁ = R ∩ WS₁ from hS₁_eq]; exact ⟨hpR, hp.2.1⟩
        · rw [show N₂ = R ∩ WN₂ from hN₂_eq]; exact ⟨hpR, hp.2.2⟩
    rw [hEq]; exact (isOpen_openRectSet _ _ _ _).inter (hWS₁_open.inter hWN₂_open)
  have hD_nonempty : D.Nonempty := by
    let M : Set Phase2 := (fun y : ℝ => mkP2 x₀ y) '' Icc (y_min - 1) (y_max + 1)
    have hM_conn : IsPreconnected M := isPreconnected_Icc.image _
      (continuous_mkP2 continuous_const continuous_id).continuousOn
    have hM_sub_R : M ⊆ R := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨by simp only [mkP2_zero, x₀]; linarith, by simp only [mkP2_zero, x₀]; linarith⟩, hy⟩
    have hM_cover : M ⊆ WS₁ ∪ WN₂ := by
      rintro _ ⟨y, hy, rfl⟩
      have hpR : mkP2 x₀ y ∈ R := hM_sub_R ⟨y, hy, rfl⟩
      have hp_not_ea : mkP2 x₀ y ∉ e_a := fun h => by
        have : x₀ ≤ x_min := h.1.2; dsimp only [x₀] at this; linarith
      have hp_not_eb : mkP2 x₀ y ∉ e_b := fun h => by
        have : x_max ≤ x₀ := h.1.1; dsimp only [x₀] at this; linarith
      by_cases h1 : mkP2 x₀ y ∈ α₁ '' Icc (0 : ℝ) 1
      · obtain ⟨t, ht, hteq⟩ := h1
        have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
          have hx0 := congrArg (fun q : Phase2 => q 0) (hteq.symm.trans (by rw [← h, hα₁0]))
          simp only [mkP2_zero] at hx0; dsimp only [x₀, x_min] at hx0; linarith
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
          have hx0 := congrArg (fun q : Phase2 => q 0) (hteq.symm.trans (by rw [h, hα₁1]))
          simp only [mkP2_zero] at hx0; dsimp only [x₀, x_max] at hx0; linarith
        have hmem2 : mkP2 x₀ y ∈ R ∩ WN₂ := by rw [← hN₂_eq]; exact hJ1_N2 ⟨t, ⟨ht0, ht1⟩, hteq⟩
        exact Or.inr hmem2.2
      · have hnotB₁ : mkP2 x₀ y ∉ B₁ := fun h => by
          rcases h with (h | h) | h
          · exact hp_not_ea h
          · exact h1 h
          · exact hp_not_eb h
        have hmem : mkP2 x₀ y ∈ N₁ ∪ S₁ := by rw [hNS₁_un]; exact ⟨hpR, hnotB₁⟩
        rcases hmem with hN | hS
        · have hmem2 : mkP2 x₀ y ∈ R ∩ WN₂ := by rw [← hN₂_eq]; exact hN₁_sub_N₂ hN
          exact Or.inr hmem2.2
        · have hmem1 : mkP2 x₀ y ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hS
          exact Or.inl hmem1.2
    have hM_WS₁ : (M ∩ WS₁).Nonempty := by
      have h1 : p_S ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hbot1 p_S hpS_R rfl
      exact ⟨p_S, ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩, h1.2⟩
    have hM_WN₂ : (M ∩ WN₂).Nonempty := by
      have h2 : p_N ∈ R ∩ WN₂ := by rw [← hN₂_eq]; exact htop2 p_N hpN_R rfl
      exact ⟨p_N, ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩, h2.2⟩
    obtain ⟨p, hpM, hp1, hp2⟩ := hM_conn WS₁ WN₂ hWS₁_open hWN₂_open hM_cover hM_WS₁ hM_WN₂
    refine ⟨p, ?_, ?_⟩
    · rw [show S₁ = R ∩ WS₁ from hS₁_eq]; exact ⟨hM_sub_R hpM, hp1⟩
    · rw [show N₂ = R ∩ WN₂ from hN₂_eq]; exact ⟨hM_sub_R hpM, hp2⟩
  have hD_bdd : Bornology.IsBounded D :=
    (isBounded_rectSet _ _ _ _).subset fun p hp => (connectedComponentIn_subset (R \ B₁) p_S hp.1).1
  have hD_disj_J : Disjoint D L.trace := by
    rw [Set.disjoint_left]
    rintro p ⟨hpS₁, hpN₂⟩ hpJ
    rw [← hα_un] at hpJ
    rcases hpJ with hp1 | hp2
    · exact (connectedComponentIn_subset (R \ B₁) p_S hpS₁).2 (Or.inl (Or.inr hp1))
    · exact (connectedComponentIn_subset (R \ B₂) p_N hpN₂).2 (Or.inl (Or.inr hp2))
  have hclD : closure D ⊆ D ∪ L.trace := by
    intro p hp
    by_contra hnot
    obtain ⟨hp_notD, hp_notJ⟩ := not_or.mp hnot
    have hpR : p ∈ R := (isClosed_rectSet _ _ _ _).closure_subset_iff.mpr
      (fun q (hq : q ∈ S₁ ∩ N₂) => (connectedComponentIn_subset (R \ B₁) p_S hq.1).1) hp
    by_cases hstub : p ∈ e_a ∨ p ∈ e_b
    · rcases hstub with ⟨hx_ea, hy_ea⟩ | ⟨hx_eb, hy_eb⟩
      · have hx_lt : p 0 < x_min := lt_of_le_of_ne hx_ea.2 fun heq => hp_notJ (by
          have : p = a := eq_of_coords heq hy_ea
          rw [this]; exact ha)
        have hr_pos : 0 < (x_min - p 0) / 2 := by linarith
        obtain ⟨q, hq_ball, hqD⟩ := _root_.mem_closure_iff.mp hp (ball p ((x_min - p 0) / 2))
          isOpen_ball (mem_ball_self hr_pos)
        have hqR : q ∈ R := (connectedComponentIn_subset (R \ B₁) p_S hqD.1).1
        have hq0_lt : q 0 < x_min := by
          have h1 : |q 0 - p 0| < (x_min - p 0) / 2 := by
            have h2 : |q 0 - p 0| ≤ ‖q - p‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q - p) 0
            rw [mem_ball, dist_eq_norm] at hq_ball
            linarith
          linarith [(abs_lt.mp h1).2]
        rcases lt_trichotomy (q 1) (a 1) with hlt | heq | hgt
        · let q_bot : Phase2 := mkP2 (q 0) (y_min - 1)
          have hqbR : q_bot ∈ R := ⟨hqR.1, ⟨le_rfl, by simp only [q_bot, mkP2_one]; linarith⟩⟩
          have hqbS₂ : q_bot ∈ S₂ := hbot2 q_bot hqbR rfl
          have hseg_sub : (fun t : ℝ => (1 - t) • q_bot + t • q) '' Icc (0 : ℝ) 1 ⊆ R \ B₂ := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨(convex_rectSet _ _ _ _) hqbR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring), fun hB => ?_⟩
            have hx_eq : ((1 - t) • q_bot + t • q) 0 = q 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_bot, mkP2_zero]; ring
            have hy_lt : ((1 - t) • q_bot + t • q) 1 < a 1 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_bot, mkP2_one]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, ha1.1, hlt]
            rcases hB with (⟨_, h1⟩ | ⟨s, hs, h1⟩) | ⟨h1, _⟩
            · linarith
            · have := (hα₂_box s hs).1.1; have h0 : α₂ s 0 = q 0 := by rw [h1]; exact hx_eq
              linarith
            · linarith [h1.1]
          have hqS₂ : q ∈ S₂ := by
            dsimp only [S₂]; rw [connectedComponentIn_eq hqbS₂]
            exact (isPreconnected_seg q_bot q).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
              hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          exact Set.disjoint_left.mp hNS₂_disj hqD.2 hqS₂
        · exact (connectedComponentIn_subset (R \ B₁) p_S hqD.1).2 (Or.inl (Or.inl ⟨⟨hqR.1.1, hq0_lt.le⟩, heq⟩))
        · let q_top : Phase2 := mkP2 (q 0) (y_max + 1)
          have hqtR : q_top ∈ R := ⟨hqR.1, ⟨by simp only [q_top, mkP2_one]; linarith, le_rfl⟩⟩
          have hqtN₁ : q_top ∈ N₁ := htop1 q_top hqtR rfl
          have hseg_sub : (fun t : ℝ => (1 - t) • q_top + t • q) '' Icc (0 : ℝ) 1 ⊆ R \ B₁ := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨(convex_rectSet _ _ _ _) hqtR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring), fun hB => ?_⟩
            have hx_eq : ((1 - t) • q_top + t • q) 0 = q 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_top, mkP2_zero]; ring
            have hy_gt : a 1 < ((1 - t) • q_top + t • q) 1 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_top, mkP2_one]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, ha1.2, hgt]
            rcases hB with (⟨_, h1⟩ | ⟨s, hs, h1⟩) | ⟨h1, _⟩
            · linarith
            · have := (hα₁_box s hs).1.1; have h0 : α₁ s 0 = q 0 := by rw [h1]; exact hx_eq
              linarith
            · linarith [h1.1]
          have hqN₁ : q ∈ N₁ := by
            dsimp only [N₁]; rw [connectedComponentIn_eq hqtN₁]
            exact (isPreconnected_seg q_top q).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
              hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          exact Set.disjoint_left.mp hNS₁_disj hqN₁ hqD.1
      · have hx_gt : x_max < p 0 := lt_of_le_of_ne hx_eb.1 fun heq => hp_notJ (by
          have : p = b := eq_of_coords heq.symm hy_eb
          rw [this]; exact hb)
        have hr_pos : 0 < (p 0 - x_max) / 2 := by linarith
        obtain ⟨q, hq_ball, hqD⟩ := _root_.mem_closure_iff.mp hp (ball p ((p 0 - x_max) / 2))
          isOpen_ball (mem_ball_self hr_pos)
        have hqR : q ∈ R := (connectedComponentIn_subset (R \ B₁) p_S hqD.1).1
        have hq0_gt : x_max < q 0 := by
          have h1 : |q 0 - p 0| < (p 0 - x_max) / 2 := by
            have h2 : |q 0 - p 0| ≤ ‖q - p‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q - p) 0
            rw [mem_ball, dist_eq_norm] at hq_ball
            linarith
          linarith [(abs_lt.mp h1).1]
        rcases lt_trichotomy (q 1) (b 1) with hlt | heq | hgt
        · let q_bot : Phase2 := mkP2 (q 0) (y_min - 1)
          have hqbR : q_bot ∈ R := ⟨hqR.1, ⟨le_rfl, by simp only [q_bot, mkP2_one]; linarith⟩⟩
          have hqbS₂ : q_bot ∈ S₂ := hbot2 q_bot hqbR rfl
          have hseg_sub : (fun t : ℝ => (1 - t) • q_bot + t • q) '' Icc (0 : ℝ) 1 ⊆ R \ B₂ := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨(convex_rectSet _ _ _ _) hqbR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring), fun hB => ?_⟩
            have hx_eq : ((1 - t) • q_bot + t • q) 0 = q 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_bot, mkP2_zero]; ring
            have hy_lt : ((1 - t) • q_bot + t • q) 1 < b 1 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_bot, mkP2_one]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, hb1.1, hlt]
            rcases hB with (⟨h1, _⟩ | ⟨s, hs, h1⟩) | ⟨_, h1⟩
            · linarith [h1.2]
            · have := (hα₂_box s hs).1.2; have h0 : α₂ s 0 = q 0 := by rw [h1]; exact hx_eq
              linarith
            · linarith
          have hqS₂ : q ∈ S₂ := by
            dsimp only [S₂]; rw [connectedComponentIn_eq hqbS₂]
            exact (isPreconnected_seg q_bot q).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
              hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          exact Set.disjoint_left.mp hNS₂_disj hqD.2 hqS₂
        · exact (connectedComponentIn_subset (R \ B₁) p_S hqD.1).2 (Or.inr ⟨⟨hq0_gt.le, hqR.1.2⟩, heq⟩)
        · let q_top : Phase2 := mkP2 (q 0) (y_max + 1)
          have hqtR : q_top ∈ R := ⟨hqR.1, ⟨by simp only [q_top, mkP2_one]; linarith, le_rfl⟩⟩
          have hqtN₁ : q_top ∈ N₁ := htop1 q_top hqtR rfl
          have hseg_sub : (fun t : ℝ => (1 - t) • q_top + t • q) '' Icc (0 : ℝ) 1 ⊆ R \ B₁ := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨(convex_rectSet _ _ _ _) hqtR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring), fun hB => ?_⟩
            have hx_eq : ((1 - t) • q_top + t • q) 0 = q 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_top, mkP2_zero]; ring
            have hy_gt : b 1 < ((1 - t) • q_top + t • q) 1 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_top, mkP2_one]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2, hb1.2, hgt]
            rcases hB with (⟨h1, _⟩ | ⟨s, hs, h1⟩) | ⟨_, h1⟩
            · linarith [h1.2]
            · have := (hα₁_box s hs).1.2; have h0 : α₁ s 0 = q 0 := by rw [h1]; exact hx_eq
              linarith
            · linarith
          have hqN₁ : q ∈ N₁ := by
            dsimp only [N₁]; rw [connectedComponentIn_eq hqtN₁]
            exact (isPreconnected_seg q_top q).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
              hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          exact Set.disjoint_left.mp hNS₁_disj hqN₁ hqD.1
    · push Not at hstub
      have hp_notB₁ : p ∉ B₁ := fun h => by
        rcases h with (h | h) | h
        · exact hstub.1 h
        · exact hp_notJ (hα_un ▸ Or.inl h)
        · exact hstub.2 h
      have hp_notB₂ : p ∉ B₂ := fun h => by
        rcases h with (h | h) | h
        · exact hstub.1 h
        · exact hp_notJ (hα_un ▸ Or.inr h)
        · exact hstub.2 h
      have h1 : p ∈ N₁ ∪ S₁ := by rw [hNS₁_un]; exact ⟨hpR, hp_notB₁⟩
      have h2 : p ∈ N₂ ∪ S₂ := by rw [hNS₂_un]; exact ⟨hpR, hp_notB₂⟩
      rcases h1 with hpN₁ | hpS₁
      · obtain ⟨WN₁, hWN₁_open, hN₁_eq⟩ := hN₁_ro
        have hpWN₁ : p ∈ R ∩ WN₁ := by rw [← hN₁_eq]; exact hpN₁
        obtain ⟨q, hqWN₁, hqD⟩ := _root_.mem_closure_iff.mp hp WN₁ hWN₁_open hpWN₁.2
        have hqN₁ : q ∈ N₁ := by rw [show N₁ = R ∩ WN₁ from hN₁_eq]; exact ⟨(connectedComponentIn_subset (R \ B₁) p_S hqD.1).1, hqWN₁⟩
        exact Set.disjoint_left.mp hNS₁_disj hqN₁ hqD.1
      · rcases h2 with hpN₂ | hpS₂
        · exact hp_notD ⟨hpS₁, hpN₂⟩
        · obtain ⟨WS₂, hWS₂_open, hS₂_eq⟩ := hS₂_ro
          have hpWS₂ : p ∈ R ∩ WS₂ := by rw [← hS₂_eq]; exact hpS₂
          obtain ⟨q, hqWS₂, hqD⟩ := _root_.mem_closure_iff.mp hp WS₂ hWS₂_open hpWS₂.2
          have hqS₂ : q ∈ S₂ := by rw [show S₂ = R ∩ WS₂ from hS₂_eq]; exact ⟨(connectedComponentIn_subset (R \ B₂) p_N hqD.2).1, hqWS₂⟩
          exact Set.disjoint_left.mp hNS₂_disj hqD.2 hqS₂
  have hE_open : IsOpen E := by
    have hE_eq : E = (closure D ∪ L.trace)ᶜ := by
      ext p
      simp only [E, Set.mem_sdiff, mem_compl_iff, mem_union, not_or]
      constructor
      · rintro ⟨hpJ, hpD⟩
        exact ⟨fun hcl => (hclD hcl).elim hpD hpJ, hpJ⟩
      · rintro ⟨hpcl, hpJ⟩
        exact ⟨hpJ, fun hpD => hpcl (subset_closure hpD)⟩
    rw [hE_eq]
    exact (isClosed_closure.union (isCompact_Icc.image_of_continuousOn L.continuous).isClosed).isOpen_compl
  let E₀ : Set Phase2 := (openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1))ᶜ
  have hE₀_conn : IsConnected E₀ := isConnected_compl_openRectSet (by linarith) (by linarith)
  have hE₀_sub : E₀ ⊆ E := fun p hpE₀ => by
    refine ⟨fun hpJ => hpE₀ ?_, fun hpD => hpE₀ (hD_openRect hpD)⟩
    have hb' := hbox p hpJ
    exact ⟨⟨by linarith [hb'.1.1], by linarith [hb'.1.2]⟩, ⟨by linarith [hb'.2.1], by linarith [hb'.2.2]⟩⟩
  have hN₁_sub_E : N₁ ⊆ E := fun p hp =>
    ⟨fun hpJ => by
      rw [← hα_un] at hpJ
      rcases hpJ with h1 | h2
      · exact (connectedComponentIn_subset (R \ B₁) p_N hp).2 (Or.inl (Or.inr h1))
      · exact (connectedComponentIn_subset (R \ B₂) p_N (hN₁_sub_N₂ hp)).2 (Or.inl (Or.inr h2)),
     fun hpD => Set.disjoint_left.mp hNS₁_disj hp hpD.1⟩
  have hS₂_sub_E : S₂ ⊆ E := fun p hp =>
    ⟨fun hpJ => by
      rw [← hα_un] at hpJ
      rcases hpJ with h1 | h2
      · exact (connectedComponentIn_subset (R \ B₁) p_S (hS₂_sub_S₁ hp)).2 (Or.inl (Or.inr h1))
      · exact (connectedComponentIn_subset (R \ B₂) p_S hp).2 (Or.inl (Or.inr h2)),
     fun hpD => Set.disjoint_left.mp hNS₂_disj hpD.2 hp⟩
  let ea' : Set Phase2 := (fun x : ℝ => mkP2 x (a 1)) '' Ico (x_min - 1) x_min
  let eb' : Set Phase2 := (fun x : ℝ => mkP2 x (b 1)) '' Ioc x_max (x_max + 1)
  have hea'_conn : IsConnected ea' := (isConnected_Ico (by linarith)).image _
    (continuous_mkP2 continuous_id continuous_const).continuousOn
  have heb'_conn : IsConnected eb' := (isConnected_Ioc (by linarith)).image _
    (continuous_mkP2 continuous_id continuous_const).continuousOn
  have hea'_sub : ea' ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun hJ => ?_, fun hD => ?_⟩
    · have h0 := (hbox _ hJ).1.1; simp only [mkP2_zero] at h0; linarith [hx.2]
    · exact (connectedComponentIn_subset (R \ B₁) p_S hD.1).2 (Or.inl (Or.inl ⟨⟨hx.1, hx.2.le⟩, rfl⟩))
  have heb'_sub : eb' ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun hJ => ?_, fun hD => ?_⟩
    · have h0 := (hbox _ hJ).1.2; simp only [mkP2_zero] at h0; linarith [hx.1]
    · exact (connectedComponentIn_subset (R \ B₁) p_S hD.1).2 (Or.inr ⟨⟨hx.1.le, hx.2⟩, rfl⟩)
  have hE_eq_union : E = E₀ ∪ N₁ ∪ S₂ ∪ ea' ∪ eb' := by
    refine subset_antisymm ?_ (union_subset (union_subset (union_subset (union_subset hE₀_sub hN₁_sub_E) hS₂_sub_E) hea'_sub) heb'_sub)
    rintro p ⟨hpnotJ, hpnotD⟩
    by_cases hpO : p ∈ openRectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1)
    · have hpR : p ∈ R := ⟨⟨hpO.1.1.le, hpO.1.2.le⟩, ⟨hpO.2.1.le, hpO.2.2.le⟩⟩
      by_cases h_ea : p ∈ e_a
      · have hlt : p 0 < x_min := lt_of_le_of_ne h_ea.1.2 fun heq => hpnotJ (by
          have : p = a := eq_of_coords heq h_ea.2
          rw [this]; exact ha)
        left; right
        exact ⟨p 0, ⟨h_ea.1.1, hlt⟩, eq_of_coords rfl h_ea.2.symm⟩
      · by_cases h_eb : p ∈ e_b
        · have hgt : x_max < p 0 := lt_of_le_of_ne h_eb.1.1 fun heq => hpnotJ (by
            have : p = b := eq_of_coords heq.symm h_eb.2
            rw [this]; exact hb)
          right
          exact ⟨p 0, ⟨hgt, h_eb.1.2⟩, eq_of_coords rfl h_eb.2.symm⟩
        · have hpnotB₁ : p ∉ B₁ := fun h => by
            rcases h with (h | h) | h
            · exact h_ea h
            · exact hpnotJ (hα_un ▸ Or.inl h)
            · exact h_eb h
          have hpnotB₂ : p ∉ B₂ := fun h => by
            rcases h with (h | h) | h
            · exact h_ea h
            · exact hpnotJ (hα_un ▸ Or.inr h)
            · exact h_eb h
          have hmem1 : p ∈ N₁ ∪ S₁ := by rw [hNS₁_un]; exact ⟨hpR, hpnotB₁⟩
          rcases hmem1 with hpN₁ | hpS₁
          · exact Or.inl (Or.inl (Or.inl (Or.inr hpN₁)))
          · have hmem2 : p ∈ N₂ ∪ S₂ := by rw [hNS₂_un]; exact ⟨hpR, hpnotB₂⟩
            rcases hmem2 with hpN₂ | hpS₂
            · exact absurd ⟨hpS₁, hpN₂⟩ hpnotD
            · exact Or.inl (Or.inl (Or.inr hpS₂))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hpO)))
  have hE_conn : IsConnected E := by
    rw [hE_eq_union]
    have h1 : IsConnected (E₀ ∪ N₁) :=
      ⟨hE₀_conn.nonempty.mono subset_union_left,
       hE₀_conn.isPreconnected.union' ⟨p_N, fun hO => lt_irrefl _ hO.2.2, htop1 p_N hpN_R rfl⟩
         hN₁_conn.isPreconnected⟩
    have h2 : IsConnected (E₀ ∪ N₁ ∪ S₂) :=
      ⟨h1.nonempty.mono subset_union_left,
       h1.isPreconnected.union' ⟨p_S, Or.inl (fun hO => lt_irrefl _ hO.2.1), hbot2 p_S hpS_R rfl⟩
         hS₂_conn.isPreconnected⟩
    have h3 : IsConnected (E₀ ∪ N₁ ∪ S₂ ∪ ea') :=
      ⟨h2.nonempty.mono subset_union_left,
       h2.isPreconnected.union' ⟨mkP2 (x_min - 1) (a 1), Or.inl (Or.inl (fun hO => lt_irrefl _ hO.1.1)),
         ⟨x_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩⟩ hea'_conn.isPreconnected⟩
    exact ⟨h3.nonempty.mono subset_union_left,
      h3.isPreconnected.union' ⟨mkP2 (x_max + 1) (b 1), Or.inl (Or.inl (Or.inl (fun hO => lt_irrefl _ hO.1.2))),
        ⟨x_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩⟩ heb'_conn.isPreconnected⟩
  have hE_unbdd : ¬ Bornology.IsBounded E := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : Phase2)
    let x_big : ℝ := max (max M (x_max + 2)) 0 + 1
    let w : Phase2 := mkP2 x_big 0
    have hw_E₀ : w ∈ E₀ := fun hO => by
      have h1 : x_max + 2 ≤ max M (x_max + 2) := le_max_right _ _
      have h2 : max M (x_max + 2) ≤ max (max M (x_max + 2)) 0 := le_max_left _ _
      have h3 : x_big < x_max + 1 := hO.1.2
      linarith
    have hw_M : ‖w‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hM (hE₀_sub hw_E₀)
    have hwx : |x_big| ≤ ‖w‖ := by simpa [w, mkP2_zero, Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have h1 : M ≤ max M (x_max + 2) := le_max_left _ _
    have h2 : max M (x_max + 2) ≤ max (max M (x_max + 2)) 0 := le_max_left _ _
    have h3 : 0 ≤ max (max M (x_max + 2)) 0 := le_max_right _ _
    rw [abs_of_pos (by linarith)] at hwx
    linarith
  have hE_disj_J : Disjoint E L.trace := Set.disjoint_left.mpr fun p hp hpJ => hp.1 hpJ
  have hD_disj_E : Disjoint D E := Set.disjoint_left.mpr fun p hpD hpE => hpE.2 hpD
  have hcover : D ∪ L.trace ∪ E = Set.univ := by
    ext p; simp only [E, mem_union, Set.mem_sdiff, mem_compl_iff, mem_univ, iff_true]
    tauto
  exact ⟨D, E, hD_open, hE_open, hD_nonempty, hE_conn.nonempty, hD_bdd, hE_unbdd, hE_conn,
    hD_disj_J, hE_disj_J, hD_disj_E, hcover⟩

/-- **Existence of bounded complement and connected unbounded exterior** for every `SimplePlanarLoop`:
`L.traceᶜ` splits into a nonempty open bounded set `D` and a nonempty open connected unbounded
set `E`, disjoint from each other and from `L.trace`. -/
theorem SimplePlanarLoop.exists_bounded_exterior_partition (L : SimplePlanarLoop) :
    ∃ (D E : Set Phase2),
      IsOpen D ∧ IsOpen E ∧
      D.Nonempty ∧ E.Nonempty ∧
      Bornology.IsBounded D ∧ ¬ Bornology.IsBounded E ∧
      IsConnected E ∧
      Disjoint D L.trace ∧ Disjoint E L.trace ∧ Disjoint D E ∧
      D ∪ L.trace ∪ E = Set.univ := by
  obtain ⟨a, b, y_min, y_max, ha, hb, hab_lt, hy_le, hbox⟩ := L.exists_bounding_box
  have hab_ne : a ≠ b := fun h => by rw [h] at hab_lt; exact lt_irrefl _ hab_lt
  obtain ⟨γ₁, γ₂, hγ₁_cont, hγ₁_inj, hγ₁0, hγ₁1, hγ₂_cont, hγ₂_inj, hγ₂0, hγ₂1, hunion_J, hinter_J⟩ :=
    L.exists_two_arcs_between ha hb hab_ne
  let x_min : ℝ := a 0
  let x_max : ℝ := b 0
  let R : Set Phase2 := rectSet (x_min - 1) (x_max + 1) (y_min - 1) (y_max + 1)
  let e_a : Set Phase2 := {p : Phase2 | p 0 ∈ Icc (x_min - 1) x_min ∧ p 1 = a 1}
  let e_b : Set Phase2 := {p : Phase2 | p 0 ∈ Icc x_max (x_max + 1) ∧ p 1 = b 1}
  let J₁ : Set Phase2 := γ₁ '' Icc (0 : ℝ) 1
  let J₂ : Set Phase2 := γ₂ '' Icc (0 : ℝ) 1
  let A₁ : Set Phase2 := e_a ∪ J₁ ∪ e_b
  let A₂ : Set Phase2 := e_a ∪ J₂ ∪ e_b
  let x₀ : ℝ := (x_min + x_max) / 2
  let p_N : Phase2 := mkP2 x₀ (y_max + 1)
  let p_S : Phase2 := mkP2 x₀ (y_min - 1)
  have hγ₁_box : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t 0 ∈ Icc x_min x_max ∧ γ₁ t 1 ∈ Icc y_min y_max :=
    fun t ht => hbox (γ₁ t) (hunion_J ▸ Or.inl ⟨t, ht, rfl⟩)
  have hγ₂_box : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t 0 ∈ Icc x_min x_max ∧ γ₂ t 1 ∈ Icc y_min y_max :=
    fun t ht => hbox (γ₂ t) (hunion_J ▸ Or.inr ⟨t, ht, rfl⟩)
  have ha1 : a 1 ∈ Icc y_min y_max := (hbox a ha).2
  have hb1 : b 1 ∈ Icc y_min y_max := (hbox b hb).2
  obtain ⟨hN₁_ro, hS₁_ro, _, _, hNS₁_disj, hNS₁_un, htop1, hbot1, _, _, _, _⟩ :=
    stubArc_rectangle_split hab_lt hy_le rfl rfl ha1 hb1 hγ₁_cont hγ₁_inj hγ₁_box hγ₁0 hγ₁1
  obtain ⟨hN₂_ro, hS₂_ro, _, _, hNS₂_disj, hNS₂_un, htop2, hbot2, _, _, _, _⟩ :=
    stubArc_rectangle_split hab_lt hy_le rfl rfl ha1 hb1 hγ₂_cont hγ₂_inj hγ₂_box hγ₂0 hγ₂1
  let N₁ := connectedComponentIn (R \ A₁) p_N
  let S₁ := connectedComponentIn (R \ A₁) p_S
  let N₂ := connectedComponentIn (R \ A₂) p_N
  let S₂ := connectedComponentIn (R \ A₂) p_S
  have hJ2_avoid : γ₂ '' Ioo (0 : ℝ) 1 ⊆ R \ A₁ := by
    rintro _ ⟨t, ht, rfl⟩
    have hbox2 := hγ₂_box t ⟨ht.1.le, ht.2.le⟩
    refine ⟨⟨⟨by linarith [hbox2.1.1], by linarith [hbox2.1.2]⟩,
             ⟨by linarith [hbox2.2.1], by linarith [hbox2.2.2]⟩⟩, fun hA => ?_⟩
    rcases hA with (⟨hx_ea, hy_ea⟩ | hJ1) | ⟨hx_eb, hy_eb⟩
    · have : γ₂ t = a := eq_of_coords (by linarith [hbox2.1.1, hx_ea.2]) hy_ea
      have := hγ₂_inj ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (this.trans hγ₂0.symm)
      linarith [ht.1]
    · have hmem : γ₂ t ∈ J₁ ∩ J₂ := ⟨hJ1, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩⟩
      rw [hinter_J] at hmem
      rcases hmem with h | h
      · have := hγ₂_inj ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hγ₂0.symm)
        linarith [ht.1]
      · have := hγ₂_inj ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hγ₂1.symm)
        linarith [ht.2]
    · have : γ₂ t = b := eq_of_coords (by linarith [hbox2.1.2, hx_eb.1]) hy_eb
      have := hγ₂_inj ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (this.trans hγ₂1.symm)
      linarith [ht.2]
  have hJ1_avoid : γ₁ '' Ioo (0 : ℝ) 1 ⊆ R \ A₂ := by
    rintro _ ⟨t, ht, rfl⟩
    have hbox1 := hγ₁_box t ⟨ht.1.le, ht.2.le⟩
    refine ⟨⟨⟨by linarith [hbox1.1.1], by linarith [hbox1.1.2]⟩,
             ⟨by linarith [hbox1.2.1], by linarith [hbox1.2.2]⟩⟩, fun hA => ?_⟩
    rcases hA with (⟨hx_ea, hy_ea⟩ | hJ2) | ⟨hx_eb, hy_eb⟩
    · have : γ₁ t = a := eq_of_coords (by linarith [hbox1.1.1, hx_ea.2]) hy_ea
      have := hγ₁_inj ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (this.trans hγ₁0.symm)
      linarith [ht.1]
    · have hmem : γ₁ t ∈ J₁ ∩ J₂ := ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hJ2⟩
      rw [hinter_J] at hmem
      rcases hmem with h | h
      · have := hγ₁_inj ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hγ₁0.symm)
        linarith [ht.1]
      · have := hγ₁_inj ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hγ₁1.symm)
        linarith [ht.2]
    · have : γ₁ t = b := eq_of_coords (by linarith [hbox1.1.2, hx_eb.1]) hy_eb
      have := hγ₁_inj ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (this.trans hγ₁1.symm)
      linarith [ht.2]
  have hJ2_side : γ₂ '' Ioo (0 : ℝ) 1 ⊆ N₁ ∨ γ₂ '' Ioo (0 : ℝ) 1 ⊆ S₁ := by
    have hconn : IsPreconnected (γ₂ '' Ioo (0 : ℝ) 1) :=
      isPreconnected_Ioo.image _ (hγ₂_cont.mono Ioo_subset_Icc_self)
    have hmid : γ₂ (1 / 2) ∈ R \ A₁ := hJ2_avoid ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← hNS₁_un] at hmid
    rcases hmid with hN | hS
    · left; dsimp only [N₁]; rw [connectedComponentIn_eq hN]
      exact hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ hJ2_avoid
    · right; dsimp only [S₁]; rw [connectedComponentIn_eq hS]
      exact hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ hJ2_avoid
  have hJ1_side : γ₁ '' Ioo (0 : ℝ) 1 ⊆ N₂ ∨ γ₁ '' Ioo (0 : ℝ) 1 ⊆ S₂ := by
    have hconn : IsPreconnected (γ₁ '' Ioo (0 : ℝ) 1) :=
      isPreconnected_Ioo.image _ (hγ₁_cont.mono Ioo_subset_Icc_self)
    have hmid : γ₁ (1 / 2) ∈ R \ A₂ := hJ1_avoid ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← hNS₂_un] at hmid
    rcases hmid with hN | hS
    · left; dsimp only [N₂]; rw [connectedComponentIn_eq hN]
      exact hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ hJ1_avoid
    · right; dsimp only [S₂]; rw [connectedComponentIn_eq hS]
      exact hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ hJ1_avoid
  let M : Set Phase2 := (fun y : ℝ => mkP2 x₀ y) '' Icc (y_min - 1) (y_max + 1)
  have hM_conn : IsPreconnected M := isPreconnected_Icc.image _
    (continuous_mkP2 continuous_const continuous_id).continuousOn
  have hM_sub_R : M ⊆ R := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨by simp only [mkP2_zero, x₀]; linarith, by simp only [mkP2_zero, x₀]; linarith⟩, hy⟩
  have hM_not_stubs : ∀ p ∈ M, p ∉ e_a ∧ p ∉ e_b := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨fun h => by have : x₀ ≤ x_min := h.1.2; dsimp only [x₀] at this; linarith,
           fun h => by have : x_max ≤ x₀ := h.1.1; dsimp only [x₀] at this; linarith⟩
  have hM_open_arc : ∀ (α : ℝ → Phase2), α 0 = a → α 1 = b →
      ∀ p ∈ M, p ∈ α '' Icc (0 : ℝ) 1 → p ∈ α '' Ioo (0 : ℝ) 1 := by
    intro α hα0 hα1 p hpM ⟨t, ht, hteq⟩
    obtain ⟨y, _, rfl⟩ := hpM
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
      have hx0 := congrArg (fun q : Phase2 => q 0) (hteq.symm.trans (by rw [← h, hα0]))
      simp only [mkP2_zero] at hx0; dsimp only [x₀, x_min] at hx0; linarith
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
      have hx0 := congrArg (fun q : Phase2 => q 0) (hteq.symm.trans (by rw [h, hα1]))
      simp only [mkP2_zero] at hx0; dsimp only [x₀, x_max] at hx0; linarith
    exact ⟨t, ⟨ht0, ht1⟩, hteq⟩
  rcases hJ2_side with h2N | h2S <;> rcases hJ1_side with h1N | h1S
  · exfalso
    have hS1_eq_S2 : S₁ = S₂ := by
      have h12 : S₁ ⊆ S₂ := by
        have hS1_avoid : S₁ ⊆ R \ A₂ := fun x hxS₁ => by
          have hx1 := connectedComponentIn_subset (R \ A₁) p_S hxS₁
          refine ⟨hx1.1, fun hxA₂ => ?_⟩
          rcases hxA₂ with (h | ⟨t, ht, rfl⟩) | h
          · exact hx1.2 (Or.inl (Or.inl h))
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact hx1.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hγ₁0, hγ₂0]⟩))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · exact hx1.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hγ₁1, hγ₂1]⟩))
              · exact Set.disjoint_left.mp hNS₁_disj (h2N ⟨t, ⟨ht0, ht1⟩, rfl⟩) hxS₁
          · exact hx1.2 (Or.inr h)
        exact (isConnected_connectedComponentIn_iff.mpr (hbot1 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl |> connectedComponentIn_subset _ _)).isPreconnected.subset_connectedComponentIn
          (hbot1 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl) hS1_avoid
      have h21 : S₂ ⊆ S₁ := by
        have hS2_avoid : S₂ ⊆ R \ A₁ := fun x hxS₂ => by
          have hx2 := connectedComponentIn_subset (R \ A₂) p_S hxS₂
          refine ⟨hx2.1, fun hxA₁ => ?_⟩
          rcases hxA₁ with (h | ⟨t, ht, rfl⟩) | h
          · exact hx2.2 (Or.inl (Or.inl h))
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact hx2.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hγ₁0, hγ₂0]⟩))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · exact hx2.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hγ₁1, hγ₂1]⟩))
              · exact Set.disjoint_left.mp hNS₂_disj (h1N ⟨t, ⟨ht0, ht1⟩, rfl⟩) hxS₂
          · exact hx2.2 (Or.inr h)
        exact (isConnected_connectedComponentIn_iff.mpr (hbot2 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl |> connectedComponentIn_subset _ _)).isPreconnected.subset_connectedComponentIn
          (hbot2 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl) hS2_avoid
      exact subset_antisymm h12 h21
    obtain ⟨WS₁, hWS₁_open, hS₁_eq⟩ := hS₁_ro
    obtain ⟨WN₁, hWN₁_open, hN₁_eq⟩ := hN₁_ro
    obtain ⟨WN₂, hWN₂_open, hN₂_eq⟩ := hN₂_ro
    have hcover : M ⊆ WS₁ ∪ (WN₁ ∪ WN₂) := fun p hpM => by
      have hpR := hM_sub_R hpM
      by_cases h1 : p ∈ J₁
      · have hm : p ∈ R ∩ WN₂ := by rw [← hN₂_eq]; exact h1N (hM_open_arc γ₁ hγ₁0 hγ₁1 p hpM h1)
        exact Or.inr (Or.inr hm.2)
      · have hnotA₁ : p ∉ A₁ := fun h => by
          rcases h with (h | h) | h
          · exact (hM_not_stubs p hpM).1 h
          · exact h1 h
          · exact (hM_not_stubs p hpM).2 h
        have hmem1 : p ∈ N₁ ∪ S₁ := by rw [hNS₁_un]; exact ⟨hpR, hnotA₁⟩
        rcases hmem1 with hN | hS
        · have hm : p ∈ R ∩ WN₁ := by rw [← hN₁_eq]; exact hN
          exact Or.inr (Or.inl hm.2)
        · have hm : p ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hS
          exact Or.inl hm.2
    have hne1 : (M ∩ WS₁).Nonempty := by
      have hm : p_S ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hbot1 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl
      exact ⟨p_S, ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩, hm.2⟩
    have hne2 : (M ∩ (WN₁ ∪ WN₂)).Nonempty := by
      have hm : p_N ∈ R ∩ WN₁ := by rw [← hN₁_eq]; exact htop1 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl
      exact ⟨p_N, ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩, Or.inl hm.2⟩
    obtain ⟨p, hpM, hpS, hpN⟩ := hM_conn WS₁ (WN₁ ∪ WN₂) hWS₁_open (hWN₁_open.union hWN₂_open) hcover hne1 hne2
    have hpS₁ : p ∈ S₁ := by rw [show S₁ = R ∩ WS₁ from hS₁_eq]; exact ⟨hM_sub_R hpM, hpS⟩
    rcases hpN with hpN1 | hpN2
    · have hpN₁ : p ∈ N₁ := by rw [show N₁ = R ∩ WN₁ from hN₁_eq]; exact ⟨hM_sub_R hpM, hpN1⟩
      exact Set.disjoint_left.mp hNS₁_disj hpN₁ hpS₁
    · have hpN₂ : p ∈ N₂ := by rw [show N₂ = R ∩ WN₂ from hN₂_eq]; exact ⟨hM_sub_R hpM, hpN2⟩
      have hpS₂ : p ∈ S₂ := by rw [← hS1_eq_S2]; exact hpS₁
      exact Set.disjoint_left.mp hNS₂_disj hpN₂ hpS₂
  · exact exists_bounded_exterior_of_ordered_arcs L ha hb hab_lt hy_le hbox
      hγ₂_cont hγ₂_inj hγ₂0 hγ₂1 hγ₂_box hγ₁_cont hγ₁_inj hγ₁0 hγ₁1 hγ₁_box
      (by rw [union_comm, hunion_J]) h1S h2N
  · exact exists_bounded_exterior_of_ordered_arcs L ha hb hab_lt hy_le hbox
      hγ₁_cont hγ₁_inj hγ₁0 hγ₁1 hγ₁_box hγ₂_cont hγ₂_inj hγ₂0 hγ₂1 hγ₂_box
      hunion_J h2S h1N
  · exfalso
    have hN1_eq_N2 : N₁ = N₂ := by
      have h12 : N₁ ⊆ N₂ := by
        have hN1_avoid : N₁ ⊆ R \ A₂ := fun x hxN₁ => by
          have hx1 := connectedComponentIn_subset (R \ A₁) p_N hxN₁
          refine ⟨hx1.1, fun hxA₂ => ?_⟩
          rcases hxA₂ with (h | ⟨t, ht, rfl⟩) | h
          · exact hx1.2 (Or.inl (Or.inl h))
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact hx1.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hγ₁0, hγ₂0]⟩))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · exact hx1.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hγ₁1, hγ₂1]⟩))
              · exact Set.disjoint_left.mp hNS₁_disj hxN₁ (h2S ⟨t, ⟨ht0, ht1⟩, rfl⟩)
          · exact hx1.2 (Or.inr h)
        exact (isConnected_connectedComponentIn_iff.mpr (htop1 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl |> connectedComponentIn_subset _ _)).isPreconnected.subset_connectedComponentIn
          (htop1 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl) hN1_avoid
      have h21 : N₂ ⊆ N₁ := by
        have hN2_avoid : N₂ ⊆ R \ A₁ := fun x hxN₂ => by
          have hx2 := connectedComponentIn_subset (R \ A₂) p_N hxN₂
          refine ⟨hx2.1, fun hxA₁ => ?_⟩
          rcases hxA₁ with (h | ⟨t, ht, rfl⟩) | h
          · exact hx2.2 (Or.inl (Or.inl h))
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact hx2.2 (Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hγ₁0, hγ₂0]⟩))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · exact hx2.2 (Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hγ₁1, hγ₂1]⟩))
              · exact Set.disjoint_left.mp hNS₂_disj hxN₂ (h1S ⟨t, ⟨ht0, ht1⟩, rfl⟩)
          · exact hx2.2 (Or.inr h)
        exact (isConnected_connectedComponentIn_iff.mpr (htop2 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl |> connectedComponentIn_subset _ _)).isPreconnected.subset_connectedComponentIn
          (htop2 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl) hN2_avoid
      exact subset_antisymm h12 h21
    obtain ⟨WN₁, hWN₁_open, hN₁_eq⟩ := hN₁_ro
    obtain ⟨WS₁, hWS₁_open, hS₁_eq⟩ := hS₁_ro
    obtain ⟨WS₂, hWS₂_open, hS₂_eq⟩ := hS₂_ro
    have hcover : M ⊆ WN₁ ∪ (WS₁ ∪ WS₂) := fun p hpM => by
      have hpR := hM_sub_R hpM
      by_cases h1 : p ∈ J₁
      · have hm : p ∈ R ∩ WS₂ := by rw [← hS₂_eq]; exact h1S (hM_open_arc γ₁ hγ₁0 hγ₁1 p hpM h1)
        exact Or.inr (Or.inr hm.2)
      · have hnotA₁ : p ∉ A₁ := fun h => by
          rcases h with (h | h) | h
          · exact (hM_not_stubs p hpM).1 h
          · exact h1 h
          · exact (hM_not_stubs p hpM).2 h
        have hmem1 : p ∈ N₁ ∪ S₁ := by rw [hNS₁_un]; exact ⟨hpR, hnotA₁⟩
        rcases hmem1 with hN | hS
        · have hm : p ∈ R ∩ WN₁ := by rw [← hN₁_eq]; exact hN
          exact Or.inl hm.2
        · have hm : p ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hS
          exact Or.inr (Or.inl hm.2)
    have hne1 : (M ∩ WN₁).Nonempty := by
      have hm : p_N ∈ R ∩ WN₁ := by rw [← hN₁_eq]; exact htop1 p_N (hM_sub_R ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩) rfl
      exact ⟨p_N, ⟨y_max + 1, ⟨by linarith, le_rfl⟩, rfl⟩, hm.2⟩
    have hne2 : (M ∩ (WS₁ ∪ WS₂)).Nonempty := by
      have hm : p_S ∈ R ∩ WS₁ := by rw [← hS₁_eq]; exact hbot1 p_S (hM_sub_R ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩) rfl
      exact ⟨p_S, ⟨y_min - 1, ⟨le_rfl, by linarith⟩, rfl⟩, Or.inl hm.2⟩
    obtain ⟨p, hpM, hpN, hpS⟩ := hM_conn WN₁ (WS₁ ∪ WS₂) hWN₁_open (hWS₁_open.union hWS₂_open) hcover hne1 hne2
    have hpN₁ : p ∈ N₁ := by rw [show N₁ = R ∩ WN₁ from hN₁_eq]; exact ⟨hM_sub_R hpM, hpN⟩
    rcases hpS with hpS1 | hpS2
    · have hpS₁ : p ∈ S₁ := by rw [show S₁ = R ∩ WS₁ from hS₁_eq]; exact ⟨hM_sub_R hpM, hpS1⟩
      exact Set.disjoint_left.mp hNS₁_disj hpN₁ hpS₁
    · have hpS₂ : p ∈ S₂ := by rw [show S₂ = R ∩ WS₂ from hS₂_eq]; exact ⟨hM_sub_R hpM, hpS2⟩
      have hpN₂ : p ∈ N₂ := by rw [← hN1_eq_N2]; exact hpN₁
      exact Set.disjoint_left.mp hNS₂_disj hpN₂ hpS₂

/-! ## 4. Link 5: Connectedness of `D` via vertical cross-cut + Janiszewski's theorem -/

/-- Build a `SimplePlanarLoop` from a simple arc `α : [0, 1] → Phase2` joining `s₁` to `n₁`
and the straight closing segment from `n₁` back to `s₁`, when their intersection is `{s₁, n₁}`. -/
noncomputable def simpleLoopOfArcAndSegment {α : ℝ → Phase2} {s₁ n₁ : Phase2}
    (hα_cont : ContinuousOn α (Icc (0 : ℝ) 1)) (hα_inj : InjOn α (Icc (0 : ℝ) 1))
    (hα0 : α 0 = s₁) (hα1 : α 1 = n₁) (hne : s₁ ≠ n₁)
    (hdisj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, α t ≠ (1 - u) • n₁ + u • s₁) :
    SimplePlanarLoop where
  curve := fun t => if t ≤ 1 / 2 then α (2 * t) else (2 - 2 * t) • n₁ + (2 * t - 1) • s₁
  continuous := by
    have hf1 : ContinuousOn (fun t : ℝ => α (2 * t)) (Icc 0 (1 / 2)) :=
      hα_cont.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hf2 : ContinuousOn (fun t : ℝ => (2 - 2 * t) • n₁ + (2 * t - 1) • s₁) (Icc (1 / 2) 1) :=
      (((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
        (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)).continuousOn
    have h1 : ContinuousOn (fun t => if t ≤ 1 / 2 then α (2 * t) else (2 - 2 * t) • n₁ + (2 * t - 1) • s₁) (Icc 0 (1 / 2)) :=
      hf1.congr fun t ht => ite_eq_left ht.2
    have h2 : ContinuousOn (fun t => if t ≤ 1 / 2 then α (2 * t) else (2 - 2 * t) • n₁ + (2 * t - 1) • s₁) (Icc (1 / 2) 1) :=
      hf2.congr fun t ht => by
        by_cases h : t ≤ 1 / 2
        · have heq : t = 1 / 2 := le_antisymm h ht.1
          subst heq
          simp only [ite_eq_left le_rfl]
          have h1' : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          rw [h1', hα1]
          norm_num
        · exact ite_eq_right h
    have hu : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]; exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  closes := by
    rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
    have h1 : (2 : ℝ) * 0 = 0 := by norm_num
    have h2 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    have h3 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h1, h2, h3, hα0, zero_smul, one_smul, zero_add]
  injective_Ico := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h3
    · have := hα_inj ⟨by linarith [ht₁.1], by linarith⟩ ⟨by linarith [ht₂.1], by linarith⟩ heq
      linarith
    · -- `t₁ ≤ 1/2`, `1/2 < t₂ < 1`
      have hu : 2 * t₂ - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ht₂.2]⟩
      have hseg_rew : (2 - 2 * t₂) • n₁ + (2 * t₂ - 1) • s₁ = (1 - (2 * t₂ - 1)) • n₁ + (2 * t₂ - 1) • s₁ := by
        congr 1; ring_nf
      rw [hseg_rew] at heq
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
      · -- `t₁ = 0`: `α 0 = s₁ = (1 - u) n₁ + u s₁` ⇒ `(1 - u) (n₁ - s₁) = 0`!
        have hzero : (1 - (2 * t₂ - 1)) • (n₁ - s₁) = 0 := by
          rw [mul_zero, hα0] at heq
          rw [smul_sub]
          have : (1 - (2 * t₂ - 1)) • n₁ - (1 - (2 * t₂ - 1)) • s₁ =
              ((1 - (2 * t₂ - 1)) • n₁ + (2 * t₂ - 1) • s₁) - s₁ := by module
          rw [this, ← heq, sub_self]
        rcases smul_eq_zero.mp hzero with h0 | h0
        · linarith [hu.2]
        · exact absurd (sub_eq_zero.mp h0).symm hne
      · rcases eq_or_lt_of_le h1 with rfl | ht₁_lt
        · have hzero : (2 * t₂ - 1) • (s₁ - n₁) = 0 := by
            have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
            rw [h21, hα1] at heq
            rw [smul_sub]
            have : (2 * t₂ - 1) • s₁ - (2 * t₂ - 1) • n₁ =
                ((1 - (2 * t₂ - 1)) • n₁ + (2 * t₂ - 1) • s₁) - n₁ := by module
            rw [this, ← heq, sub_self]
          rcases smul_eq_zero.mp hzero with h0 | h0
          · linarith [hu.1]
          · exact absurd (sub_eq_zero.mp h0) hne
        · exact absurd heq (hdisj (2 * t₁) ⟨by linarith, by linarith⟩ (2 * t₂ - 1) hu)
    · -- Symmetric: `1/2 < t₁ < 1`, `t₂ ≤ 1/2`
      have hu : 2 * t₁ - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ht₁.2]⟩
      have hseg_rew : (2 - 2 * t₁) • n₁ + (2 * t₁ - 1) • s₁ = (1 - (2 * t₁ - 1)) • n₁ + (2 * t₁ - 1) • s₁ := by
        congr 1; ring_nf
      rw [hseg_rew] at heq
      rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂_pos
      · have hzero : (1 - (2 * t₁ - 1)) • (n₁ - s₁) = 0 := by
          rw [mul_zero, hα0] at heq
          rw [smul_sub]
          have : (1 - (2 * t₁ - 1)) • n₁ - (1 - (2 * t₁ - 1)) • s₁ =
              ((1 - (2 * t₁ - 1)) • n₁ + (2 * t₁ - 1) • s₁) - s₁ := by module
          rw [this, heq, sub_self]
        rcases smul_eq_zero.mp hzero with h0 | h0
        · linarith [hu.2]
        · exact absurd (sub_eq_zero.mp h0).symm hne
      · rcases eq_or_lt_of_le h3 with rfl | ht₂_lt
        · have hzero : (2 * t₁ - 1) • (s₁ - n₁) = 0 := by
            have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
            rw [h21, hα1] at heq
            rw [smul_sub]
            have : (2 * t₁ - 1) • s₁ - (2 * t₁ - 1) • n₁ =
                ((1 - (2 * t₁ - 1)) • n₁ + (2 * t₁ - 1) • s₁) - n₁ := by module
            rw [this, heq, sub_self]
          rcases smul_eq_zero.mp hzero with h0 | h0
          · linarith [hu.1]
          · exact absurd (sub_eq_zero.mp h0) hne
        · exact absurd heq.symm (hdisj (2 * t₂) ⟨by linarith, by linarith⟩ (2 * t₁ - 1) hu)
    · -- Both in `(1/2, 1)`: `(2 t₁ - 2 t₂) • (s₁ - n₁) = 0`!
      have hzero : (2 * t₁ - 2 * t₂) • (s₁ - n₁) = 0 := by
        rw [smul_sub]
        have h1' : (2 * t₁ - 2 * t₂) • s₁ - (2 * t₁ - 2 * t₂) • n₁ =
            ((2 - 2 * t₁) • n₁ + (2 * t₁ - 1) • s₁) - ((2 - 2 * t₂) • n₁ + (2 * t₂ - 1) • s₁) := by
          simp only [sub_smul]; abel
        rw [h1', heq, sub_self]
      rcases smul_eq_zero.mp hzero with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0) hne

theorem simpleLoopOfArcAndSegment_trace {α : ℝ → Phase2} {s₁ n₁ : Phase2}
    (hα_cont : ContinuousOn α (Icc (0 : ℝ) 1)) (hα_inj : InjOn α (Icc (0 : ℝ) 1))
    (hα0 : α 0 = s₁) (hα1 : α 1 = n₁) (hne : s₁ ≠ n₁)
    (hdisj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, α t ≠ (1 - u) • n₁ + u • s₁) :
    (simpleLoopOfArcAndSegment hα_cont hα_inj hα0 hα1 hne hdisj).trace =
      (α '' Icc (0 : ℝ) 1) ∪ ((fun u : ℝ => (1 - u) • n₁ + u • s₁) '' Icc (0 : ℝ) 1) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only [simpleLoopOfArcAndSegment]
    split_ifs with h
    · left; exact ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · right; refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      ring_nf
  · rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      dsimp only [simpleLoopOfArcAndSegment]
      rw [ite_eq_left (by linarith [hs.2])]
      congr 1; ring
    · rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only [simpleLoopOfArcAndSegment]
        rw [ite_eq_left le_rfl]
        have : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        rw [this, hα1]; simp
      · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        dsimp only [simpleLoopOfArcAndSegment]
        rw [ite_eq_right (by linarith)]
        have h1 : 2 - 2 * ((u + 1) / 2) = 1 - u := by ring
        have h2 : 2 * ((u + 1) / 2) - 1 = u := by ring
        rw [h1, h2]

/-- **Uniqueness of the bounded component**: the bounded open set `D` in
`exists_bounded_exterior_partition` is connected! -/
theorem SimplePlanarLoop.isConnected_boundedPart (L : SimplePlanarLoop)
    {D E : Set Phase2}
    (hD_open : IsOpen D) (hE_open : IsOpen E)
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D) (hE_unbdd : ¬ Bornology.IsBounded E)
    (hE_conn : IsConnected E)
    (hD_disj_J : Disjoint D L.trace) (hE_disj_J : Disjoint E L.trace) (hDE_disj : Disjoint D E)
    (hcover : D ∪ L.trace ∪ E = Set.univ) :
    IsConnected D := by
  -- Every component `U` of `L.traceᶜ` meeting `D` is contained in `D` (since `D` is clopen in `L.traceᶜ`).
  have hcomp_in_D : ∀ p ∈ D, connectedComponentIn L.traceᶜ p ⊆ D := by
    intro p hpD
    have hp_compl : p ∈ L.traceᶜ := Set.disjoint_left.mp hD_disj_J hpD
    have hconn := (isConnected_connectedComponentIn_iff.mpr hp_compl).isPreconnected
    have hsub : connectedComponentIn L.traceᶜ p ⊆ D ∪ E := fun x hx => by
      have hmem : x ∈ D ∪ L.trace ∪ E := hcover ▸ mem_univ x
      rcases hmem with (h | h) | h
      · exact Or.inl h
      · exact absurd h (connectedComponentIn_subset L.traceᶜ p hx)
      · exact Or.inr h
    exact hconn.subset_left_of_subset_union hD_open hE_open hDE_disj hsub ⟨p, mem_connectedComponentIn hp_compl, hpD⟩
  -- Also `E = connectedComponentIn L.traceᶜ z` for any `z ∈ E` (so `frontier E = L.trace`).
  have hE_front : frontier E = L.trace := by
    obtain ⟨z, hzE⟩ := hE_conn.nonempty
    have hz_compl : z ∈ L.traceᶜ := Set.disjoint_left.mp hE_disj_J hzE
    have hE_eq : E = connectedComponentIn L.traceᶜ z := by
      refine subset_antisymm (hE_conn.isPreconnected.subset_connectedComponentIn hzE
        (fun x hx hxJ => Set.disjoint_left.mp hE_disj_J hx hxJ)) ?_
      have hconn := (isConnected_connectedComponentIn_iff.mpr hz_compl).isPreconnected
      have hsub : connectedComponentIn L.traceᶜ z ⊆ E ∪ D := fun x hx => by
        have hmem : x ∈ D ∪ L.trace ∪ E := hcover ▸ mem_univ x
        rcases hmem with (h | h) | h
        · exact Or.inr h
        · exact absurd h (connectedComponentIn_subset L.traceᶜ z hx)
        · exact Or.inl h
      exact hconn.subset_left_of_subset_union hE_open hD_open hDE_disj.symm hsub ⟨z, mem_connectedComponentIn hz_compl, hzE⟩
    rw [hE_eq]; exact L.frontier_component_eq_trace hz_compl
  -- Now prove `D` is connected: pick `p₁ ∈ D`, let `D₁ = connectedComponentIn L.traceᶜ p₁`.
  -- Show every `p₂ ∈ D` lies in `D₁`!
  obtain ⟨p₁, hp₁D⟩ := hD_ne
  let D₁ : Set Phase2 := connectedComponentIn L.traceᶜ p₁
  have hp₁_compl : p₁ ∈ L.traceᶜ := Set.disjoint_left.mp hD_disj_J hp₁D
  have hD₁_sub : D₁ ⊆ D := hcomp_in_D p₁ hp₁D
  have hD_eq_D₁ : D = D₁ := by
    refine subset_antisymm (fun p₂ hp₂D => ?_) hD₁_sub
    by_contra hp₂_notD₁
    let D₂ : Set Phase2 := connectedComponentIn L.traceᶜ p₂
    have hp₂_compl : p₂ ∈ L.traceᶜ := Set.disjoint_left.mp hD_disj_J hp₂D
    have hD₂_sub : D₂ ⊆ D := hcomp_in_D p₂ hp₂D
    have hD₁₂_disj : Disjoint D₁ D₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have heq : D₁ = D₂ := (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
      exact hp₂_notD₁ (heq ▸ mem_connectedComponentIn hp₂_compl)
    have hD₂_front : frontier D₂ = L.trace := L.frontier_component_eq_trace hp₂_compl
    have hJ_comp : IsCompact L.trace := isCompact_Icc.image_of_continuousOn L.continuous
    -- Shoot vertical rays UP and DOWN from `p₁ ∈ D₁` to first hits `n₁, s₁ ∈ L.trace`!
    let S_up : Set ℝ := {y : ℝ | p₁ 1 ≤ y ∧ mkP2 (p₁ 0) y ∈ L.trace}
    let S_dn : Set ℝ := {y : ℝ | y ≤ p₁ 1 ∧ mkP2 (p₁ 0) y ∈ L.trace}
    obtain ⟨M_D, hM_D⟩ := hD_bdd.subset_closedBall (0 : Phase2)
    have hS_up_ne : S_up.Nonempty := by
      let T_up : ℝ := max M_D 0 + |p₁ 1| + 2
      have hT_pos : 0 < T_up := by positivity
      let ray_up : Set Phase2 := (fun t : ℝ => mkP2 (p₁ 0) (p₁ 1 + t)) '' Icc (0 : ℝ) T_up
      have hend_notD : mkP2 (p₁ 0) (p₁ 1 + T_up) ∉ D := fun h => by
        have h1 : ‖mkP2 (p₁ 0) (p₁ 1 + T_up)‖ ≤ M_D := by
          simpa [mem_closedBall, dist_zero_right] using hM_D h
        have h2 : |p₁ 1 + T_up| ≤ ‖mkP2 (p₁ 0) (p₁ 1 + T_up)‖ := by
          simpa [mkP2_one, Real.norm_eq_abs] using PiLp.norm_apply_le (mkP2 (p₁ 0) (p₁ 1 + T_up)) 1
        have : p₁ 1 + T_up ≥ max M_D 0 + 2 := by linarith [neg_abs_le (p₁ 1)]
        rw [abs_of_pos (by linarith [le_max_right M_D 0])] at h2
        linarith [le_max_left M_D 0]
      by_contra hempty
      have hray_sub : ray_up ⊆ L.traceᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hJ
        exact hempty ⟨p₁ 1 + t, ⟨by linarith [ht.1], hJ⟩⟩
      have hray_conn : IsPreconnected ray_up := isPreconnected_Icc.image _
        (continuous_mkP2 continuous_const (continuous_const.add continuous_id)).continuousOn
      have hray_D₁ : ray_up ⊆ D₁ :=
        hray_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, hT_pos.le⟩, eq_of_coords rfl (by simp)⟩ hray_sub
      exact hend_notD (hD₁_sub (hray_D₁ ⟨T_up, ⟨hT_pos.le, le_rfl⟩, rfl⟩))
    have hS_dn_ne : S_dn.Nonempty := by
      let T_dn : ℝ := max M_D 0 + |p₁ 1| + 2
      have hT_pos : 0 < T_dn := by positivity
      let ray_dn : Set Phase2 := (fun t : ℝ => mkP2 (p₁ 0) (p₁ 1 - t)) '' Icc (0 : ℝ) T_dn
      have hend_notD : mkP2 (p₁ 0) (p₁ 1 - T_dn) ∉ D := fun h => by
        have h1 : ‖mkP2 (p₁ 0) (p₁ 1 - T_dn)‖ ≤ M_D := by
          simpa [mem_closedBall, dist_zero_right] using hM_D h
        have h2 : |p₁ 1 - T_dn| ≤ ‖mkP2 (p₁ 0) (p₁ 1 - T_dn)‖ := by
          simpa [mkP2_one, Real.norm_eq_abs] using PiLp.norm_apply_le (mkP2 (p₁ 0) (p₁ 1 - T_dn)) 1
        have : p₁ 1 - T_dn ≤ -(max M_D 0 + 2) := by linarith [le_abs_self (p₁ 1)]
        rw [abs_of_neg (by linarith [le_max_right M_D 0])] at h2
        linarith [le_max_left M_D 0]
      by_contra hempty
      have hray_sub : ray_dn ⊆ L.traceᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hJ
        exact hempty ⟨p₁ 1 - t, ⟨by linarith [ht.1], hJ⟩⟩
      have hray_conn : IsPreconnected ray_dn := isPreconnected_Icc.image _
        (continuous_mkP2 continuous_const (continuous_const.sub continuous_id)).continuousOn
      have hray_D₁ : ray_dn ⊆ D₁ :=
        hray_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, hT_pos.le⟩, eq_of_coords rfl (by simp)⟩ hray_sub
      exact hend_notD (hD₁_sub (hray_D₁ ⟨T_dn, ⟨hT_pos.le, le_rfl⟩, rfl⟩))
    have hvline_cont : Continuous (fun y : ℝ => mkP2 (p₁ 0) y) :=
      continuous_mkP2 continuous_const continuous_id
    have hS_up_cl : IsClosed S_up := isClosed_Ici.inter (hJ_comp.isClosed.preimage hvline_cont)
    have hS_dn_cl : IsClosed S_dn := isClosed_Iic.inter (hJ_comp.isClosed.preimage hvline_cont)
    let y_n : ℝ := sInf S_up
    let y_s : ℝ := sSup S_dn
    have hyn_mem : y_n ∈ S_up := hS_up_cl.csInf_mem hS_up_ne ⟨p₁ 1, fun _ hy => hy.1⟩
    have hys_mem : y_s ∈ S_dn := hS_dn_cl.csSup_mem hS_dn_ne ⟨p₁ 1, fun _ hy => hy.1⟩
    have hyn_gt : p₁ 1 < y_n := lt_of_le_of_ne hyn_mem.1 fun heq => hp₁_compl (by
      have : mkP2 (p₁ 0) y_n = p₁ := eq_of_coords rfl heq.symm
      exact this ▸ hyn_mem.2)
    have hys_lt : y_s < p₁ 1 := lt_of_le_of_ne hys_mem.1 fun heq => hp₁_compl (by
      have : mkP2 (p₁ 0) y_s = p₁ := eq_of_coords rfl heq
      exact this ▸ hys_mem.2)
    let s₁ : Phase2 := mkP2 (p₁ 0) y_s
    let n₁ : Phase2 := mkP2 (p₁ 0) y_n
    have hsn_ne : s₁ ≠ n₁ := fun heq => by
      have : y_s = y_n := congrArg (fun q : Phase2 => q 1) heq
      linarith
    -- The open vertical segment `V₁°` lies entirely in `D₁`!
    have hV₁_open_in_D₁ : ∀ u ∈ Ioo (0 : ℝ) 1, (1 - u) • n₁ + u • s₁ ∈ D₁ := by
      have hseg_avoid : (fun y : ℝ => mkP2 (p₁ 0) y) '' Ioo y_s y_n ⊆ L.traceᶜ := by
        rintro _ ⟨y, hy, rfl⟩ hJ
        rcases le_total (p₁ 1) y with hge | hle
        · exact not_lt_of_ge (csInf_le (s := S_up) ⟨p₁ 1, fun _ h => h.1⟩ ⟨hge, hJ⟩) hy.2
        · exact not_lt_of_ge (le_csSup (s := S_dn) ⟨p₁ 1, fun _ h => h.1⟩ ⟨hle, hJ⟩) hy.1
      have hseg_conn : IsPreconnected ((fun y : ℝ => mkP2 (p₁ 0) y) '' Ioo y_s y_n) :=
        isPreconnected_Ioo.image _ hvline_cont.continuousOn
      have hseg_D₁ : (fun y : ℝ => mkP2 (p₁ 0) y) '' Ioo y_s y_n ⊆ D₁ :=
        hseg_conn.subset_connectedComponentIn ⟨p₁ 1, ⟨hys_lt, hyn_gt⟩, eq_of_coords rfl rfl⟩ hseg_avoid
      intro u hu
      have hy_val : (1 - u) * y_n + u * y_s ∈ Ioo y_s y_n := ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      have heq : (1 - u) • n₁ + u • s₁ = mkP2 (p₁ 0) ((1 - u) * y_n + u * y_s) :=
        eq_of_coords (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n₁, s₁, mkP2_zero]; ring)
          (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n₁, s₁, mkP2_one])
      rw [heq]
      exact hseg_D₁ ⟨(1 - u) * y_n + u * y_s, hy_val, rfl⟩
    -- Split `L` at `{s₁, n₁}` into two simple arcs `A₁, A₂` and form two loops `K₁, K₂`!
    obtain ⟨α₁, α₂, hα₁_cont, hα₁_inj, hα₁0, hα₁1, hα₂_cont, hα₂_inj, hα₂0, hα₂1, hα_un, hα_in⟩ :=
      L.exists_two_arcs_between hys_mem.2 hyn_mem.2 hsn_ne
    have hdisj_α₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, α₁ t ≠ (1 - u) • n₁ + u • s₁ :=
      fun t ht u hu heq =>
        connectedComponentIn_subset L.traceᶜ p₁ (hV₁_open_in_D₁ u hu)
          (heq ▸ hα_un ▸ Or.inl ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
    have hdisj_α₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, α₂ t ≠ (1 - u) • n₁ + u • s₁ :=
      fun t ht u hu heq =>
        connectedComponentIn_subset L.traceᶜ p₁ (hV₁_open_in_D₁ u hu)
          (heq ▸ hα_un ▸ Or.inr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
    let K₁ : SimplePlanarLoop := simpleLoopOfArcAndSegment hα₁_cont hα₁_inj hα₁0 hα₁1 hsn_ne hdisj_α₁
    let K₂ : SimplePlanarLoop := simpleLoopOfArcAndSegment hα₂_cont hα₂_inj hα₂0 hα₂1 hsn_ne hdisj_α₂
    let V₁ : Set Phase2 := (fun u : ℝ => (1 - u) • n₁ + u • s₁) '' Icc (0 : ℝ) 1
    have hK₁_trace : K₁.trace = (α₁ '' Icc (0 : ℝ) 1) ∪ V₁ :=
      simpleLoopOfArcAndSegment_trace hα₁_cont hα₁_inj hα₁0 hα₁1 hsn_ne hdisj_α₁
    have hK₂_trace : K₂.trace = (α₂ '' Icc (0 : ℝ) 1) ∪ V₁ :=
      simpleLoopOfArcAndSegment_trace hα₂_cont hα₂_inj hα₂0 hα₂1 hsn_ne hdisj_α₂
    -- Show `D₂` lies in the unbounded component of BOTH `K₁.traceᶜ` and `K₂.traceᶜ`!
    have hD₂_unb : ∀ (K : SimplePlanarLoop) (α_in α_out : ℝ → Phase2),
        K.trace = (α_in '' Icc (0 : ℝ) 1) ∪ V₁ →
        (α_in '' Icc (0 : ℝ) 1) ∪ (α_out '' Icc (0 : ℝ) 1) = L.trace →
        (α_in '' Icc (0 : ℝ) 1) ∩ (α_out '' Icc (0 : ℝ) 1) = {s₁, n₁} →
        ContinuousOn α_out (Icc (0 : ℝ) 1) → InjOn α_out (Icc (0 : ℝ) 1) →
        α_out 0 = s₁ → α_out 1 = n₁ →
        ¬ Bornology.IsBounded (connectedComponentIn K.traceᶜ p₂) := by
      intro K α_in α_out hK_tr h_un h_in h_out_cont h_out_inj h_out0 h_out1
      obtain ⟨DK, EK, hDK_open, hEK_open, _, _, hDK_bdd, hEK_unbdd, hEK_conn,
        hDK_J, hEK_J, hDEK_disj, hK_cov⟩ := K.exists_bounded_exterior_partition
      have hV₁_disj_E : Disjoint V₁ E := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hxE
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact Set.disjoint_left.mp hE_disj_J hxE (by simpa using hyn_mem.2)
        · rcases eq_or_lt_of_le hu.2 with rfl | hu1
          · exact Set.disjoint_left.mp hE_disj_J hxE (by simpa using hys_mem.2)
          · exact Set.disjoint_left.mp hDE_disj (hD₁_sub (hV₁_open_in_D₁ u ⟨hu0, hu1⟩)) hxE
      have hV₁_disj_D₂ : Disjoint V₁ D₂ := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hxD₂
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact connectedComponentIn_subset L.traceᶜ p₂ hxD₂ (by simpa using hyn_mem.2)
        · rcases eq_or_lt_of_le hu.2 with rfl | hu1
          · exact connectedComponentIn_subset L.traceᶜ p₂ hxD₂ (by simpa using hys_mem.2)
          · exact Set.disjoint_left.mp hD₁₂_disj (hV₁_open_in_D₁ u ⟨hu0, hu1⟩) hxD₂
      have hE_disj_K : Disjoint E K.trace := by
        rw [hK_tr, disjoint_union_right]
        exact ⟨hE_disj_J.mono_right (h_un ▸ subset_union_left), hV₁_disj_E.symm⟩
      have hD₂_disj_K : Disjoint D₂ K.trace := by
        rw [hK_tr, disjoint_union_right]
        exact ⟨(disjoint_compl_left.mono_left (connectedComponentIn_subset L.traceᶜ p₂)).mono_right
          (h_un ▸ subset_union_left), hV₁_disj_D₂.symm⟩
      -- Since `E` is unbounded, connected, and disjoint from `K.trace`, `E ⊆ EK`!
      have hE_sub_EK : E ⊆ EK := by
        have hsub : E ⊆ EK ∪ DK := fun x hx => by
          have := hK_cov ▸ mem_univ x
          rcases this with (h | h) | h
          · exact Or.inr h
          · exact absurd h (Set.disjoint_left.mp hE_disj_K hx)
          · exact Or.inl h
        have hmeet : (E ∩ EK).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hE_DK : E ⊆ DK := fun x hx => (hsub hx).resolve_left fun hxEK => by
            have : x ∈ E ∩ EK := ⟨hx, hxEK⟩; rw [hempty] at this; exact this
          exact hE_unbdd (hDK_bdd.subset hE_DK)
        exact hE_conn.isPreconnected.subset_left_of_subset_union hEK_open hDK_open hDEK_disj.symm hsub hmeet
      -- `w := α_out (1 / 2)` avoids `K.trace` and lies in `L.trace = frontier E = frontier D₂`,
      -- so `w ∉ DK` (open, disjoint from `E ⊆ EK`), hence `w ∈ EK`, hence `D₂` meets `EK`, hence `D₂ ⊆ EK`!
      let w : Phase2 := α_out (1 / 2)
      have hw_notK : w ∉ K.trace := by
        rw [hK_tr]; rintro (h_in_mem | ⟨u, hu, heq⟩)
        · have hm : w ∈ (α_in '' Icc (0 : ℝ) 1) ∩ (α_out '' Icc (0 : ℝ) 1) :=
            ⟨h_in_mem, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
          rw [h_in] at hm
          rcases hm with h | h
          · have := h_out_inj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ (h.trans h_out0.symm)
            norm_num at this
          · have := h_out_inj ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h_out1.symm)
            norm_num at this
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · have h1 : w = n₁ := by simpa using heq.symm
            have := h_out_inj ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (h1.trans h_out1.symm)
            norm_num at this
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · have h1 : w = s₁ := by simpa using heq.symm
              have := h_out_inj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ (h1.trans h_out0.symm)
              norm_num at this
            · have hw_in : w ∈ L.trace := by rw [← h_un]; exact Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
              rw [← heq] at hw_in
              exact connectedComponentIn_subset L.traceᶜ p₁ (hV₁_open_in_D₁ u ⟨hu0, hu1⟩) hw_in
      have hw_J : w ∈ L.trace := h_un ▸ Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hw_EK : w ∈ EK := by
        have hmem : w ∈ DK ∪ K.trace ∪ EK := hK_cov ▸ mem_univ w
        rcases hmem with (hwDK | hwK) | hwEK
        · exfalso
          have hw_clE : w ∈ closure E := (hE_front ▸ hw_J).1
          obtain ⟨y, hyDK, hyE⟩ := _root_.mem_closure_iff.mp hw_clE DK hDK_open hwDK
          exact Set.disjoint_left.mp hDEK_disj hyDK (hE_sub_EK hyE)
        · exact absurd hwK hw_notK
        · exact hwEK
      have hw_clD₂ : w ∈ closure D₂ := (hD₂_front ▸ hw_J).1
      obtain ⟨y, hyEK, hyD₂⟩ := _root_.mem_closure_iff.mp hw_clD₂ EK hEK_open hw_EK
      have hEK_sub_comp : EK ⊆ connectedComponentIn K.traceᶜ p₂ := by
        have hD₂_comp : D₂ ⊆ connectedComponentIn K.traceᶜ p₂ :=
          (isConnected_connectedComponentIn_iff.mpr hp₂_compl).isPreconnected.subset_connectedComponentIn
            (mem_connectedComponentIn hp₂_compl) (fun x hx hxK => Set.disjoint_left.mp hD₂_disj_K hx hxK)
        rw [connectedComponentIn_eq (hD₂_comp hyD₂)]
        exact hEK_conn.isPreconnected.subset_connectedComponentIn hyEK
          (fun x hx hxK => Set.disjoint_left.mp hEK_J hx hxK)
      exact fun hbdd => hEK_unbdd (hbdd.subset hEK_sub_comp)
    have hp₂_unb1 := hD₂_unb K₁ α₁ α₂ hK₁_trace hα_un hα_in hα₂_cont hα₂_inj hα₂0 hα₂1
    have hp₂_unb2 := hD₂_unb K₂ α₂ α₁ hK₂_trace (by rw [union_comm, hα_un]) (by rw [inter_comm, hα_in])
      hα₁_cont hα₁_inj hα₁0 hα₁1
    -- `K₁.trace ∩ K₂.trace = V₁` is connected (convex segment)!
    have hK_inter : K₁.trace ∩ K₂.trace = V₁ := by
      rw [hK₁_trace, hK₂_trace]
      refine subset_antisymm ?_ (subset_inter subset_union_right subset_union_right)
      rintro x ⟨h1 | h1, h2 | h2⟩
      · have hmem : x ∈ (α₁ '' Icc (0 : ℝ) 1) ∩ (α₂ '' Icc (0 : ℝ) 1) := ⟨h1, h2⟩
        rw [hα_in] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [sub_self]; rfl⟩
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp; rfl⟩
      · exact h2
      · exact h1
      · exact h1
    have hV₁_preconn : IsPreconnected V₁ := isPreconnected_seg n₁ s₁
    have hp₂_notK₁₂ : p₂ ∉ K₁.trace ∪ K₂.trace := by
      rintro (h | h)
      · rw [hK₁_trace] at h
        rcases h with h | ⟨u, hu, heq⟩
        · exact hp₂_compl (hα_un ▸ Or.inl h)
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exact hp₂_compl (by simpa [← heq] using hyn_mem.2)
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exact hp₂_compl (by simpa [← heq] using hys_mem.2)
            · exact hp₂_notD₁ (heq ▸ hV₁_open_in_D₁ u ⟨hu0, hu1⟩)
      · rw [hK₂_trace] at h
        rcases h with h | ⟨u, hu, heq⟩
        · exact hp₂_compl (hα_un ▸ Or.inr h)
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exact hp₂_compl (by simpa [← heq] using hyn_mem.2)
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exact hp₂_compl (by simpa [← heq] using hys_mem.2)
            · exact hp₂_notD₁ (heq ▸ hV₁_open_in_D₁ u ⟨hu0, hu1⟩)
    have hK₁_comp : IsCompact K₁.trace := isCompact_Icc.image_of_continuousOn K₁.continuous
    have hK₂_comp : IsCompact K₂.trace := isCompact_Icc.image_of_continuousOn K₂.continuous
    have hunb_union := janiszewski_unbounded hK₁_comp hK₂_comp (hK_inter ▸ hV₁_preconn)
      hp₂_notK₁₂ hp₂_unb1 hp₂_unb2
    have hJ_sub_K₁₂ : L.trace ⊆ K₁.trace ∪ K₂.trace := by
      rw [← hα_un, hK₁_trace, hK₂_trace]
      exact union_subset (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_right)
    have hsub_D₂ : connectedComponentIn (K₁.trace ∪ K₂.trace)ᶜ p₂ ⊆ D₂ :=
      connectedComponentIn_mono p₂ (compl_subset_compl.mpr hJ_sub_K₁₂)
    exact hunb_union ((hD_bdd.subset hD₂_sub).subset hsub_D₂)
  rw [hD_eq_D₁]
  exact isConnected_connectedComponentIn_iff.mpr hp₁_compl

/-! ## 5. Link 6: `interior ⊆ convexHull ℝ L.trace` and Capstone Jordan Curve Theorem -/

/-- Any open set `D ⊆ closure C` in `Phase2` where `C` is convex satisfies `D ⊆ C`
(elementary 2D Cramer's rule on a small perturbed equilateral triangle inside `D`). -/
theorem open_subset_convex_of_subset_closure {D C : Set Phase2}
    (hD_open : IsOpen D) (hC_conv : Convex ℝ C) (hsub : D ⊆ closure C) :
    D ⊆ C := by
  intro x hxD
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open x hxD
  let e₀ : Phase2 := WithLp.toLp 2 ![r / 2, 0]
  let e₁ : Phase2 := WithLp.toLp 2 ![0, r / 2]
  let e₂ : Phase2 := WithLp.toLp 2 ![-(r / 2), -(r / 2)]
  have hmem_ball : ∀ e : Phase2, ‖e‖ < r → x + e ∈ closure C := fun e he =>
    hsub (hr_sub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact he))
  have he₀_norm : ‖e₀‖ < r := by
    have hsq : ‖e₀‖ ^ 2 = (r / 2) ^ 2 := by simpa [e₀, sq] using norm_sq_coords e₀
    nlinarith [norm_nonneg e₀]
  have he₁_norm : ‖e₁‖ < r := by
    have hsq : ‖e₁‖ ^ 2 = (r / 2) ^ 2 := by simpa [e₁, sq] using norm_sq_coords e₁
    nlinarith [norm_nonneg e₁]
  have he₂_norm : ‖e₂‖ < r := by
    have hsq : ‖e₂‖ ^ 2 = (-(r / 2)) ^ 2 + (-(r / 2)) ^ 2 := by simpa [e₂, sq] using norm_sq_coords e₂
    nlinarith [norm_nonneg e₂]
  have hε_pos : 0 < r / 10 := by linarith
  obtain ⟨c₀, hc₀C, hc₀_dist⟩ := Metric.mem_closure_iff.mp (hmem_ball e₀ he₀_norm) (r / 10) hε_pos
  obtain ⟨c₁, hc₁C, hc₁_dist⟩ := Metric.mem_closure_iff.mp (hmem_ball e₁ he₁_norm) (r / 10) hε_pos
  obtain ⟨c₂, hc₂C, hc₂_dist⟩ := Metric.mem_closure_iff.mp (hmem_ball e₂ he₂_norm) (r / 10) hε_pos
  let u₀ : Phase2 := c₀ - x
  let u₁ : Phase2 := c₁ - x
  let u₂ : Phase2 := c₂ - x
  have hcoord_close : ∀ (c e : Phase2) (i : Fin 2), dist (x + e) c < r / 10 →
      |(c - x) i - e i| < r / 10 := by
    intro c e i hd
    have h1 : |(c - x) i - e i| ≤ ‖(c - x) - e‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le ((c - x) - e) i
    have h2 : ‖(c - x) - e‖ = dist (x + e) c := by
      rw [dist_comm, dist_eq_norm]; congr 1; abel
    linarith
  have hu₀0 := abs_lt.mp (hcoord_close c₀ e₀ 0 hc₀_dist)
  have hu₀1 := abs_lt.mp (hcoord_close c₀ e₀ 1 hc₀_dist)
  have hu₁0 := abs_lt.mp (hcoord_close c₁ e₁ 0 hc₁_dist)
  have hu₁1 := abs_lt.mp (hcoord_close c₁ e₁ 1 hc₁_dist)
  have hu₂0 := abs_lt.mp (hcoord_close c₂ e₂ 0 hc₂_dist)
  have hu₂1 := abs_lt.mp (hcoord_close c₂ e₂ 1 hc₂_dist)
  change -(r / 10) < u₀ 0 - r / 2 ∧ u₀ 0 - r / 2 < r / 10 at hu₀0
  change -(r / 10) < u₀ 1 - 0 ∧ u₀ 1 - 0 < r / 10 at hu₀1
  change -(r / 10) < u₁ 0 - 0 ∧ u₁ 0 - 0 < r / 10 at hu₁0
  change -(r / 10) < u₁ 1 - r / 2 ∧ u₁ 1 - r / 2 < r / 10 at hu₁1
  change -(r / 10) < u₂ 0 - (-(r / 2)) ∧ u₂ 0 - (-(r / 2)) < r / 10 at hu₂0
  change -(r / 10) < u₂ 1 - (-(r / 2)) ∧ u₂ 1 - (-(r / 2)) < r / 10 at hu₂1
  let d₀ : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  let d₁ : ℝ := u₂ 0 * u₀ 1 - u₂ 1 * u₀ 0
  let d₂ : ℝ := u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; nlinarith
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; nlinarith
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; nlinarith
  let S : ℝ := d₀ + d₁ + d₂
  have hS_pos : 0 < S := by positivity
  let w₀ : ℝ := d₀ / S
  let w₁ : ℝ := d₁ / S
  let w₂ : ℝ := d₂ / S
  have hw_sum : w₀ + w₁ + w₂ = 1 := by
    dsimp only [w₀, w₁, w₂, S]; field_simp
  have hcomb : w₀ • c₀ + w₁ • c₁ + w₂ • c₂ = x := by
    have hcr : d₀ • u₀ + d₁ • u₁ + d₂ • u₂ = 0 := by
      ext i; fin_cases i
      · show d₀ * u₀ 0 + d₁ * u₁ 0 + d₂ * u₂ 0 = 0; dsimp only [d₀, d₁, d₂]; ring
      · show d₀ * u₀ 1 + d₁ * u₁ 1 + d₂ * u₂ 1 = 0; dsimp only [d₀, d₁, d₂]; ring
    have hzero : w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = 0 := by
      have : w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = S⁻¹ • (d₀ • u₀ + d₁ • u₁ + d₂ • u₂) := by
        dsimp only [w₀, w₁, w₂]
        simp only [div_eq_inv_mul, smul_add, smul_smul]
      rw [this, hcr, smul_zero]
    have hrew : w₀ • c₀ + w₁ • c₁ + w₂ • c₂ - x = w₀ • u₀ + w₁ • u₁ + w₂ • u₂ := by
      dsimp only [u₀, u₁, u₂]
      have hx_sum : x = (w₀ + w₁ + w₂) • x := by rw [hw_sum, one_smul]
      conv_lhs => rw [hx_sum]
      simp only [add_smul, smul_sub]
      abel
    exact sub_eq_zero.mp (hrew.trans hzero)
  have hw01_pos : 0 < w₀ + w₁ := by dsimp only [w₀, w₁]; positivity
  have h12 : (w₀ / (w₀ + w₁)) • c₀ + (w₁ / (w₀ + w₁)) • c₁ ∈ C :=
    hC_conv hc₀C hc₁C (by positivity) (by positivity) (by field_simp)
  have hfinal : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • c₀ + (w₁ / (w₀ + w₁)) • c₁) + w₂ • c₂ ∈ C :=
    hC_conv h12 hc₂C hw01_pos.le (by positivity) (by linarith)
  have heq : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • c₀ + (w₁ / (w₀ + w₁)) • c₁) + w₂ • c₂ = x := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw01_pos.ne', mul_div_cancel₀ _ hw01_pos.ne']
    exact hcomb
  exact heq ▸ hfinal

/-- **Convex-hull containment**: the bounded Jordan interior `D` lies inside `convexHull ℝ L.trace`. -/
theorem SimplePlanarLoop.interior_subset_convexHull (L : SimplePlanarLoop)
    {D E : Set Phase2}
    (hD_open : IsOpen D) (hE_open : IsOpen E)
    (hE_conn : IsConnected E) (hE_unbdd : ¬ Bornology.IsBounded E)
    (hE_disj_J : Disjoint E L.trace) (hDE_disj : Disjoint D E)
    (hcover : D ∪ L.trace ∪ E = Set.univ) :
    D ⊆ convexHull ℝ L.trace := by
  let C : Set Phase2 := convexHull ℝ L.trace
  let C_cl : Set Phase2 := closure C
  have hJ_comp : IsCompact L.trace := isCompact_Icc.image_of_continuousOn L.continuous
  have hC_bdd : Bornology.IsBounded C := by
    obtain ⟨R, hR⟩ := hJ_comp.isBounded.subset_closedBall (0 : Phase2)
    exact (isBounded_closedBall (x := (0 : Phase2)) (r := R)).subset
      (convexHull_min hR (convex_closedBall (0 : Phase2) R))
  have hC_cl_comp : IsCompact C_cl :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hC_bdd.closure
  have hC_cl_conv : Convex ℝ C_cl := (convex_convexHull ℝ L.trace).closure
  have hC_cl_ne : C_cl.Nonempty :=
    ⟨L.curve 0, subset_closure (subset_convexHull ℝ L.trace ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)⟩
  -- Every `x ∉ C_cl` escapes to infinity along a ray missing `C_cl ⊇ L.trace`, hence lies in `E`!
  have hD_sub_cl : D ⊆ C_cl := by
    intro x hxD
    by_contra hx_notC
    obtain ⟨c₀, hc₀, hc₀_min⟩ := hC_cl_comp.exists_isMinOn hC_cl_ne
      (continuous_const.dist continuous_id).continuousOn
    let v : Phase2 := x - c₀
    have hv_ne : v ≠ 0 := fun h => hx_notC (by rw [sub_eq_zero.mp h]; exact hc₀)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    -- Variational inequality: `∀ c ∈ C_cl, ⟪v, c - c₀⟫_ℝ ≤ 0`.
    have hvar : ∀ c ∈ C_cl, ⟪v, c - c₀⟫_ℝ ≤ 0 := by
      intro c hc
      by_contra hgt
      push Not at hgt
      let w : Phase2 := c - c₀
      have hw_pos : 0 < ‖w‖ ^ 2 := by
        have hw_ne : w ≠ 0 := fun h => by dsimp only [w] at h; rw [h, inner_zero_right] at hgt; linarith
        exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
      let t : ℝ := min (1 / 2) (⟪v, w⟫_ℝ / ‖w‖ ^ 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgt hw_pos)
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let z : Phase2 := (1 - t) • c₀ + t • c
      have hzC : z ∈ C_cl := hC_cl_conv hc₀ hc (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
      have hmin : ‖v‖ ≤ ‖x - z‖ := by
        have h1 : dist x c₀ ≤ dist x z := hc₀_min hzC
        rwa [dist_eq_norm, dist_eq_norm] at h1
      have hxz : x - z = v - t • w := by
        dsimp only [z, v, w]; rw [sub_smul, one_smul, smul_sub]; abel
      have hsq : ‖x - z‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * ⟪v, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
        rw [hxz, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        ring
      have htw : t * ‖w‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
        have ht2 : t ≤ ⟪v, w⟫_ℝ / ‖w‖ ^ 2 := min_le_right _ _
        exact (le_div_iff₀ hw_pos).mp ht2
      have hlt_sq : ‖x - z‖ ^ 2 < ‖v‖ ^ 2 := by
        rw [hsq]
        nlinarith
      nlinarith [norm_nonneg (x - z), norm_nonneg v]
    -- The ray `x + s • v` (`s ≥ 0`) avoids `C_cl ⊇ L.trace` and is unbounded!
    let ray : Set Phase2 := (fun s : ℝ => x + s • v) '' Ici (0 : ℝ)
    have hray_avoid : Disjoint ray L.trace := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hJ
      have hC_mem : x + s • v ∈ C_cl := subset_closure (subset_convexHull ℝ L.trace hJ)
      have hle := hvar (x + s • v) hC_mem
      have hsub : (x + s • v) - c₀ = (1 + s) • v := by
        dsimp only [v]; rw [add_smul, one_smul]; abel
      rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hs0 : (0 : ℝ) ≤ s := hs
      have hpos : 0 < (1 + s) * ‖v‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hv_pos)
      linarith
    have hray_conn : IsConnected ray :=
      isConnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hray_unbdd : ¬ Bornology.IsBounded ray := by
      intro hbdd
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : Phase2)
      let s_big : ℝ := (max M 0 + ‖x‖ + 1) / ‖v‖
      have hs_nn : 0 ≤ s_big := by positivity
      have h1 : ‖x + s_big • v‖ ≤ M := by
        simpa [mem_closedBall, dist_zero_right] using hM ⟨s_big, hs_nn, rfl⟩
      have h2 : ‖s_big • v‖ = max M 0 + ‖x‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs_nn]; dsimp only [s_big]; field_simp
      have h3 : ‖s_big • v‖ - ‖x‖ ≤ ‖x + s_big • v‖ := by
        have := norm_sub_norm_le (s_big • v) (-x)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith [le_max_left M 0]
    obtain ⟨U_unb, _, hU_conn, _, hU_disj, hU_max⟩ := exists_unique_unbounded_component hJ_comp
    have hray_U : ray ⊆ U_unb := hU_max ray hray_conn hray_avoid hray_unbdd
    have hE_U : E ⊆ U_unb := hU_max E hE_conn hE_disj_J hE_unbdd
    have hx_U : x ∈ U_unb := hray_U ⟨0, mem_Ici.mpr le_rfl, by simp⟩
    obtain ⟨z, hzE⟩ := hE_conn.nonempty
    have hU_sub : U_unb ⊆ D ∪ E := fun y hy => by
      have := hcover ▸ mem_univ y
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact absurd h (Set.disjoint_left.mp hU_disj hy)
      · exact Or.inr h
    obtain ⟨w, _, hwD, hwE⟩ := hU_conn.isPreconnected D E hD_open hE_open hU_sub ⟨x, hx_U, hxD⟩ ⟨z, hE_U hzE, hzE⟩
    exact Set.disjoint_left.mp hDE_disj hwD hwE
  exact open_subset_convex_of_subset_closure hD_open (convex_convexHull ℝ L.trace) hD_sub_cl

/-- **The Jordan Curve Theorem (`SimplePlanarLoop.JordanSeparationTarget`)**:
every simple closed planar curve `L` separates `Phase2 \ L.trace` into a unique nonempty open
connected bounded `interior ⊆ convexHull ℝ L.trace` and a unique nonempty open connected unbounded
`exterior`, with common frontier `L.trace`. -/
theorem jordanSeparationTarget : SimplePlanarLoop.JordanSeparationTarget := by
  intro L
  obtain ⟨D, E, hD_open, hE_open, hD_ne, hE_ne, hD_bdd, hE_unbdd, hE_conn,
    hD_disj_J, hE_disj_J, hDE_disj, hcover⟩ := L.exists_bounded_exterior_partition
  have hD_conn : IsConnected D := L.isConnected_boundedPart hD_open hE_open hD_ne hD_bdd
    hE_unbdd hE_conn hD_disj_J hE_disj_J hDE_disj hcover
  have hD_front : frontier D = L.trace := by
    obtain ⟨p, hpD⟩ := hD_ne
    have hp_compl : p ∈ L.traceᶜ := Set.disjoint_left.mp hD_disj_J hpD
    have hD_eq : D = connectedComponentIn L.traceᶜ p := by
      refine subset_antisymm (hD_conn.isPreconnected.subset_connectedComponentIn hpD
        (fun x hx hxJ => Set.disjoint_left.mp hD_disj_J hx hxJ)) ?_
      have hconn := (isConnected_connectedComponentIn_iff.mpr hp_compl).isPreconnected
      have hsub : connectedComponentIn L.traceᶜ p ⊆ D ∪ E := fun x hx => by
        have := hcover ▸ mem_univ x
        rcases this with (h | h) | h
        · exact Or.inl h
        · exact absurd h (connectedComponentIn_subset L.traceᶜ p hx)
        · exact Or.inr h
      exact hconn.subset_left_of_subset_union hD_open hE_open hDE_disj hsub ⟨p, mem_connectedComponentIn hp_compl, hpD⟩
    rw [hD_eq]; exact L.frontier_component_eq_trace hp_compl
  have hE_front : frontier E = L.trace := by
    obtain ⟨z, hzE⟩ := hE_ne
    have hz_compl : z ∈ L.traceᶜ := Set.disjoint_left.mp hE_disj_J hzE
    have hE_eq : E = connectedComponentIn L.traceᶜ z := by
      refine subset_antisymm (hE_conn.isPreconnected.subset_connectedComponentIn hzE
        (fun x hx hxJ => Set.disjoint_left.mp hE_disj_J hx hxJ)) ?_
      have hconn := (isConnected_connectedComponentIn_iff.mpr hz_compl).isPreconnected
      have hsub : connectedComponentIn L.traceᶜ z ⊆ E ∪ D := fun x hx => by
        have := hcover ▸ mem_univ x
        rcases this with (h | h) | h
        · exact Or.inr h
        · exact absurd h (connectedComponentIn_subset L.traceᶜ z hx)
        · exact Or.inl h
      exact hconn.subset_left_of_subset_union hE_open hD_open hDE_disj.symm hsub ⟨z, mem_connectedComponentIn hz_compl, hzE⟩
    rw [hE_eq]; exact L.frontier_component_eq_trace hz_compl
  have hD_conv : D ⊆ convexHull ℝ L.trace :=
    L.interior_subset_convexHull hD_open hE_open hE_conn hE_unbdd hE_disj_J hDE_disj hcover
  exact ⟨{
    interior := D
    exterior := E
    interior_open := hD_open
    exterior_open := hE_open
    interior_nonempty := hD_ne
    exterior_nonempty := hE_ne
    interior_connected := hD_conn
    exterior_connected := hE_conn
    interior_bounded := hD_bdd
    exterior_unbounded := hE_unbdd
    disjoint_interior_trace := hD_disj_J
    disjoint_exterior_trace := hE_disj_J
    disjoint_components := hDE_disj
    cover := hcover
    frontier_interior := hD_front
    frontier_exterior := hE_front
    interior_subset_convexHull := hD_conv
  }⟩

end Planar
end CRNT
