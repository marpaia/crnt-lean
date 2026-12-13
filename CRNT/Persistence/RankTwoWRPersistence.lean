import CRNT.Persistence.TwoSpeciesEndotactic
import CRNT.Persistence.DisguisedToricPersistence
import CRNT.Persistence.WeaklyReversibleFloor
import CRNT.Dynamics.SingleLinkageGAC

/-!
# Active-Species Reduction, Rank-Two Weakly Reversible Persistence, and All-Dimension Complex-Balanced GAC

This module closes the remaining published unconditional persistence and global-attraction classes
for `D12` in arbitrary ambient species dimension `S`, while keeping the open unbounded higher-rank
(`s ≥ 3`, `ℓ ≥ 2`) Persistence Conjecture cleanly separated:

1. **Active-species reduction to `Fin 2`** (`activeSpecies_card_le_two_weaklyReversible_confined_varK`,
   `activeSpecies_card_le_two_weaklyReversible_structurallyPersistent`):
   For any finite species set `S` (arbitrary `|S| = n`) and any weakly reversible mass-action CRN `N`
   having at most 2 dynamically active species (`(N.activeSpecies).card ≤ 2`, with all remaining
   species acting as conserved catalysts / buffered species), freezing the inactive species at their
   constant positive values `x₀ s > 0` produces a weakly reversible 2-species mass-action system on
   `Fin 2` with identical dynamics on the active coordinates.  Applying
   `twoSpecies_endotacticStd_confined_varK` yields unconditional variable-`k` confinement, forward
   boundedness, uniform positive lower floor, and `N.StructurallyPersistent` without conservativity,
   subconservativity, single-linkage, or deficiency-zero hypotheses.

2. **Unconditional Global Attractor Conjecture in arbitrary dimension**
   (`complexBalanced_gac_unconditional`):
   Combines `complexBalanced_persistentFrom` (Horn–Jackson relative entropy + weakly reversible
   floor in arbitrary dimension) with `gac_of_persistent`, proving the Global Attractor Conjecture
   for all complex-balanced mass-action systems in arbitrary stoichiometric dimension (subsuming
   Pantea 2012 for `dim S ≤ 3`, Anderson 2011 for single linkage class, and Craciun–Nazarov–Pantea
   2013 for 2 species).

3. **Concrete 3-species, rank-2, non-conservative, non-subconservative, `δ = 1`, 2-linkage-class
   instantiation** (`ThreeSpeciesRankTwoCatalyticExample`):
   The catalytic network on `{A, B, E}` with reactions `E ⇌ A + E`, `E ⇌ B + E`, and
   `2A + E ⇌ A + B + E` (`|S| = 3`, `stoichRank = 2`, `δ = 1`, `ℓ = 2`, neither conservative nor
   subconservative), proved unconditionally `StructurallyPersistent` for all positive rate vectors.

Nothing here is an axiom or a `sorry`.
-/

open Set Finset Filter Topology
open scoped NNReal

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Active species and conservation of inactive species -/

/-- The finite set of dynamically active species: those species whose net stoichiometry is nonzero
in at least one reaction of `N`. -/
noncomputable def activeSpecies (N : Network S) : Finset S :=
  Finset.univ.filter fun s => ∃ r : N.R, N.reactionVector r s ≠ 0

/-- Every reaction leaves every inactive species unchanged. -/
theorem reactionVector_eq_zero_of_not_mem_activeSpecies (N : Network S) {s : S}
    (hs : s ∉ N.activeSpecies) (r : N.R) : N.reactionVector r s = 0 := by
  by_contra hne
  exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, r, hne⟩)

/-- The mass-action vector field vanishes identically on every inactive species. -/
theorem massActionVectorField_eq_zero_of_not_mem_activeSpecies (N : Network S)
    (κ : N.RateConstants) (x : Concentration S) {s : S} (hs : s ∉ N.activeSpecies) :
    N.massActionVectorField κ x s = 0 := by
  unfold massActionVectorField
  exact Finset.sum_eq_zero fun r _ => by
    rw [N.reactionVector_eq_zero_of_not_mem_activeSpecies hs r, mul_zero]

/-- Along any time-varying mass-action forward solution `Γ`, every inactive species remains
identically equal to its initial concentration `Γ 0 s`. -/
theorem inactiveSpecies_const_along_solution (N : Network S) (κ : ℝ → N.RateConstants)
    {Γ : ℝ → Concentration S}
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField (κ t) (Γ t)) t)
    {s : S} (hs : s ∉ N.activeSpecies) {t : ℝ} (ht : 0 ≤ t) :
    Γ t s = Γ 0 s := by
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (fun u => Γ u s) 0 τ := fun τ hτ => by
    have h := (hasDerivAt_pi.mp (hsol τ hτ.1)) s
    rwa [N.massActionVectorField_eq_zero_of_not_mem_activeSpecies (κ τ) (Γ τ) hs] at h
  by_cases ht0 : t = 0
  · subst ht0; rfl
  · have htpos : (0 : ℝ) < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => Γ u s) (fun _ => 0) htpos
      (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hderiv τ (Ioo_subset_Icc_self hτ))
    have hnum : Γ t s - Γ 0 s = 0 := by
      have hne : t - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt htpos)
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    exact sub_eq_zero.mp hnum

/-! ## 2. Projection onto `Fin 2` when `|activeSpecies| ≤ 2` -/

omit [Fintype S] in
/-- Whenever a finite set `A : Finset S` has cardinality at most `2`, there exists a partial
injection `proj : Fin 2 → Option S` whose image is exactly `A`. -/
theorem exists_fin2_cover_of_card_le_two {A : Finset S} (hcard : A.card ≤ 2) :
    ∃ (proj : Fin 2 → Option S),
      (∀ q₁ q₂ : Fin 2, ∀ s : S, proj q₁ = some s → proj q₂ = some s → q₁ = q₂) ∧
      (∀ s ∈ A, ∃ q : Fin 2, proj q = some s) ∧
      (∀ q : Fin 2, ∀ s : S, proj q = some s → s ∈ A) := by
  classical
  rcases Nat.le_succ_iff.mp hcard with hle1 | hcard2
  · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
    · have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      refine ⟨fun _ => none, fun _ _ _ h => by simp at h, fun s hs => by simp [hA] at hs,
        fun _ _ h => by simp at h⟩
    · obtain ⟨s₀, hA⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨fun q => if q = 0 then some s₀ else none, ?_, ?_, ?_⟩
      · intro q₁ q₂ s h1 h2
        fin_cases q₁ <;> fin_cases q₂ <;> simp at h1 h2 ⊢
      · intro s hs
        rw [hA, Finset.mem_singleton] at hs
        exact ⟨0, by simp [hs]⟩
      · intro q s hq
        fin_cases q <;> simp at hq
        rw [hA, Finset.mem_singleton]; exact hq.symm
  · obtain ⟨s₀, s₁, hne, hA⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨fun q => if q = 0 then some s₀ else some s₁, ?_, ?_, ?_⟩
    · intro q₁ q₂ s h1 h2
      fin_cases q₁ <;> fin_cases q₂ <;> simp at h1 h2 ⊢
      · exact absurd (h1.trans h2.symm) hne
      · exact absurd (h2.trans h1.symm) hne
    · intro s hs
      rw [hA, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · intro q s hq
      fin_cases q <;> simp at hq <;> rw [hA, Finset.mem_insert, Finset.mem_singleton]
      · exact Or.inl hq.symm
      · exact Or.inr hq.symm

/-- Restrict a complex `c : Complex S` along a partial slot map `proj : Fin 2 → Option S`. -/
def restrictComplexFin2 (proj : Fin 2 → Option S) (c : Complex S) : Complex (Fin 2) :=
  fun q => match proj q with
    | some s => c s
    | none => 0

/-- Reduced 2-species network induced by `proj : Fin 2 → Option S` (same reaction index type `N.R`,
projecting every complex to the active slots in `Fin 2`). -/
def reducedNetworkFin2 (N : Network S) (proj : Fin 2 → Option S) : Network (Fin 2) where
  R := N.R
  decEqR := N.decEqR
  fintypeR := N.fintypeR
  reaction := fun r =>
    ⟨restrictComplexFin2 proj (N.reaction r).source,
     restrictComplexFin2 proj (N.reaction r).target⟩

/-- Weak reversibility is preserved by `reducedNetworkFin2`. -/
theorem weaklyReversible_reducedNetworkFin2 (N : Network S) (proj : Fin 2 → Option S)
    (hwr : N.WeaklyReversible) : (N.reducedNetworkFin2 proj).WeaklyReversible := by
  have hmap : ∀ c₁ c₂ : Complex S, N.Reaches c₁ c₂ →
      (N.reducedNetworkFin2 proj).Reaches (restrictComplexFin2 proj c₁) (restrictComplexFin2 proj c₂) := by
    intro c₁ c₂ hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b d _ hstep ih =>
      obtain ⟨r', hr's, hr't⟩ := hstep
      refine Relation.ReflTransGen.tail ih ⟨r', ?_, ?_⟩
      · change restrictComplexFin2 proj (N.reaction r').source = restrictComplexFin2 proj b
        rw [hr's]
      · change restrictComplexFin2 proj (N.reaction r').target = restrictComplexFin2 proj d
        rw [hr't]
  intro r
  exact hmap (N.reaction r).target (N.reaction r).source (hwr r)

/-- Effective rate constants on `N.reducedNetworkFin2 proj` obtained by absorbing the positive
concentrations `x₀ s > 0` of all inactive species `s ∉ N.activeSpecies`. -/
noncomputable def reducedRateConstantsFin2 (N : Network S) (proj : Fin 2 → Option S)
    (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    (N.reducedNetworkFin2 proj).RateConstants where
  k := fun r => κ.k r * ∏ s ∈ (Finset.univ \ N.activeSpecies), x₀ s ^ ((N.reaction r).source s)
  positive := fun r =>
    mul_pos (κ.positive r)
      (Finset.prod_pos fun s _ => pow_pos (hx₀ s) _)

/-- Lifting a concentration `x : Concentration S` to `Concentration (Fin 2)` via `proj` (filling
unused slots with `1`). -/
def liftConcFin2 (proj : Fin 2 → Option S) (x : Concentration S) : Concentration (Fin 2) :=
  fun q => match proj q with
    | some s => x s
    | none => 1

/-- Monomial factorization: when `x` agrees with `x₀` on all inactive species, the full mass-action
rate of reaction `r` in `N` equals the reduced mass-action rate of `r` in `N.reducedNetworkFin2 proj`
evaluated at `liftConcFin2 proj x`. -/
theorem massActionRate_eq_reduced (N : Network S) (proj : Fin 2 → Option S)
    (hinj : ∀ q₁ q₂ : Fin 2, ∀ s : S, proj q₁ = some s → proj q₂ = some s → q₁ = q₂)
    (hcov : ∀ s ∈ N.activeSpecies, ∃ q : Fin 2, proj q = some s)
    (hsub : ∀ q : Fin 2, ∀ s : S, proj q = some s → s ∈ N.activeSpecies)
    (κ : N.RateConstants) {x₀ x : Concentration S} (hx₀ : x₀.Positive)
    (hconst : ∀ s, s ∉ N.activeSpecies → x s = x₀ s) (r : N.R) :
    N.massActionRate κ r x =
      (N.reducedNetworkFin2 proj).massActionRate
        (N.reducedRateConstantsFin2 proj κ hx₀) r (liftConcFin2 proj x) := by
  unfold massActionRate Complex.massActionMonomial reducedRateConstantsFin2 reducedNetworkFin2
  dsimp only
  rw [mul_assoc]
  congr 1
  have hsplit : (∏ s : S, x s ^ (N.reaction r).source s) =
      (∏ s ∈ N.activeSpecies, x s ^ (N.reaction r).source s) *
      (∏ s ∈ Finset.univ \ N.activeSpecies, x s ^ (N.reaction r).source s) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hsplit, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun s hs => by rw [hconst s (Finset.mem_sdiff.mp hs).2]
  · let A_used : Finset (Fin 2) := Finset.univ.filter fun q => (proj q).isSome
    have hprod_fin2 : (∏ q : Fin 2, liftConcFin2 proj x q ^ restrictComplexFin2 proj (N.reaction r).source q) =
        ∏ q ∈ A_used, liftConcFin2 proj x q ^ restrictComplexFin2 proj (N.reaction r).source q := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hq => ?_
      have hnone : proj q = none := by
        simp only [A_used, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
          not_not] at hq
        exact hq
      simp [liftConcFin2, restrictComplexFin2, hnone]
    rw [hprod_fin2]
    symm
    refine Finset.prod_bij (fun (q : Fin 2) (hq : q ∈ A_used) =>
        Option.get (proj q) (Finset.mem_filter.mp hq).2) ?_ ?_ ?_ ?_
    · intro q hq
      have hsome : (proj q).isSome := (Finset.mem_filter.mp hq).2
      exact hsub q _ (Option.some_get hsome).symm
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : proj q₁ = some (Option.get (proj q₁) (Finset.mem_filter.mp hq₁).2) :=
        (Option.some_get (Finset.mem_filter.mp hq₁).2).symm
      have h2 : proj q₂ = some (Option.get (proj q₂) (Finset.mem_filter.mp hq₂).2) :=
        (Option.some_get (Finset.mem_filter.mp hq₂).2).symm
      rw [heq] at h1
      exact hinj q₁ q₂ _ h1 h2
    · intro s hs
      obtain ⟨q, hq⟩ := hcov s hs
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by simp [hq]⟩, ?_⟩
      simp [hq]
    · intro q hq
      have hsome : (proj q).isSome := (Finset.mem_filter.mp hq).2
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
      simp only [liftConcFin2, restrictComplexFin2]
      have hget : (proj q).get (Finset.mem_filter.mp hq).2 = s := by
        simp [hs]
      rw [hget, hs]

/-- **Unconditional variable-`k` confinement for weakly reversible CRNs with at most 2 active species**
in arbitrary ambient species dimension `S`. -/
theorem activeSpecies_card_le_two_weaklyReversible_confined_varK (N : Network S)
    (hwr : N.WeaklyReversible) (hact : N.activeSpecies.card ≤ 2)
    (κ : ℝ → N.RateConstants) {ε : ℝ} (hε : 0 < ε)
    (hκ : ∀ t r, ε ≤ (κ t).k r ∧ (κ t).k r ≤ 1 / ε)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ η B, 0 < η ∧ ∀ γ : ℝ → Concentration S, γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField (κ t) (γ t)) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ s, η ≤ γ t s ∧ γ t s ≤ B := by
  obtain ⟨proj, hinj, hcov, hsub⟩ := exists_fin2_cover_of_card_le_two hact
  let N2 : Network (Fin 2) := N.reducedNetworkFin2 proj
  have hwr2 : N2.WeaklyReversible := N.weaklyReversible_reducedNetworkFin2 proj hwr
  let κ2 : ℝ → N2.RateConstants := fun t => N.reducedRateConstantsFin2 proj (κ t) hx₀
  let x₀2 : Concentration (Fin 2) := liftConcFin2 proj x₀
  have hx₀2_pos : x₀2.Positive := fun q => by
    dsimp only [x₀2, liftConcFin2]
    cases h : proj q with
    | none => exact one_pos
    | some s => exact hx₀ s
  let factor : N.R → ℝ := fun r => ∏ s ∈ (Finset.univ \ N.activeSpecies), x₀ s ^ ((N.reaction r).source s)
  have hfactor_pos : ∀ r : N.R, 0 < factor r := fun r =>
    Finset.prod_pos fun s _ => pow_pos (hx₀ s) _
  let M_fac : ℝ := (∑ r : N.R, factor r) + (∑ r : N.R, 1 / factor r) + 1
  have hM_ge1 : 1 ≤ M_fac := by
    have h1 : 0 ≤ ∑ r : N.R, factor r := Finset.sum_nonneg fun r _ => (hfactor_pos r).le
    have h2 : 0 ≤ ∑ r : N.R, 1 / factor r := Finset.sum_nonneg fun r _ => (one_div_pos.mpr (hfactor_pos r)).le
    linarith
  have hfac_upper : ∀ r : N.R, factor r ≤ M_fac := fun r => by
    have h1 : factor r ≤ ∑ r' : N.R, factor r' :=
      Finset.single_le_sum (fun r' _ => (hfactor_pos r').le) (Finset.mem_univ r)
    have h2 : 0 ≤ ∑ r' : N.R, 1 / factor r' :=
      Finset.sum_nonneg fun r' _ => (one_div_pos.mpr (hfactor_pos r')).le
    linarith
  have hfac_lower : ∀ r : N.R, 1 / M_fac ≤ factor r := fun r => by
    have h1 : 1 / factor r ≤ ∑ r' : N.R, 1 / factor r' :=
      Finset.single_le_sum (fun r' _ => (one_div_pos.mpr (hfactor_pos r')).le) (Finset.mem_univ r)
    have h2 : 0 ≤ ∑ r' : N.R, factor r' :=
      Finset.sum_nonneg fun r' _ => (hfactor_pos r').le
    have hle : 1 / factor r ≤ M_fac := by linarith
    rw [div_le_iff₀ (by linarith : 0 < M_fac)]
    have := (div_le_iff₀ (hfactor_pos r)).mp hle
    linarith
  let ε' : ℝ := min ε 1 / M_fac
  have hε'_pos : 0 < ε' := by positivity
  have hκ2_band : ∀ t (r : N2.R), ε' ≤ (κ2 t).k r ∧ (κ2 t).k r ≤ 1 / ε' := by
    intro t r
    have hk := hκ t r
    change ε' ≤ (κ t).k r * factor r ∧ (κ t).k r * factor r ≤ 1 / ε'
    constructor
    · calc ε' = min ε 1 * (1 / M_fac) := by dsimp only [ε']; ring
        _ ≤ (κ t).k r * factor r :=
          mul_le_mul ((min_le_left ε 1).trans hk.1) (hfac_lower r) (by positivity) ((κ t).positive r).le
    · have hinv : 1 / ε ≤ 1 / min ε 1 := one_div_le_one_div_of_le (lt_min hε one_pos) (min_le_left ε 1)
      calc (κ t).k r * factor r ≤ (1 / min ε 1) * M_fac :=
            mul_le_mul (hk.2.trans hinv) (hfac_upper r) (hfactor_pos r).le (by positivity)
        _ = 1 / ε' := by dsimp only [ε']; field_simp
  obtain ⟨η2, B2, hη2_pos, hconf2⟩ :=
    N2.twoSpecies_endotacticStd_confined_varK (by simp : Fintype.card (Fin 2) = 2)
      κ2 hwr2.endotacticStd hε'_pos hκ2_band hx₀2_pos
  -- Combine `[η2, B2]` for active species with `x₀ s` for inactive species (works even if `S` is empty!).
  let η : ℝ := 1 / (1 / η2 + ∑ s : S, 1 / x₀ s)
  let B : ℝ := max B2 (∑ s : S, x₀ s)
  have hdenom_pos : 0 < 1 / η2 + ∑ s : S, 1 / x₀ s := by
    have h1 : 0 < 1 / η2 := one_div_pos.mpr hη2_pos
    have h2 : 0 ≤ ∑ s : S, 1 / x₀ s := Finset.sum_nonneg fun s _ => (one_div_pos.mpr (hx₀ s)).le
    linarith
  have hη_pos : 0 < η := one_div_pos.mpr hdenom_pos
  have hη_le_η2 : η ≤ η2 := by
    have h2 : 0 ≤ ∑ s : S, 1 / x₀ s := Finset.sum_nonneg fun s _ => (one_div_pos.mpr (hx₀ s)).le
    have hle : 1 / η2 ≤ 1 / η2 + ∑ s : S, 1 / x₀ s := by linarith
    calc η = 1 / (1 / η2 + ∑ s : S, 1 / x₀ s) := rfl
      _ ≤ 1 / (1 / η2) := one_div_le_one_div_of_le (one_div_pos.mpr hη2_pos) hle
      _ = η2 := one_div_one_div η2
  have hη_le_x₀ : ∀ s : S, η ≤ x₀ s := fun s => by
    have h1 : 0 < 1 / η2 := one_div_pos.mpr hη2_pos
    have h2 : 1 / x₀ s ≤ ∑ s' : S, 1 / x₀ s' :=
      Finset.single_le_sum (fun s' _ => (one_div_pos.mpr (hx₀ s')).le) (Finset.mem_univ s)
    have hle : 1 / x₀ s ≤ 1 / η2 + ∑ s' : S, 1 / x₀ s' := by linarith
    calc η = 1 / (1 / η2 + ∑ s' : S, 1 / x₀ s') := rfl
      _ ≤ 1 / (1 / x₀ s) := one_div_le_one_div_of_le (one_div_pos.mpr (hx₀ s)) hle
      _ = x₀ s := one_div_one_div (x₀ s)
  have hx₀_le_B : ∀ s : S, x₀ s ≤ B := fun s =>
    le_trans (Finset.single_le_sum (fun s' _ => (hx₀ s').le) (Finset.mem_univ s)) (le_max_right _ _)
  refine ⟨η, B, hη_pos, fun γ hγ0 hsol t ht s => ?_⟩
  have hconst : ∀ τ : ℝ, 0 ≤ τ → ∀ s', s' ∉ N.activeSpecies → γ τ s' = x₀ s' := by
    intro τ hτ s' hs'
    rw [← hγ0]
    exact N.inactiveSpecies_const_along_solution κ hsol hs' hτ
  -- Lift `γ` to `γ2 : ℝ → Concentration (Fin 2)` and verify it solves the reduced 2-species ODE!
  let γ2 : ℝ → Concentration (Fin 2) := fun τ => liftConcFin2 proj (γ τ)
  have hγ2_0 : γ2 0 = x₀2 := by
    funext q; dsimp only [γ2, x₀2, liftConcFin2]; rw [hγ0]
  have hγ2_sol : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt γ2 (N2.massActionVectorField (κ2 τ) (γ2 τ)) τ := by
    intro τ hτ
    rw [hasDerivAt_pi]
    intro q
    dsimp only [γ2, liftConcFin2]
    cases hq : proj q with
    | none =>
      have hfield0 : N2.massActionVectorField (κ2 τ) (liftConcFin2 proj (γ τ)) q = 0 := by
        unfold massActionVectorField reactionVector Reaction.vector N2 reducedNetworkFin2 restrictComplexFin2
        exact Finset.sum_eq_zero fun r _ => by simp [hq]
      rw [hfield0]
      exact hasDerivAt_const τ (1 : ℝ)
    | some s' =>
      have hderiv := (hasDerivAt_pi.mp (hsol τ hτ)) s'
      have hfield_eq : N.massActionVectorField (κ τ) (γ τ) s' =
          N2.massActionVectorField (κ2 τ) (liftConcFin2 proj (γ τ)) q := by
        unfold massActionVectorField
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrate := N.massActionRate_eq_reduced proj hinj hcov hsub (κ τ) hx₀ (hconst τ hτ) r
        have hvec : N.reactionVector r s' = N2.reactionVector r q := by
          unfold reactionVector Reaction.vector N2 reducedNetworkFin2 restrictComplexFin2
          simp [hq]
        rw [hrate, hvec]
      rw [← hfield_eq]
      exact hderiv
  have hbound2 := hconf2 γ2 hγ2_0 hγ2_sol t ht
  by_cases hs_act : s ∈ N.activeSpecies
  · obtain ⟨q, hq⟩ := hcov s hs_act
    have hbq := hbound2 q
    dsimp only [γ2, liftConcFin2] at hbq
    rw [hq] at hbq
    exact ⟨hη_le_η2.trans hbq.1, hbq.2.trans (le_max_left _ _)⟩
  · rw [hconst t ht s hs_act]
    exact ⟨hη_le_x₀ s, hx₀_le_B s⟩

/-- **Unconditional structural persistence for weakly reversible CRNs with at most 2 active species**
in arbitrary ambient species dimension `S`. -/
theorem activeSpecies_card_le_two_weaklyReversible_structurallyPersistent (N : Network S)
    (hwr : N.WeaklyReversible) (hact : N.activeSpecies.card ≤ 2) :
    N.StructurallyPersistent := by
  intro κ _ hx₀
  obtain ⟨ε, hε, hband⟩ := N.exists_rate_bounds κ
  obtain ⟨η, B, hη, hconf⟩ :=
    N.activeSpecies_card_le_two_weaklyReversible_confined_varK hwr hact (fun _ => κ) hε
      (fun _ r => hband r) hx₀
  refine ⟨Set.univ.pi fun _ => Set.Icc η B, isCompact_univ_pi fun _ => isCompact_Icc,
    fun y hy s => lt_of_lt_of_le hη (hy s (Set.mem_univ s)).1, fun Γ hΓ0 hΓd t ht => ?_⟩
  intro s _
  exact hconf Γ hΓ0 hΓd t ht s

/-! ## 3. Unconditional Global Attractor Conjecture in arbitrary dimension -/

/-- **Unconditional Global Attractor Conjecture for complex-balanced mass-action systems in
arbitrary stoichiometric dimension** (subsuming Pantea 2012 for `dim S ≤ 3`, Anderson 2011 for
single linkage class, and Craciun–Nazarov–Pantea 2013 for 2 species):
for any complex-balanced system `(N, κ)` with positive equilibrium `xstar` and any positive start
`x₀` in the stoichiometric compatibility class of `xstar`, the genuine mass-action semiflow has
ω-limit set `{xstar}`, without assuming conservativity, boundedness, or low dimension. -/
theorem complexBalanced_gac_unconditional (N : Network S) (κ : N.RateConstants)
    {xstar x₀ : Concentration S} (hxs : xstar.Positive) (hcb : N.IsComplexBalanced κ xstar)
    (hx₀ : x₀.Positive) (hcompat : N.StoichCompatible x₀ xstar) :
    ∃ (ϕ : Flow ℝ≥0 (Concentration S)) (γ : Concentration S → ℝ → Concentration S),
      (∀ x, γ x 0 = x) ∧ (∀ x (t : ℝ≥0), ϕ t x = γ x t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (γ x₀) (N.massActionVectorField κ (γ x₀ t)) t) ∧
      omegaLimit atTop ϕ {x₀} = {xstar} := by
  have hwr : N.WeaklyReversible := N.weaklyReversible_of_positive_complexBalanced κ hxs hcb
  have hpers : N.PersistentFrom κ x₀ := N.complexBalanced_persistentFrom κ hxs hcb hx₀
  exact N.gac_of_persistent hwr κ hxs hcb hx₀ hcompat hpers

/-! ## 4. Concrete 3-species, rank-2, non-conservative, `δ = 1`, `ℓ = 2` WR instantiation -/

namespace ThreeSpeciesRankTwoCatalyticExample

/-- Five complexes on `{A = 0, B = 1, E = 2}`: `E`, `A + E`, `B + E`, `2A + E`, `A + B + E`. -/
def cE : Complex (Fin 3) := ![0, 0, 1]
def cAE : Complex (Fin 3) := ![1, 0, 1]
def cBE : Complex (Fin 3) := ![0, 1, 1]
def c2AE : Complex (Fin 3) := ![2, 0, 1]
def cABE : Complex (Fin 3) := ![1, 1, 1]

/-- The 3-species, rank-2, 2-linkage-class, deficiency-one catalytic network:
`E ⇌ A + E`, `E ⇌ B + E`, `2A + E ⇌ A + B + E`. -/
def N : Network (Fin 3) where
  R := Fin 6
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ⟨0, _⟩ => ⟨cE, cAE⟩
    | ⟨1, _⟩ => ⟨cAE, cE⟩
    | ⟨2, _⟩ => ⟨cE, cBE⟩
    | ⟨3, _⟩ => ⟨cBE, cE⟩
    | ⟨4, _⟩ => ⟨c2AE, cABE⟩
    | ⟨5, _⟩ => ⟨cABE, c2AE⟩

theorem N_weaklyReversible : N.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨(1 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(0 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(3 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(2 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(5 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(4 : Fin 6), rfl, rfl⟩

theorem N_not_conservative : ¬ N.IsConservative := by
  rintro ⟨w, hpinv, hwpos⟩
  have h := (mem_orthSum.mp hpinv) (N.reactionVector (0 : Fin 6))
    (Submodule.subset_span ⟨(0 : Fin 6), rfl⟩)
  rw [Fin.sum_univ_three] at h
  simp only [reactionVector, Reaction.vector, N, cE, cAE, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, mul_one, mul_zero,
    add_zero] at h
  linarith [hwpos 0]

theorem N_not_subconservative : ¬ N.IsSubconservative := by
  rintro ⟨w, hwpos, hsub⟩
  have h := hsub (0 : Fin 6)
  rw [Fin.sum_univ_three] at h
  simp only [reactionVector, Reaction.vector, N, cE, cAE, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, mul_one, mul_zero,
    add_zero] at h
  linarith [hwpos 0]

theorem N_activeSpecies_card_le_two : N.activeSpecies.card ≤ 2 := by
  have hsub : N.activeSpecies ⊆ ({0, 1} : Finset (Fin 3)) := by
    intro s hs
    fin_cases s
    · decide
    · decide
    · exfalso
      obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hs
      fin_cases r <;>
        simp [reactionVector, Reaction.vector, N, cE, cAE, cBE, c2AE, cABE] at hr
  exact (Finset.card_le_card hsub).trans (by decide)

/-- The 3-species, rank-2, non-conservative, non-subconservative, `δ = 1`, `ℓ = 2` catalytic
network is unconditionally `StructurallyPersistent` for every positive rate vector `κ`. -/
theorem N_structurallyPersistent : N.StructurallyPersistent :=
  N.activeSpecies_card_le_two_weaklyReversible_structurallyPersistent
    N_weaklyReversible N_activeSpecies_card_le_two

end ThreeSpeciesRankTwoCatalyticExample

end Network
end CRNT
