import CRNT.Persistence.ConservativePersistence
import CRNT.Theorems.DeficiencyZero.Existence
import CRNT.Equilibria.ComplexBalanceStructure
import CRNT.Theorems.DeficiencyZero.AsymptoticStability

/-!
# Unconditional persistence of Lyapunov-confined, complex-balanced, and subconservative weakly reversible networks

This module removes the a priori boundedness and conservativity assumptions from weakly reversible
persistence (`CRNT.Persistence.BoundedWRPersistence`, `CRNT.Persistence.ConservativePersistence`)
for three general classes in arbitrary dimension:

1. **General coercive-Lyapunov weakly reversible networks**
   (`weaklyReversible_lyapunov_persistentFrom`): whenever a continuous coercive Lyapunov function
   `V` is nonincreasing along positive mass-action trajectories, every forward solution from a
   positive state `x₀` stays positive and uniformly bounded by a constant depending only on `x₀`,
   yielding `PersistentFrom κ x₀` without assuming boundedness or conservativity.
2. **Complex-balanced and weakly reversible deficiency-zero networks**
   (`complexBalanced_forward_bound`, `complexBalanced_persistentFrom`,
   `deficiencyZero_weaklyReversible_structurallyPersistent`,
   `persistenceConjectureStrong_of_deficiencyZero`): the Horn–Jackson relative entropy `relEntropy`
   provides the coercive Lyapunov function, proving unconditional forward boundedness and
   `StructurallyPersistent` in arbitrary dimension without conservativity.
3. **Subconservative weakly reversible networks**
   (`IsSubconservative`, `subconservative_forward_bound`,
   `weaklyReversible_subconservative_structurallyPersistent`,
   `persistenceConjectureStrong_of_subconservative`): networks admitting a positive weight `w`
   with `⟨w, y' - y⟩ ≤ 0` for every reaction `y → y'` (strictly generalizing conservative networks
   to open/dissipative networks with outflow or degradation) are unconditionally
   `StructurallyPersistent`.

Nothing here is an axiom or a `sorry`.
-/

namespace CRNT
namespace Network

open Set Finset

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Forward positivity and uniform upper bound from a coercive Lyapunov descent.**
If `V` is nonincreasing along any forward solution while it remains positive, and the sublevel set
`{x ≥ 0 | V x ≤ V x₀}` is coordinatewise bounded by `B`, then every forward solution starting at
`x₀ > 0` remains strictly positive and uniformly bounded above by `B` for all `t ≥ 0`. -/
theorem orbit_pos_and_bdd_of_lyapunov (N : Network S) (κ : N.RateConstants)
    (V : Concentration S → ℝ) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {B : ℝ} (hcoerc : ∀ x : Concentration S, x.Nonnegative → V x ≤ V x₀ → ∀ s, x s ≤ B)
    (hdesc : ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      ∀ T : ℝ, 0 < T → (∀ t ∈ Ico (0 : ℝ) T, (Γ t).Positive) →
      ∀ t ∈ Ico (0 : ℝ) T, V (Γ t) ≤ V x₀)
    {Γ : ℝ → Concentration S} (hΓ0 : Γ 0 = x₀)
    (hΓd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) :
    (∀ t : ℝ, 0 ≤ t → (Γ t).Positive) ∧ (∀ t : ℝ, 0 ≤ t → ∀ s, Γ t s ≤ B) := by
  obtain ⟨L, _, hbound⟩ := N.exists_field_lower_bound κ B
  have hcs : ∀ s : S, ContinuousOn (fun t => Γ t s) (Ici 0) := by
    intro s t ht
    exact (((hasDerivAt_pi.mp (hΓd t ht)) s).continuousAt).continuousWithinAt
  have hpos : ∀ t : ℝ, 0 ≤ t → (Γ t).Positive := by
    intro T hT
    by_contra hcon
    obtain ⟨s₀, hs₀⟩ : ∃ s, Γ T s ≤ 0 := by
      by_contra h
      simp only [not_exists, not_le] at h
      exact hcon h
    set A : Set ℝ := ⋃ s : S, {t ∈ Ici (0 : ℝ) | Γ t s ≤ 0} with hA
    have hAne : A.Nonempty := ⟨T, mem_iUnion.mpr ⟨s₀, ⟨hT, hs₀⟩⟩⟩
    have hAcl : IsClosed A := by
      rw [hA]
      exact isClosed_iUnion_of_finite fun s =>
        isClosed_Ici.isClosed_le (hcs s) continuousOn_const
    have hAbdd : BddBelow A := by
      refine ⟨0, fun t ht => ?_⟩
      obtain ⟨s, hs⟩ := mem_iUnion.mp ht
      exact hs.1
    set t₁ := sInf A with ht₁def
    have ht₁A : t₁ ∈ A := hAcl.csInf_mem hAne hAbdd
    obtain ⟨s₁, hs₁mem⟩ := mem_iUnion.mp ht₁A
    have ht₁0 : 0 ≤ t₁ := hs₁mem.1
    have hs₁ : Γ t₁ s₁ ≤ 0 := hs₁mem.2
    have hbefore : ∀ t ∈ Ico (0 : ℝ) t₁, (Γ t).Positive := by
      intro t ht s
      by_contra hle
      rw [not_lt] at hle
      exact absurd (csInf_le hAbdd (mem_iUnion.mpr ⟨s, ⟨ht.1, hle⟩⟩)) (not_le.mpr ht.2)
    rcases eq_or_lt_of_le ht₁0 with ht₁eq | ht₁pos
    · rw [← ht₁eq, hΓ0] at hs₁
      exact absurd (hx₀ s₁) (not_lt.mpr hs₁)
    · have hVle : ∀ t ∈ Ico (0 : ℝ) t₁, V (Γ t) ≤ V x₀ :=
        hdesc Γ hΓ0 hΓd t₁ ht₁pos hbefore
      have key : ∀ t ∈ Ico (0 : ℝ) t₁, Γ 0 s₁ * Real.exp (-(L * t)) ≤ Γ t s₁ := by
        intro t ht
        refine ge_mul_exp_of_forward_deriv_ge ht.1
          (fun τ hτ => (hasDerivAt_pi.mp (hΓd τ hτ.1)) s₁) ?_
        intro τ hτ
        have hτmem : τ ∈ Ico (0 : ℝ) t₁ := ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
        have hnn : (Γ τ).Nonnegative := (hbefore τ hτmem).nonnegative
        exact hbound (Γ τ) hnn (hcoerc (Γ τ) hnn (hVle τ hτmem)) s₁
      have hclos : closure (Ico (0 : ℝ) t₁) = Icc 0 t₁ := closure_Ico (ne_of_lt ht₁pos)
      have hcont₁ : ContinuousOn (fun t : ℝ => Γ 0 s₁ * Real.exp (-(L * t)))
          (closure (Ico (0 : ℝ) t₁)) :=
        (continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))).continuousOn
      have hcont₂ : ContinuousOn (fun t => Γ t s₁) (closure (Ico (0 : ℝ) t₁)) := by
        rw [hclos]
        exact (hcs s₁).mono fun t ht => ht.1
      have ht₁mem : t₁ ∈ closure (Ico (0 : ℝ) t₁) := by
        rw [hclos]
        exact ⟨ht₁0, le_rfl⟩
      have hlim := le_on_closure key hcont₁ hcont₂ ht₁mem
      rw [hΓ0] at hlim
      exact absurd (lt_of_lt_of_le (mul_pos (hx₀ s₁) (Real.exp_pos _)) hlim) (not_lt.mpr hs₁)
  refine ⟨hpos, fun t ht => ?_⟩
  have hV : V (Γ t) ≤ V x₀ :=
    hdesc Γ hΓ0 hΓd (t + 1) (by linarith) (fun τ hτ => hpos τ hτ.1) t ⟨ht, by linarith⟩
  exact hcoerc (Γ t) (hpos t ht).nonnegative hV

/-- **Lyapunov-confined weakly reversible networks are persistent from every positive state.** -/
theorem weaklyReversible_lyapunov_persistentFrom (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) (V : Concentration S → ℝ) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {B : ℝ} (hcoerc : ∀ x : Concentration S, x.Nonnegative → V x ≤ V x₀ → ∀ s, x s ≤ B)
    (hdesc : ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      ∀ T : ℝ, 0 < T → (∀ t ∈ Ico (0 : ℝ) T, (Γ t).Positive) →
      ∀ t ∈ Ico (0 : ℝ) T, V (Γ t) ≤ V x₀) :
    N.PersistentFrom κ x₀ := by
  have hB : ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ s, Γ t s ≤ B :=
    fun Γ hΓ0 hΓd => (N.orbit_pos_and_bdd_of_lyapunov κ V hx₀ hcoerc hdesc hΓ0 hΓd).2
  obtain ⟨η, hη, hfloor⟩ := N.weaklyReversible_forward_floor_uniform κ hwr hx₀ B
  refine ⟨Set.univ.pi fun _ => Set.Icc η B, isCompact_univ_pi fun _ => isCompact_Icc,
    fun y hy s => lt_of_lt_of_le hη (hy s (Set.mem_univ s)).1, fun Γ hΓ0 hΓd t ht => ?_⟩
  intro s _
  exact ⟨hfloor Γ hΓ0 hΓd (hB Γ hΓ0 hΓd) t ht s, hB Γ hΓ0 hΓd t ht s⟩

/-! ### Complex-balanced and weakly reversible deficiency-zero networks -/

/-- Relative entropy is nonincreasing on `[0, T)` along any mass-action solution that stays
positive on `[0, T)`. -/
theorem relEntropy_le_of_positive_on_Ico (N : Network S) (κ : N.RateConstants)
    {xstar : Concentration S} (hxs : xstar.Positive) (hcb : N.IsComplexBalanced κ xstar)
    {Γ : ℝ → Concentration S}
    (hΓd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t)
    {T : ℝ} (hpos : ∀ t ∈ Ico (0 : ℝ) T, (Γ t).Positive)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    relEntropy xstar (Γ t) ≤ relEntropy xstar (Γ 0) := by
  have hchain : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun u => relEntropy xstar (Γ u))
        (∑ s, (Real.log (Γ τ s) - Real.log (xstar s)) * N.massActionVectorField κ (Γ τ) s) τ := by
    intro τ hτ
    have hτmem : τ ∈ Ico (0 : ℝ) T := ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    exact relEntropy_hasDerivAt hxs (hpos τ hτmem)
      (fun s => (hasDerivAt_pi.mp (hΓd τ hτ.1)) s)
  have hcont : ContinuousOn (fun u => relEntropy xstar (Γ u)) (Icc 0 t) :=
    fun τ hτ => (hchain τ hτ).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun u => relEntropy xstar (Γ u)) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
    · intro τ hτ
      exact (hchain τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτIcc : τ ∈ Icc (0 : ℝ) t := interior_subset hτ
      have hτmem : τ ∈ Ico (0 : ℝ) T := ⟨hτIcc.1, lt_of_le_of_lt hτIcc.2 ht.2⟩
      rw [(hchain τ hτIcc).deriv]
      exact dissipation_nonpos N κ (hpos τ hτmem) hxs hcb
  exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

/-- **Unconditional forward boundedness for complex-balanced systems.**
Without any conservativity assumption, every forward mass-action solution of a complex-balanced
system starting at `x₀ > 0` stays strictly positive and uniformly bounded above by a constant
depending only on `x₀` and the complex-balanced equilibrium `xstar`. -/
theorem complexBalanced_forward_bound (N : Network S) (κ : N.RateConstants)
    {xstar : Concentration S} (hxs : xstar.Positive) (hcb : N.IsComplexBalanced κ xstar)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ B : ℝ, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      (∀ t : ℝ, 0 ≤ t → (Γ t).Positive) ∧ (∀ t : ℝ, 0 ≤ t → ∀ s, Γ t s ≤ B) := by
  set C₀ := relEntropy xstar x₀ with hC₀
  set B : ℝ := |C₀| + ∑ s, Real.exp 2 * xstar s with hBdef
  refine ⟨B, fun Γ hΓ0 hΓd => ?_⟩
  refine N.orbit_pos_and_bdd_of_lyapunov κ (relEntropy xstar) hx₀ ?_ ?_ hΓ0 hΓd
  · intro x hxnn hV s
    have hcoord : x s ≤ max (Real.exp 2 * xstar s) C₀ :=
      relEntropy_coord_le hxs hxnn hV s
    have hsum : Real.exp 2 * xstar s ≤ ∑ s', Real.exp 2 * xstar s' :=
      Finset.single_le_sum (fun s' _ => (mul_pos (Real.exp_pos 2) (hxs s')).le)
        (Finset.mem_univ s)
    have hC0le : C₀ ≤ |C₀| := le_abs_self C₀
    have hsumnn : 0 ≤ ∑ s', Real.exp 2 * xstar s' :=
      Finset.sum_nonneg fun s' _ => (mul_pos (Real.exp_pos 2) (hxs s')).le
    rw [hBdef]
    exact hcoord.trans (max_le (by linarith [abs_nonneg C₀]) (by linarith))
  · intro Γ' hΓ'0 hΓ'd T _ hpos t ht
    rw [← hΓ'0]
    exact N.relEntropy_le_of_positive_on_Ico κ hxs hcb hΓ'd hpos ht

/-- **Unconditional persistence of complex-balanced systems in arbitrary dimension.**
Every positive complex-balanced mass-action system is persistent from every positive state,
without conservativity or a priori boundedness assumptions. -/
theorem complexBalanced_persistentFrom (N : Network S) (κ : N.RateConstants)
    {xstar : Concentration S} (hxs : xstar.Positive) (hcb : N.IsComplexBalanced κ xstar)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) : N.PersistentFrom κ x₀ := by
  have hwr : N.WeaklyReversible := N.weaklyReversible_of_positive_complexBalanced κ hxs hcb
  obtain ⟨B, hB⟩ := N.complexBalanced_forward_bound κ hxs hcb hx₀
  obtain ⟨η, hη, hfloor⟩ := N.weaklyReversible_forward_floor_uniform κ hwr hx₀ B
  refine ⟨Set.univ.pi fun _ => Set.Icc η B, isCompact_univ_pi fun _ => isCompact_Icc,
    fun y hy s => lt_of_lt_of_le hη (hy s (Set.mem_univ s)).1, fun Γ hΓ0 hΓd t ht => ?_⟩
  intro s _
  have hbdd := (hB Γ hΓ0 hΓd).2
  exact ⟨hfloor Γ hΓ0 hΓd hbdd t ht s, hbdd t ht s⟩

/-- **Weakly reversible deficiency-zero networks are persistent from every positive state**
in arbitrary dimension, without conservativity. -/
theorem deficiencyZero_weaklyReversible_persistentFrom (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) (hδ : N.deficiencyInt = 0)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) : N.PersistentFrom κ x₀ := by
  obtain ⟨xstar, hxs, hcb⟩ := exists_isComplexBalanced N hwr hδ κ
  exact N.complexBalanced_persistentFrom κ hxs hcb hx₀

/-- **Weakly reversible deficiency-zero networks are structurally persistent** in arbitrary
dimension, without conservativity. -/
theorem deficiencyZero_weaklyReversible_structurallyPersistent (N : Network S)
    (hwr : N.WeaklyReversible) (hδ : N.deficiencyInt = 0) : N.StructurallyPersistent :=
  fun κ _ hx₀ => N.deficiencyZero_weaklyReversible_persistentFrom κ hwr hδ hx₀

/-- **The strong Persistence Conjecture holds for every deficiency-zero network** in arbitrary
dimension, without conservativity. -/
theorem persistenceConjectureStrong_of_deficiencyZero (N : Network S)
    (hδ : N.deficiencyInt = 0) : N.PersistenceConjectureStrong :=
  fun hwr => N.deficiencyZero_weaklyReversible_structurallyPersistent hwr hδ

/-- The classical Persistence Conjecture holds for every deficiency-zero network in arbitrary
dimension, without conservativity. -/
theorem persistenceConjecture_of_deficiencyZero (N : Network S)
    (hδ : N.deficiencyInt = 0) : N.PersistenceConjecture :=
  persistenceConjectureStrong_implies_standard (N.persistenceConjectureStrong_of_deficiencyZero hδ)

/-! ### Subconservative weakly reversible networks -/

/-- A network is **subconservative** if there exists a strictly positive species weight `w` that
is nonincreasing across every reaction: `∑ s, w s * (target r s - source r s) ≤ 0`.
This strictly generalizes conservativity (`IsConservative`) to dissipative/open networks. -/
def IsSubconservative (N : Network S) : Prop :=
  ∃ w : S → ℝ, (∀ s, 0 < w s) ∧ ∀ r : N.R, ∑ s, w s * N.reactionVector r s ≤ 0

/-- Every conservative network is subconservative. -/
theorem isSubconservative_of_isConservative (N : Network S) (hcons : N.IsConservative) :
    N.IsSubconservative := by
  obtain ⟨w, hw⟩ := hcons
  refine ⟨w, hw.2, fun r => ?_⟩
  have h0 : ∑ s, w s * N.reactionVector r s = 0 := by
    have := hw.1 (N.reactionVector r) (N.reactionVector_mem_stoichSubspace r)
    simpa [mul_comm] using this
  linarith

/-- Along any nonnegative mass-action solution, a subconservative weight `⟨w, Γ(t)⟩` is
nonincreasing, bounding every coordinate uniformly in terms of `x₀`. -/
theorem subconservative_forward_bound (N : Network S) (κ : N.RateConstants)
    {w : S → ℝ} (hwpos : ∀ s, 0 < w s) (hwnonpos : ∀ r : N.R, ∑ s, w s * N.reactionVector r s ≤ 0)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ B : ℝ, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      (∀ t : ℝ, 0 ≤ t → (Γ t).Positive) ∧ (∀ t : ℝ, 0 ≤ t → ∀ s, Γ t s ≤ B) := by
  set V : Concentration S → ℝ := fun x => ∑ s, w s * x s with hVdef
  set W := V x₀ with hWdef
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun s _ => mul_nonneg (hwpos s).le (hx₀ s).le
  set B : ℝ := ∑ s, W / w s with hBdef
  refine ⟨B, fun Γ hΓ0 hΓd => ?_⟩
  refine N.orbit_pos_and_bdd_of_lyapunov κ V hx₀ ?_ ?_ hΓ0 hΓd
  · intro x hxnn hVx s
    have hterm : w s * x s ≤ V x :=
      Finset.single_le_sum (fun s' _ => mul_nonneg (hwpos s').le (hxnn s')) (Finset.mem_univ s)
    have hxs : x s ≤ W / w s := by
      rw [le_div_iff₀ (hwpos s)]
      linarith
    have hsum : W / w s ≤ B :=
      Finset.single_le_sum (fun s' _ => div_nonneg hWnn (hwpos s').le) (Finset.mem_univ s)
    exact hxs.trans hsum
  · intro Γ' hΓ'0 hΓ'd T _ hpos t ht
    have hchain : ∀ τ ∈ Icc (0 : ℝ) t,
        HasDerivAt (fun u => V (Γ' u)) (∑ s, w s * N.massActionVectorField κ (Γ' τ) s) τ := by
      intro τ hτ
      have hsum : (fun u => V (Γ' u)) = ∑ s, fun u => w s * Γ' u s := by
        funext u; simp [hVdef, Finset.sum_apply]
      rw [hsum]
      exact HasDerivAt.sum fun s _ => ((hasDerivAt_pi.mp (hΓ'd τ hτ.1)) s).const_mul (w s)
    have hcont : ContinuousOn (fun u => V (Γ' u)) (Icc 0 t) :=
      fun τ hτ => (hchain τ hτ).continuousAt.continuousWithinAt
    have hanti : AntitoneOn (fun u => V (Γ' u)) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
      · intro τ hτ
        exact (hchain τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
      · intro τ hτ
        have hτIcc : τ ∈ Icc (0 : ℝ) t := interior_subset hτ
        have hτmem : τ ∈ Ico (0 : ℝ) T := ⟨hτIcc.1, lt_of_le_of_lt hτIcc.2 ht.2⟩
        rw [(hchain τ hτIcc).deriv]
        have hrew : ∑ s, w s * N.massActionVectorField κ (Γ' τ) s =
            ∑ r : N.R, N.massActionRate κ r (Γ' τ) * (∑ s, w s * N.reactionVector r s) := by
          simp_rw [massActionVectorField_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [hrew]
        refine Finset.sum_nonpos fun r _ => ?_
        have hrate : 0 ≤ N.massActionRate κ r (Γ' τ) :=
          mul_nonneg (κ.positive r).le
            (Complex.massActionMonomial_nonneg (hpos τ hτmem).nonnegative _)
        exact mul_nonpos_of_nonneg_of_nonpos hrate (hwnonpos r)
    have hle := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simpa [hΓ'0] using hle

/-- **Subconservative weakly reversible networks are persistent from every positive state.** -/
theorem weaklyReversible_subconservative_persistentFrom (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) (hsub : N.IsSubconservative) {x₀ : Concentration S}
    (hx₀ : x₀.Positive) : N.PersistentFrom κ x₀ := by
  obtain ⟨w, hwpos, hwnonpos⟩ := hsub
  obtain ⟨B, hB⟩ := N.subconservative_forward_bound κ hwpos hwnonpos hx₀
  obtain ⟨η, hη, hfloor⟩ := N.weaklyReversible_forward_floor_uniform κ hwr hx₀ B
  refine ⟨Set.univ.pi fun _ => Set.Icc η B, isCompact_univ_pi fun _ => isCompact_Icc,
    fun y hy s => lt_of_lt_of_le hη (hy s (Set.mem_univ s)).1, fun Γ hΓ0 hΓd t ht => ?_⟩
  intro s _
  have hbdd := (hB Γ hΓ0 hΓd).2
  exact ⟨hfloor Γ hΓ0 hΓd hbdd t ht s, hbdd t ht s⟩

/-- Subconservative weakly reversible networks are structurally persistent. -/
theorem weaklyReversible_subconservative_structurallyPersistent (N : Network S)
    (hwr : N.WeaklyReversible) (hsub : N.IsSubconservative) : N.StructurallyPersistent :=
  fun κ _ hx₀ => N.weaklyReversible_subconservative_persistentFrom κ hwr hsub hx₀

/-- **The strong Persistence Conjecture holds for every subconservative network.** -/
theorem persistenceConjectureStrong_of_subconservative (N : Network S)
    (hsub : N.IsSubconservative) : N.PersistenceConjectureStrong :=
  fun hwr => N.weaklyReversible_subconservative_structurallyPersistent hwr hsub

/-- The classical Persistence Conjecture holds for every subconservative network. -/
theorem persistenceConjecture_of_subconservative (N : Network S)
    (hsub : N.IsSubconservative) : N.PersistenceConjecture :=
  persistenceConjectureStrong_implies_standard (N.persistenceConjectureStrong_of_subconservative hsub)

end Network
end CRNT
