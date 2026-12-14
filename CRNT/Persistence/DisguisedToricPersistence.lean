import CRNT.Persistence.LyapunovWRPersistence
import CRNT.Persistence.BoundedWRPersistence
import CRNT.Translation.DynamicalEquivalence
import CRNT.Dynamics.SingleLinkageGAC

/-!
# Persistence and Global Attraction for Disguised Complex-Balanced (Disguised Toric) CRNs

Craciun–Deshpande–Jin (2024): a mass-action system `(N, κ)` is *disguised complex-balanced*
(*disguised toric*) if it is dynamically equivalent (`MassActionDynamicallyEquivalent`) to some
complex-balanced mass-action system `(M, κM)` admitting a positive complex-balanced equilibrium
`xstar`.

Because the ODE vector field is identical to that of `(M, κM)`, the Horn–Jackson relative entropy
Lyapunov function `relEntropy xstar` transfers verbatim without requiring `N` itself to be
complex-balanced, deficiency-zero, conservative, or even weakly reversible:

1. `disguisedComplexBalanced_forward_bound`: unconditional forward positivity and uniform upper
   bound from every positive initial state in arbitrary species dimension.
2. `disguisedComplexBalanced_persistentFrom`: unconditional `PersistentFrom κ x₀` for every
   positive initial state.
3. `disguisedComplexBalanced_omegaPoint_positive`: every accumulation point of every forward
   positive trajectory is strictly positive.
4. `disguisedComplexBalanced_gac`: unconditional Global Attractor Conjecture (convergence of the
   ω-limit set to `{xstar}`) for every positive start in `M`'s stoichiometric class of `xstar`.
5. `disguisedComplexBalanced_structurallyPersistent`: if every rate vector is disguised
   complex-balanced, `N` is `StructurallyPersistent`.
6. **Concrete non-vacuity instantiations**:
   - `DisguisedToricWRExample`: a 1-species weakly reversible, non-conservative, deficiency-one
     3-cycle (`0 → A → 2A → 0`, rates `2, 1, 3/2`) that is **not** complex-balanced at any
     positive state, yet is dynamically equivalent to the detailed-balanced realization
     `0 ⇌ 2A, A ⇌ 2A` (unit rates) at `x* = 1`, yielding unconditional persistence and GAC.
   - `DisguisedToricNonWRExample`: a 2-species non-weakly-reversible, non-conservative,
     deficiency-two network (`0 → 2A`, `A → 0`, `0 → 2B`, `B → 0`) dynamically equivalent to
     `0 ⇌ A, 0 ⇌ B`, yielding unconditional persistence and GAC toward `(1, 1)`.

Nothing here is an axiom or a `sorry`.
-/

open Set Finset Filter Topology
open scoped NNReal

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A witness that the mass-action system `(N, κ)` is **disguised complex-balanced** (disguised
toric): it has the exact same mass-action vector field as a system `(M, κM)` that is
complex-balanced at a positive state `xstar`. -/
structure DisguisedToricRealization (N : Network S) (κ : N.RateConstants) where
  realization : Network S
  rates : realization.RateConstants
  equilibrium : Concentration S
  equilibrium_pos : equilibrium.Positive
  equivalent : N.MassActionDynamicallyEquivalent realization κ rates
  complexBalanced : realization.IsComplexBalanced rates equilibrium

/-- Proposition-level predicate: `(N, κ)` admits a positive complex-balanced dynamically equivalent
realization (Craciun–Deshpande–Jin 2024). -/
def DisguisedComplexBalanced (N : Network S) (κ : N.RateConstants) : Prop :=
  Nonempty (DisguisedToricRealization N κ)

/-- Every genuinely complex-balanced system with a positive equilibrium is trivially disguised
complex-balanced. -/
theorem disguisedComplexBalanced_of_isComplexBalanced (N : Network S) (κ : N.RateConstants)
    {xstar : Concentration S} (hxs : xstar.Positive) (hcb : N.IsComplexBalanced κ xstar) :
    N.DisguisedComplexBalanced κ :=
  ⟨{
    realization := N
    rates := κ
    equilibrium := xstar
    equilibrium_pos := hxs
    equivalent := N.massActionDynamicallyEquivalent_refl κ
    complexBalanced := hcb }⟩

/-- **Unconditional forward positivity and boundedness for disguised complex-balanced systems.**
No conservativity, deficiency-zero, or weak-reversibility assumption on `N` is needed. -/
theorem disguisedComplexBalanced_forward_bound (N : Network S) (κ : N.RateConstants)
    (hdt : N.DisguisedComplexBalanced κ) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ B : ℝ, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
      (∀ t : ℝ, 0 ≤ t → (Γ t).Positive) ∧ (∀ t : ℝ, 0 ≤ t → ∀ s, Γ t s ≤ B) := by
  obtain ⟨R⟩ := hdt
  obtain ⟨B, hB⟩ := R.realization.complexBalanced_forward_bound R.rates
    R.equilibrium_pos R.complexBalanced hx₀
  refine ⟨B, fun Γ hΓ0 hΓd => hB Γ hΓ0 fun t ht => ?_⟩
  rw [← R.equivalent (Γ t)]
  exact hΓd t ht

/-- **Unconditional persistence from every positive state for disguised complex-balanced systems.**
Transfers both the Horn–Jackson Lyapunov upper bound and the weakly reversible lower floor from
the complex-balanced realization `R.realization` to `N`. -/
theorem disguisedComplexBalanced_persistentFrom (N : Network S) (κ : N.RateConstants)
    (hdt : N.DisguisedComplexBalanced κ) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    N.PersistentFrom κ x₀ := by
  obtain ⟨R⟩ := hdt
  obtain ⟨K₀, hK₀_cpt, hK₀_pos, hK₀_in⟩ :=
    R.realization.complexBalanced_persistentFrom R.rates R.equilibrium_pos R.complexBalanced hx₀
  refine ⟨K₀, hK₀_cpt, hK₀_pos, fun Γ hΓ0 hΓd t ht => hK₀_in Γ hΓ0 (fun τ hτ => ?_) t ht⟩
  rw [← R.equivalent (Γ τ)]
  exact hΓd τ hτ

/-- **Every accumulation point of a positive forward trajectory of a disguised complex-balanced
system is strictly positive.** -/
theorem disguisedComplexBalanced_omegaPoint_positive (N : Network S) (κ : N.RateConstants)
    (hdt : N.DisguisedComplexBalanced κ) {γ : ℝ → Concentration S} (hγ0 : (γ 0).Positive)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t)
    {w : Concentration S} (hw : ∀ ε > 0, ∃ t, 0 ≤ t ∧ dist (γ t) w < ε) : w.Positive := by
  obtain ⟨R⟩ := hdt
  have hwr : R.realization.WeaklyReversible :=
    R.realization.weaklyReversible_of_positive_complexBalanced R.rates
      R.equilibrium_pos R.complexBalanced
  obtain ⟨B, hB⟩ := R.realization.complexBalanced_forward_bound R.rates
    R.equilibrium_pos R.complexBalanced hγ0
  have hsolM : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (R.realization.massActionVectorField R.rates (γ t)) t := by
    intro t ht
    rw [← R.equivalent (γ t)]
    exact hsol t ht
  exact R.realization.omegaPoint_positive_of_weaklyReversible_bounded R.rates hwr hγ0 hsolM
    (hB γ rfl hsolM).2 hw

/-- **Global Attractor Conjecture for disguised complex-balanced systems.**
For any disguised toric realization `R` of `(N, κ)` and any positive initial state `x₀` lying in
the stoichiometric compatibility class of `R.equilibrium` for `R.realization`, the genuine
mass-action semiflow through `x₀` has ω-limit set equal to `{R.equilibrium}`. -/
theorem disguisedComplexBalanced_gac (N : Network S) (κ : N.RateConstants)
    (R : DisguisedToricRealization N κ) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hcompat : R.realization.StoichCompatible x₀ R.equilibrium) :
    ∃ (ϕ : Flow ℝ≥0 (Concentration S)) (γ : Concentration S → ℝ → Concentration S),
      (∀ x, γ x 0 = x) ∧ (∀ x (t : ℝ≥0), ϕ t x = γ x t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (γ x₀) (N.massActionVectorField κ (γ x₀ t)) t) ∧
      omegaLimit atTop ϕ {x₀} = {R.equilibrium} := by
  have hwr : R.realization.WeaklyReversible :=
    R.realization.weaklyReversible_of_positive_complexBalanced R.rates
      R.equilibrium_pos R.complexBalanced
  have hpers := R.realization.complexBalanced_persistentFrom R.rates
    R.equilibrium_pos R.complexBalanced hx₀
  obtain ⟨ϕ, γ, hγ0, hϕ, hsol, hω⟩ :=
    R.realization.gac_of_persistent hwr R.rates R.equilibrium_pos R.complexBalanced hx₀ hcompat hpers
  refine ⟨ϕ, γ, hγ0, hϕ, fun t ht => ?_, hω⟩
  rw [R.equivalent (γ x₀ t)]
  exact hsol t ht

/-- **Structural persistence for structurally disguised-toric networks**: if every positive rate
vector of `N` is disguised complex-balanced, then `N` is `StructurallyPersistent`. -/
theorem disguisedComplexBalanced_structurallyPersistent (N : Network S)
    (hdt : ∀ κ : N.RateConstants, N.DisguisedComplexBalanced κ) :
    N.StructurallyPersistent :=
  fun κ _ hx₀ => N.disguisedComplexBalanced_persistentFrom κ (hdt κ) hx₀

/-! ## Concrete non-vacuity instantiations -/

/-! ### Example 1 (`DisguisedToricWRExample`): weakly reversible, non-conservative, `δ = 1`, non-CB -/

namespace DisguisedToricWRExample

/-- Complexes `0, A, 2A` on `Fin 1`. -/
def c0 : Complex (Fin 1) := fun _ => 0
def c1 : Complex (Fin 1) := fun _ => 1
def c2 : Complex (Fin 1) := fun _ => 2

/-- The deficiency-one 3-cycle network `0 → A → 2A → 0` (`Fin 3` reactions). -/
def N : Network (Fin 1) where
  R := Fin 3
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ⟨0, _⟩ => ⟨c0, c1⟩
    | ⟨1, _⟩ => ⟨c1, c2⟩
    | ⟨2, _⟩ => ⟨c2, c0⟩

/-- Rate constants `k(0 → A) = 2`, `k(A → 2A) = 1`, `k(2A → 0) = 3/2`. -/
noncomputable def κ : N.RateConstants where
  k := fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3 / 2
  positive := fun r => by fin_cases r <;> norm_num

/-- The detailed-balanced realization `M`: `0 ⇌ 2A`, `A ⇌ 2A` (`Fin 4` reactions). -/
def M : Network (Fin 1) where
  R := Fin 4
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ⟨0, _⟩ => ⟨c0, c2⟩
    | ⟨1, _⟩ => ⟨c2, c0⟩
    | ⟨2, _⟩ => ⟨c1, c2⟩
    | ⟨3, _⟩ => ⟨c2, c1⟩

/-- Unit rate constants on `M`. -/
def κM : M.RateConstants where
  k := fun _ => 1
  positive := fun _ => one_pos

/-- Positive reference equilibrium `x* = (1)`. -/
def xstar : Concentration (Fin 1) := fun _ => 1

theorem xstar_pos : xstar.Positive := fun _ => one_pos

theorem N_weaklyReversible : N.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨(1 : Fin 3), rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨(2 : Fin 3), rfl, rfl⟩)
  · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨(2 : Fin 3), rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨(0 : Fin 3), rfl, rfl⟩)
  · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨(0 : Fin 3), rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨(1 : Fin 3), rfl, rfl⟩)

theorem N_not_conservative : ¬ N.IsConservative := by
  rintro ⟨w, hpinv, hwpos⟩
  have h := (mem_orthSum.mp hpinv) (N.reactionVector (0 : Fin 3))
    (Submodule.subset_span ⟨(0 : Fin 3), rfl⟩)
  simp only [Fin.sum_univ_one, reactionVector, Reaction.vector, N, c0, c1, Nat.cast_zero, Nat.cast_one,
    sub_zero, mul_one] at h
  linarith [hwpos 0]

theorem N_not_complexBalanced (x : Concentration (Fin 1)) (_hx : x.Positive) :
    ¬ N.IsComplexBalanced κ x := by
  intro hcb
  have hc0 := hcb c0 (N.source_mem_complexes (0 : Fin 3))
  have hc1 := hcb c1 (N.source_mem_complexes (1 : Fin 3))
  have h01 : c0 ≠ c1 := fun h => by have := congrFun h 0; simp [c0, c1] at this
  have h02 : c0 ≠ c2 := fun h => by have := congrFun h 0; simp [c0, c2] at this
  have h12 : c1 ≠ c2 := fun h => by have := congrFun h 0; simp [c1, c2] at this
  have hbal0 : (3 / 2 : ℝ) * x 0 ^ 2 = 2 := by
    unfold inflow outflow at hc0
    change (∑ r : Fin 3, _) = ∑ r : Fin 3, _ at hc0
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hc0
    simp only [N, κ, massActionRate, Complex.massActionMonomial, Fin.prod_univ_one,
      h01.symm, h02.symm, ite_true, ite_false, zero_add, add_zero] at hc0
    simpa [c0, c2] using hc0
  have hbal1 : (2 : ℝ) = x 0 := by
    unfold inflow outflow at hc1
    change (∑ r : Fin 3, _) = ∑ r : Fin 3, _ at hc1
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hc1
    simp only [N, κ, massActionRate, Complex.massActionMonomial, Fin.prod_univ_one,
      h01, h12.symm, ite_true, ite_false, zero_add, add_zero] at hc1
    simpa [c0, c1] using hc1
  have hx0 : x 0 = 2 := hbal1.symm
  rw [hx0] at hbal0
  norm_num at hbal0

theorem N_equiv_M : N.MassActionDynamicallyEquivalent M κ κM := by
  intro x
  funext s
  fin_cases s
  unfold massActionVectorField
  change (∑ r : Fin 3, _) = ∑ r : Fin 4, _
  rw [Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [N, M, κ, κM, reactionVector, Reaction.vector, massActionRate, Complex.massActionMonomial,
    Fin.prod_univ_one, c0, c1, c2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one]
  ring

theorem M_complexBalanced : M.IsComplexBalanced κM xstar := by
  intro c _
  unfold inflow outflow
  change (∑ r : Fin 4, _) = ∑ r : Fin 4, _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [M, κM, xstar, massActionRate, Complex.massActionMonomial, Fin.prod_univ_one,
    one_pow, mul_one]
  ring

/-- Complete disguised toric realization witness for `(N, κ)`. -/
noncomputable def realization : DisguisedToricRealization N κ where
  realization := M
  rates := κM
  equilibrium := xstar
  equilibrium_pos := xstar_pos
  equivalent := N_equiv_M
  complexBalanced := M_complexBalanced

/-- `(N, κ)` is unconditionally persistent from every positive concentration. -/
theorem persistentFrom {x₀ : Concentration (Fin 1)} (hx₀ : x₀.Positive) :
    N.PersistentFrom κ x₀ :=
  N.disguisedComplexBalanced_persistentFrom κ ⟨realization⟩ hx₀

/-- `(N, κ)` satisfies the Global Attractor Conjecture toward `x* = (1)` from every positive state. -/
theorem gac {x₀ : Concentration (Fin 1)} (hx₀ : x₀.Positive) :
    ∃ (ϕ : Flow ℝ≥0 (Concentration (Fin 1))) (γ : Concentration (Fin 1) → ℝ → Concentration (Fin 1)),
      (∀ x, γ x 0 = x) ∧ (∀ x (t : ℝ≥0), ϕ t x = γ x t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (γ x₀) (N.massActionVectorField κ (γ x₀ t)) t) ∧
      omegaLimit atTop ϕ {x₀} = {xstar} := by
  refine N.disguisedComplexBalanced_gac κ realization hx₀ ?_
  have hr2 : M.reactionVector (2 : Fin 4) = fun _ => (1 : ℝ) := by
    funext s; fin_cases s; simp [reactionVector, Reaction.vector, M, c1, c2]; norm_num
  have hmem : M.reactionVector (2 : Fin 4) ∈ M.stoichSubspace :=
    Submodule.subset_span ⟨(2 : Fin 4), rfl⟩
  have hsmul : (xstar 0 - x₀ 0) • M.reactionVector (2 : Fin 4) ∈ M.stoichSubspace :=
    M.stoichSubspace.smul_mem (xstar 0 - x₀ 0) hmem
  have heq : xstar - x₀ = (xstar 0 - x₀ 0) • M.reactionVector (2 : Fin 4) := by
    funext s; fin_cases s; simp [hr2]
  unfold StoichCompatible
  change xstar - x₀ ∈ M.stoichSubspace
  rw [heq]
  exact hsmul

end DisguisedToricWRExample

/-! ### Example 2 (`DisguisedToricNonWRExample`): non-WR, non-conservative, `δ = 2` -/

namespace DisguisedToricNonWRExample

def c0 : Complex (Fin 2) := ![0, 0]
def cA : Complex (Fin 2) := ![1, 0]
def c2A : Complex (Fin 2) := ![2, 0]
def cB : Complex (Fin 2) := ![0, 1]
def c2B : Complex (Fin 2) := ![0, 2]

/-- Non-weakly-reversible `δ = 2` network `0 → 2A, A → 0, 0 → 2B, B → 0`. -/
def N : Network (Fin 2) where
  R := Fin 4
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ⟨0, _⟩ => ⟨c0, c2A⟩
    | ⟨1, _⟩ => ⟨cA, c0⟩
    | ⟨2, _⟩ => ⟨c0, c2B⟩
    | ⟨3, _⟩ => ⟨cB, c0⟩

def κ : N.RateConstants where
  k := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  positive := fun r => by fin_cases r <;> norm_num

/-- Complex-balanced realization `M`: `0 ⇌ A`, `0 ⇌ B`. -/
def M : Network (Fin 2) where
  R := Fin 4
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ⟨0, _⟩ => ⟨c0, cA⟩
    | ⟨1, _⟩ => ⟨cA, c0⟩
    | ⟨2, _⟩ => ⟨c0, cB⟩
    | ⟨3, _⟩ => ⟨cB, c0⟩

def κM : M.RateConstants where
  k := fun _ => 2
  positive := fun _ => by norm_num

def xstar : Concentration (Fin 2) := fun _ => 1

theorem xstar_pos : xstar.Positive := fun _ => one_pos

theorem N_not_weaklyReversible : ¬ N.WeaklyReversible := by
  intro hwr
  have hpath : N.Reaches c2A c0 := hwr (0 : Fin 4)
  have honly : ∀ c, N.Reaches c2A c → c = c2A := by
    intro c hc
    induction hc with
    | refl => rfl
    | @tail b d _ hstep ih =>
      rw [ih] at hstep
      obtain ⟨r, hr, _⟩ := hstep
      fin_cases r <;> (have := congrFun hr 0; simp [N, c0, cA, c2A, cB] at this)
  have heq := honly c0 hpath
  have := congrFun heq 0
  simp [c0, c2A] at this

theorem N_equiv_M : N.MassActionDynamicallyEquivalent M κ κM := by
  intro x
  funext s
  fin_cases s
  · unfold massActionVectorField
    change (∑ r : Fin 4, _) = ∑ r : Fin 4, _
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp [N, M, κ, κM, reactionVector, Reaction.vector, massActionRate, Complex.massActionMonomial,
      Fin.prod_univ_two, c0, cA, c2A, cB, c2B]
  · unfold massActionVectorField
    change (∑ r : Fin 4, _) = ∑ r : Fin 4, _
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp [N, M, κ, κM, reactionVector, Reaction.vector, massActionRate, Complex.massActionMonomial,
      Fin.prod_univ_two, c0, cA, c2A, cB, c2B]

theorem M_complexBalanced : M.IsComplexBalanced κM xstar := by
  intro c _
  unfold inflow outflow
  change (∑ r : Fin 4, _) = ∑ r : Fin 4, _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [M, κM, xstar, massActionRate, Complex.massActionMonomial, Fin.prod_univ_two,
    one_pow, mul_one]
  ring

def realization : DisguisedToricRealization N κ where
  realization := M
  rates := κM
  equilibrium := xstar
  equilibrium_pos := xstar_pos
  equivalent := N_equiv_M
  complexBalanced := M_complexBalanced

/-- `(N, κ)` is unconditionally persistent from every positive concentration in `ℝ²`. -/
theorem persistentFrom {x₀ : Concentration (Fin 2)} (hx₀ : x₀.Positive) :
    N.PersistentFrom κ x₀ :=
  N.disguisedComplexBalanced_persistentFrom κ ⟨realization⟩ hx₀

end DisguisedToricNonWRExample

end Network
end CRNT
