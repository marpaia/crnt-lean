import CRNT.Compose.StoichIndependent
import CRNT.Multistationarity.Concordance

/-!
# Structural Criteria for Interconnection Injectivity, Concordance, and Monostationarity

This module completes field-map leaf **M12** by supplying purely structural conditions under
which injectivity, concordance, and monostationarity of component networks transfer to their
interconnection `N₁.interconnect N₂` — removing the need to assume injectivity of the
combined vector field directly.

## Main results

* `CRNT.Network.CascadeDecoupled`: a purely structural feed-forward (triangular) coupling
  relative to an upstream species subset `U : Set S`.  Reactions of `N₁` have source and
  target supported in `U`, while reactions of `N₂` have net stoichiometry supported in `Uᶜ`
  (allowing `N₂` to use upstream species in `U` as catalysts or inputs without altering their
  concentrations).
* `CRNT.Network.CascadeDecoupled.stoichIndependent`: every cascade-decoupled pair is
  stoichiometrically independent (`Disjoint N₁.stoichSubspace N₂.stoichSubspace`).
* `CRNT.Network.Kinetics.InjectiveOnClass.interconnect_of_cascadeDecoupled`: if `N₁` and `N₂`
  are cascade-decoupled and `K₁`, `K₂` are each injective on all positive compatibility
  classes of their own network, then `K₁.sum K₂` is injective on every positive compatibility
  class of `N₁.interconnect N₂`.
* `CRNT.Network.Kinetics.cascade_subsingleton_steadyState`: monostationarity (at most one
  positive steady state per compatibility class) of a cascade interconnection of injective
  components.
* `CRNT.Network.concordant_interconnect_of_cascadeDecoupled`: **concordance is preserved**
  under cascade (and hence disjoint-species) interconnection: if `N₁` and `N₂` are
  cascade-decoupled and both are concordant, then `N₁.interconnect N₂` is concordant (and
  therefore monostationary for every weakly monotonic kinetics, including mass action).
* `CRNT.Network.DisjointSpecies`: special case where `N₁` and `N₂` act on disjoint sets of
  species, with corollaries for injectivity, concordance, and monostationarity.
* `CRNT.Examples.CascadeInterconnect`: a concrete four-species catalytic cascade
  (`A ⇄ B` driving `A + C → A + D`, `D → C`) verified to be cascade-decoupled, concordant,
  and monostationary for all mass-action rates.
-/

namespace CRNT

namespace Network

open scoped BigOperators

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Cascade (feed-forward) decoupling** of `N₁` (upstream) and `N₂` (downstream) relative to
an upstream species subset `U : Set S`:
* every reaction of `N₁` has both its source and target supported in `U`;
* every reaction of `N₂` has its net reaction vector supported in `Uᶜ` (so `N₂` may read
  species in `U` as catalysts/modifiers without changing their net stoichiometry). -/
structure CascadeDecoupled (U : Set S) (N₁ N₂ : Network S) : Prop where
  /-- Every source species of `N₁` lies in `U`. -/
  upstream_source : ∀ (r : N₁.R) (s : S), (N₁.reaction r).source s ≠ 0 → s ∈ U
  /-- Every target species of `N₁` lies in `U`. -/
  upstream_target : ∀ (r : N₁.R) (s : S), (N₁.reaction r).target s ≠ 0 → s ∈ U
  /-- Every reaction of `N₂` has zero net stoichiometry on `U`. -/
  downstream_stoich : ∀ (r : N₂.R) (s : S), s ∈ U → N₂.reactionVector r s = 0

/-- **Disjoint-species networks**: no species appears in the source or target of both `N₁`
and `N₂`. -/
structure DisjointSpecies (N₁ N₂ : Network S) : Prop where
  /-- Any species appearing in `N₁` does not appear in `N₂`. -/
  disjoint : ∀ (r₁ : N₁.R) (r₂ : N₂.R) (s : S),
    ((N₁.reaction r₁).source s ≠ 0 ∨ (N₁.reaction r₁).target s ≠ 0) →
    (N₂.reaction r₂).source s = 0 ∧ (N₂.reaction r₂).target s = 0

/-- Disjoint-species networks are cascade-decoupled relative to the species support of `N₁`. -/
theorem DisjointSpecies.cascadeDecoupled {N₁ N₂ : Network S} (h : N₁.DisjointSpecies N₂) :
    CascadeDecoupled
      {s : S | ∃ r₁ : N₁.R, (N₁.reaction r₁).source s ≠ 0 ∨ (N₁.reaction r₁).target s ≠ 0}
      N₁ N₂ where
  upstream_source r s hs := ⟨r, Or.inl hs⟩
  upstream_target r s hs := ⟨r, Or.inr hs⟩
  downstream_stoich r₂ s := by
    rintro ⟨r₁, hr₁⟩
    obtain ⟨hs, ht⟩ := h.disjoint r₁ r₂ s hr₁
    simp [reactionVector, hs, ht]

/-- Every vector in `N₁.stoichSubspace` vanishes outside `U` under cascade decoupling. -/
theorem CascadeDecoupled.stoich_left_eq_zero {U : Set S} {N₁ N₂ : Network S}
    (h : CascadeDecoupled U N₁ N₂) {v : S → ℝ} (hv : v ∈ N₁.stoichSubspace)
    {s : S} (hs : s ∉ U) : v s = 0 := by
  refine Submodule.span_induction (p := fun w _ => w s = 0) ?_ ?_ ?_ ?_ hv
  · rintro w ⟨r, rfl⟩
    have hsrc : (N₁.reaction r).source s = 0 := by
      by_contra hne; exact hs (h.upstream_source r s hne)
    have htgt : (N₁.reaction r).target s = 0 := by
      by_contra hne; exact hs (h.upstream_target r s hne)
    simp [reactionVector, hsrc, htgt]
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro c x _ hx; simp [hx]

/-- Every vector in `N₂.stoichSubspace` vanishes on `U` under cascade decoupling. -/
theorem CascadeDecoupled.stoich_right_eq_zero {U : Set S} {N₁ N₂ : Network S}
    (h : CascadeDecoupled U N₁ N₂) {v : S → ℝ} (hv : v ∈ N₂.stoichSubspace)
    {s : S} (hs : s ∈ U) : v s = 0 := by
  refine Submodule.span_induction (p := fun w _ => w s = 0) ?_ ?_ ?_ ?_ hv
  · rintro w ⟨r, rfl⟩
    exact h.downstream_stoich r s hs
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro c x _ hx; simp [hx]

/-- **Cascade-decoupled networks are stoichiometrically independent.** -/
theorem CascadeDecoupled.stoichIndependent {U : Set S} {N₁ N₂ : Network S}
    (h : CascadeDecoupled U N₁ N₂) : N₁.StoichIndependent N₂ := by
  rw [StoichIndependent, Submodule.disjoint_def]
  intro v hv₁ hv₂
  funext s
  by_cases hs : s ∈ U
  · exact h.stoich_right_eq_zero hv₂ hs
  · exact h.stoich_left_eq_zero hv₁ hs

namespace Kinetics

/-- **Cascade interconnection injectivity.** If `N₁` and `N₂` are cascade-decoupled relative
to `U`, and `K₁`, `K₂` are injective on every positive compatibility class of their own
network, then the combined kinetics `K₁.sum K₂` is injective on every positive compatibility
class of `N₁.interconnect N₂`. -/
theorem InjectiveOnClass.interconnect_of_cascadeDecoupled
    {U : Set S} {N₁ N₂ : Network S} (h : CascadeDecoupled U N₁ N₂)
    {K₁ : Kinetics N₁} {K₂ : Kinetics N₂}
    (h₁ : ∀ z : Concentration S, K₁.InjectiveOnClass z)
    (h₂ : ∀ z : Concentration S, K₂.InjectiveOnClass z)
    (x₀ : Concentration S) :
    (K₁.sum K₂).InjectiveOnClass x₀ := by
  classical
  intro x hx y hy hxy
  rw [sum_vectorField] at hxy
  obtain ⟨he₁, he₂⟩ := vectorField_separate_of_stoichIndependent h.stoichIndependent hxy
  -- Decompose x - y = d₁ + d₂ with d₁ ∈ S₁, d₂ ∈ S₂
  have hdiff : x - y ∈ N₁.stoichSubspace ⊔ N₂.stoichSubspace := by
    rw [← stoichSubspace_interconnect]
    have hx' : x - x₀ ∈ (N₁.interconnect N₂).stoichSubspace := hx.1
    have hy' : y - x₀ ∈ (N₁.interconnect N₂).stoichSubspace := hy.1
    simpa [sub_sub_sub_cancel_right] using
      (N₁.interconnect N₂).stoichSubspace.sub_mem hx' hy'
  obtain ⟨d₁, hd₁, d₂, hd₂, hd_eq⟩ := Submodule.mem_sup.mp hdiff
  -- Splice x on U with y on Uᶜ
  let x' : Concentration S := fun s => if s ∈ U then x s else y s
  have hx'_pos : ∀ s, 0 < x' s := fun s => by
    dsimp [x']; split_ifs
    · exact hx.2 s
    · exact hy.2 s
  have hx'_sub_y : x' - y = d₁ := by
    funext s
    have hds := congrFun hd_eq s
    simp only [Pi.sub_apply, Pi.add_apply] at hds ⊢
    by_cases hs : s ∈ U
    · have hd₂s : d₂ s = 0 := h.stoich_right_eq_zero hd₂ hs
      simp [x', hs, ← hds, hd₂s]
    · have hd₁s : d₁ s = 0 := h.stoich_left_eq_zero hd₁ hs
      simp [x', hs, hd₁s]
  have hx'_mem : x' ∈ N₁.positiveCompatibilityClass y :=
    ⟨by show x' - y ∈ N₁.stoichSubspace; rw [hx'_sub_y]; exact hd₁, hx'_pos⟩
  have hy_mem₁ : y ∈ N₁.positiveCompatibilityClass y :=
    ⟨by show y - y ∈ N₁.stoichSubspace; simp, hy.2⟩
  -- K₁ depends only on species in U
  have hK₁_eq : K₁.vectorField x' = K₁.vectorField x := by
    funext s
    rw [vectorField_apply, vectorField_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrate : K₁.rate r x' = K₁.rate r x :=
      K₁.rate_supportDep r fun t ht => by
        simp [x', h.upstream_source r t ht]
    rw [hrate]
  have hx'_eq_y : x' = y := h₁ y hx'_mem hy_mem₁ (hK₁_eq.trans he₁)
  -- Therefore d₁ = 0 and x - y = d₂ ∈ N₂.stoichSubspace
  have hd₁_zero : d₁ = 0 := by rw [← hx'_sub_y, hx'_eq_y, sub_self]
  have hx_mem₂ : x ∈ N₂.positiveCompatibilityClass y :=
    ⟨by show x - y ∈ N₂.stoichSubspace; rw [← hd_eq, hd₁_zero, zero_add]; exact hd₂, hx.2⟩
  have hy_mem₂ : y ∈ N₂.positiveCompatibilityClass y :=
    ⟨by show y - y ∈ N₂.stoichSubspace; simp, hy.2⟩
  exact h₂ y hx_mem₂ hy_mem₂ he₂

/-- **Cascade interconnection monostationarity**: a cascade interconnection of
class-injective component kinetics has at most one positive steady state per positive
compatibility class. -/
theorem cascade_subsingleton_steadyState
    {U : Set S} {N₁ N₂ : Network S} (h : CascadeDecoupled U N₁ N₂)
    {K₁ : Kinetics N₁} {K₂ : Kinetics N₂}
    (h₁ : ∀ z : Concentration S, K₁.InjectiveOnClass z)
    (h₂ : ∀ z : Concentration S, K₂.InjectiveOnClass z)
    {x₀ x y : Concentration S}
    (hx : x ∈ (N₁.interconnect N₂).positiveCompatibilityClass x₀)
    (hy : y ∈ (N₁.interconnect N₂).positiveCompatibilityClass x₀)
    (hsx : (N₁.interconnect N₂).IsKineticSteadyState (K₁.sum K₂) x)
    (hsy : (N₁.interconnect N₂).IsKineticSteadyState (K₁.sum K₂) y) : x = y :=
  (InjectiveOnClass.interconnect_of_cascadeDecoupled h h₁ h₂ x₀).sum_subsingleton_steadyState
    hx hy hsx hsy

/-- **Disjoint-species interconnection injectivity.** -/
theorem InjectiveOnClass.interconnect_of_disjointSpecies
    {N₁ N₂ : Network S} (h : N₁.DisjointSpecies N₂)
    {K₁ : Kinetics N₁} {K₂ : Kinetics N₂}
    (h₁ : ∀ z : Concentration S, K₁.InjectiveOnClass z)
    (h₂ : ∀ z : Concentration S, K₂.InjectiveOnClass z)
    (x₀ : Concentration S) :
    (K₁.sum K₂).InjectiveOnClass x₀ :=
  InjectiveOnClass.interconnect_of_cascadeDecoupled h.cascadeDecoupled h₁ h₂ x₀

/-- **Disjoint-species interconnection monostationarity.** -/
theorem disjointSpecies_subsingleton_steadyState
    {N₁ N₂ : Network S} (h : N₁.DisjointSpecies N₂)
    {K₁ : Kinetics N₁} {K₂ : Kinetics N₂}
    (h₁ : ∀ z : Concentration S, K₁.InjectiveOnClass z)
    (h₂ : ∀ z : Concentration S, K₂.InjectiveOnClass z)
    {x₀ x y : Concentration S}
    (hx : x ∈ (N₁.interconnect N₂).positiveCompatibilityClass x₀)
    (hy : y ∈ (N₁.interconnect N₂).positiveCompatibilityClass x₀)
    (hsx : (N₁.interconnect N₂).IsKineticSteadyState (K₁.sum K₂) x)
    (hsy : (N₁.interconnect N₂).IsKineticSteadyState (K₁.sum K₂) y) : x = y :=
  cascade_subsingleton_steadyState h.cascadeDecoupled h₁ h₂ hx hy hsx hsy

end Kinetics

/-- **Concordance is preserved under cascade interconnection.**
If `N₁` and `N₂` are cascade-decoupled and both are concordant, then `N₁.interconnect N₂`
is concordant (and therefore injective and monostationary for every weakly monotonic
kinetics, including mass action). -/
theorem concordant_interconnect_of_cascadeDecoupled
    {U : Set S} {N₁ N₂ : Network S} (h : CascadeDecoupled U N₁ N₂)
    (hc₁ : N₁.Concordant) (hc₂ : N₂.Concordant) :
    (N₁.interconnect N₂).Concordant := by
  rintro ⟨α, σ, hw⟩
  -- Split α ∈ ker L into α₁ ∈ ker L₁ and α₂ ∈ ker L₂ via stoichiometric independence
  let α₁ : N₁.R → ℝ := fun r => α (Sum.inl r)
  let α₂ : N₂.R → ℝ := fun r => α (Sum.inr r)
  have hsum_split :
      (∑ r : N₁.R, α₁ r • N₁.reactionVector r) + (∑ r : N₂.R, α₂ r • N₂.reactionVector r) = 0 := by
    have hker : ∑ r : N₁.R ⊕ N₂.R, α r • (N₁.interconnect N₂).reactionVector r = 0 := hw.mem_kerL
    rwa [Fintype.sum_sum_type] at hker
  have hmem₁ : ∑ r : N₁.R, α₁ r • N₁.reactionVector r ∈ N₁.stoichSubspace :=
    Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hmem₂ : ∑ r : N₂.R, α₂ r • N₂.reactionVector r ∈ N₂.stoichSubspace :=
    Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hker₁ : N₁.InKerL α₁ := by
    have hneg : ∑ r : N₁.R, α₁ r • N₁.reactionVector r ∈ N₂.stoichSubspace := by
      have heq : ∑ r : N₁.R, α₁ r • N₁.reactionVector r =
          -(∑ r : N₂.R, α₂ r • N₂.reactionVector r) := eq_neg_of_add_eq_zero_left hsum_split
      rw [heq]
      exact Submodule.neg_mem _ hmem₂
    have := Submodule.disjoint_def.mp h.stoichIndependent _ hmem₁ hneg
    exact this
  have hker₂ : N₂.InKerL α₂ := by
    unfold InKerL at hker₁ ⊢
    rw [hker₁, zero_add] at hsum_split
    exact hsum_split
  -- Split σ = σ₁ + σ₂ with σ₁ ∈ S₁, σ₂ ∈ S₂
  have hσ_sup : σ ∈ N₁.stoichSubspace ⊔ N₂.stoichSubspace := by
    rw [← stoichSubspace_interconnect]; exact hw.mem_stoich
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hσ_eq⟩ := Submodule.mem_sup.mp hσ_sup
  by_cases hσ₁_ne : σ₁ ≠ 0
  · -- Case 1: σ₁ ≠ 0 yields a ConcordanceWitness for N₁
    apply hc₁
    refine ⟨α₁, σ₁, hker₁, hσ₁, hσ₁_ne, ?_, ?_⟩
    · intro r hr
      obtain ⟨s, hsrc, hsign⟩ := hw.sign_match (Sum.inl r) hr
      have hsU : s ∈ U := h.upstream_source r s hsrc
      have hσs : σ s = σ₁ s := by
        have := congrFun hσ_eq s
        simp only [Pi.add_apply, h.stoich_right_eq_zero hσ₂ hsU, add_zero] at this
        exact this.symm
      exact ⟨s, hsrc, hσs ▸ hsign⟩
    · intro r hr
      rcases hw.sign_balance (Sum.inl r) hr with hall | ⟨s, s', hs, hs', hneg, hpos⟩
      · left
        intro s hsrc
        have hsU : s ∈ U := h.upstream_source r s hsrc
        have hσs : σ s = σ₁ s := by
          have := congrFun hσ_eq s
          simp only [Pi.add_apply, h.stoich_right_eq_zero hσ₂ hsU, add_zero] at this
          exact this.symm
        exact hσs ▸ hall s hsrc
      · right
        have hsU : s ∈ U := h.upstream_source r s hs
        have hs'U : s' ∈ U := h.upstream_source r s' hs'
        have hσs : σ s = σ₁ s := by
          have := congrFun hσ_eq s
          simp only [Pi.add_apply, h.stoich_right_eq_zero hσ₂ hsU, add_zero] at this
          exact this.symm
        have hσs' : σ s' = σ₁ s' := by
          have := congrFun hσ_eq s'
          simp only [Pi.add_apply, h.stoich_right_eq_zero hσ₂ hs'U, add_zero] at this
          exact this.symm
        exact ⟨s, s', hs, hs', hσs ▸ hneg, hσs' ▸ hpos⟩
  · -- Case 2: σ₁ = 0 so σ = σ₂ ∈ S₂ yields a ConcordanceWitness for N₂
    push Not at hσ₁_ne
    have hσ_eq₂ : σ = σ₂ := by rw [← hσ_eq, hσ₁_ne, zero_add]
    apply hc₂
    refine ⟨α₂, σ, hker₂, hσ_eq₂ ▸ hσ₂, hw.sigma_ne, ?_, ?_⟩
    · intro r hr
      exact hw.sign_match (Sum.inr r) hr
    · intro r hr
      exact hw.sign_balance (Sum.inr r) hr

/-- **Concordance is preserved under disjoint-species interconnection.** -/
theorem concordant_interconnect_of_disjointSpecies
    {N₁ N₂ : Network S} (h : N₁.DisjointSpecies N₂)
    (hc₁ : N₁.Concordant) (hc₂ : N₂.Concordant) :
    (N₁.interconnect N₂).Concordant :=
  concordant_interconnect_of_cascadeDecoupled h.cascadeDecoupled hc₁ hc₂

end Network

/-! ## Worked example: catalytic cascade `A ⇄ B` driving `A + C → A + D`, `D → C` -/

namespace Examples.CascadeInterconnect

open Network

/-- Four species encoded as `Fin 4`: upstream `0 (A), 1 (B)` and downstream `2 (C), 3 (D)`. -/
abbrev Sp := Fin 4

def cA : Complex Sp := fun i => if i = 0 then 1 else 0
def cB : Complex Sp := fun i => if i = 1 then 1 else 0
def cC : Complex Sp := fun i => if i = 2 then 1 else 0
def cD : Complex Sp := fun i => if i = 3 then 1 else 0
def cAC : Complex Sp := fun i => if i = 0 ∨ i = 2 then 1 else 0
def cAD : Complex Sp := fun i => if i = 0 ∨ i = 3 then 1 else 0

/-- Upstream network: `A ⇄ B` (`false`: `A → B`, `true`: `B → A`). -/
def N₁ : Network Sp where
  R := Bool
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | false => { source := cA, target := cB }
    | true => { source := cB, target := cA }

/-- Downstream network: `A + C → A + D` (`false`) and `D → C` (`true`). -/
def N₂ : Network Sp where
  R := Bool
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | false => { source := cAC, target := cAD }
    | true => { source := cD, target := cC }

/-- The upstream species subset `U = {0, 1}`. -/
def U : Set Sp := {s | s = 0 ∨ s = 1}

/-- `N₁` and `N₂` are cascade-decoupled relative to `{A, B}` (even though `N₂` reads `A`
as a catalyst!). -/
theorem cascadeDecoupled : CascadeDecoupled U N₁ N₂ where
  upstream_source r s hs := by
    cases r <;> fin_cases s <;> simp_all [N₁, cA, cB, U]
  upstream_target r s hs := by
    cases r <;> fin_cases s <;> simp_all [N₁, cA, cB, U]
  downstream_stoich r s hs := by
    cases r <;> fin_cases s <;> simp_all [N₂, reactionVector, cAC, cAD, cC, cD, U]

/-- `N₁` is concordant. -/
theorem concordant_N₁ : N₁.Concordant := by
  rintro ⟨α, σ, hker, hstoich, hne, hmatch, hbal⟩
  have hrel : σ 1 = -σ 0 ∧ σ 2 = 0 ∧ σ 3 = 0 := by
    refine Submodule.span_induction
      (p := fun w _ => w 1 = -w 0 ∧ w 2 = 0 ∧ w 3 = 0) ?_ ?_ ?_ ?_ hstoich
    · rintro w ⟨r, rfl⟩
      cases r <;> simp [N₁, reactionVector, cA, cB]
    · simp
    · intro x y _ _ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
      exact ⟨by simp [h1, k1]; ring, by simp [h2, k2], by simp [h3, k3]⟩
    · intro c x _ ⟨h1, h2, h3⟩
      exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩
  have hσA_ne : σ 0 ≠ 0 := by
    intro h0
    apply hne
    funext s; fin_cases s <;> simp_all
  have hα_eq : α false = α true := by
    have hA := inKerL_apply hker 0
    change ∑ r : Bool, α r * N₁.reactionVector r 0 = 0 at hA
    rw [Fintype.sum_bool] at hA
    simp [N₁, reactionVector, cA, cB] at hA
    linarith
  by_cases hα0 : α false = 0
  · rcases hbal false hα0 with hall | ⟨s, s', hs, hs', hneg, hpos⟩
    · exact hσA_ne (hall 0 (by simp [N₁, cA]))
    · fin_cases s <;> fin_cases s' <;> simp_all [N₁, cA]
      linarith
  · obtain ⟨s₁, hs₁, hsign₁⟩ := hmatch false hα0
    obtain ⟨s₂, hs₂, hsign₂⟩ := hmatch true (hα_eq ▸ hα0)
    have hs₁A : s₁ = 0 := by fin_cases s₁ <;> simp_all [N₁, cA]
    have hs₂B : s₂ = 1 := by fin_cases s₂ <;> simp_all [N₁, cB]
    subst hs₁A; subst hs₂B
    rw [← hα_eq] at hsign₂
    have hEq : SignType.sign (σ 0) = SignType.sign (σ 1) := hsign₁.trans hsign₂.symm
    rw [hrel.1] at hEq
    rcases lt_or_gt_of_ne hσA_ne with hlt | hgt
    · have h1 : SignType.sign (σ 0) = -1 := by
        change (if 0 < σ 0 then 1 else if σ 0 < 0 then -1 else 0) = -1
        simp [hlt, not_lt.mpr hlt.le]
      have h2 : SignType.sign (-σ 0) = 1 := by
        change (if 0 < -σ 0 then 1 else if -σ 0 < 0 then -1 else 0) = 1
        simp [neg_pos.mpr hlt]
      rw [h1, h2] at hEq; exact absurd hEq (by decide)
    · have h1 : SignType.sign (σ 0) = 1 := by
        change (if 0 < σ 0 then 1 else if σ 0 < 0 then -1 else 0) = 1
        simp [hgt]
      have h2 : SignType.sign (-σ 0) = -1 := by
        change (if 0 < -σ 0 then 1 else if -σ 0 < 0 then -1 else 0) = -1
        simp [neg_neg_of_pos hgt, not_lt.mpr (neg_neg_of_pos hgt).le]
      rw [h1, h2] at hEq; exact absurd hEq (by decide)

/-- `N₂` is concordant. -/
theorem concordant_N₂ : N₂.Concordant := by
  rintro ⟨α, σ, hker, hstoich, hne, hmatch, hbal⟩
  have hrel : σ 0 = 0 ∧ σ 1 = 0 ∧ σ 3 = -σ 2 := by
    refine Submodule.span_induction
      (p := fun w _ => w 0 = 0 ∧ w 1 = 0 ∧ w 3 = -w 2) ?_ ?_ ?_ ?_ hstoich
    · rintro w ⟨r, rfl⟩
      cases r <;> simp [N₂, reactionVector, cAC, cAD, cC, cD]
    · simp
    · intro x y _ _ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
      exact ⟨by simp [h1, k1], by simp [h2, k2], by simp [h3, k3]; ring⟩
    · intro c x _ ⟨h1, h2, h3⟩
      exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩
  have hσC_ne : σ 2 ≠ 0 := by
    intro h0
    apply hne
    funext s; fin_cases s <;> simp_all
  have hα_eq : α false = α true := by
    have hC := inKerL_apply hker 2
    change ∑ r : Bool, α r * N₂.reactionVector r 2 = 0 at hC
    rw [Fintype.sum_bool] at hC
    simp [N₂, reactionVector, cAC, cAD, cC, cD] at hC
    linarith
  by_cases hα0 : α false = 0
  · rcases hbal false hα0 with hall | ⟨s, s', hs, hs', hneg, hpos⟩
    · exact hσC_ne (hall 2 (by simp [N₂, cAC]))
    · fin_cases s <;> fin_cases s' <;> simp_all [N₂, cAC]
      linarith
  · obtain ⟨s₁, hs₁, hsign₁⟩ := hmatch false hα0
    obtain ⟨s₂, hs₂, hsign₂⟩ := hmatch true (hα_eq ▸ hα0)
    have hs₁_cases : s₁ = 0 ∨ s₁ = 2 := by fin_cases s₁ <;> simp_all [N₂, cAC]
    have hs₁C : s₁ = 2 := by
      rcases hs₁_cases with rfl | rfl
      · rw [hrel.1] at hsign₁
        have h0 : SignType.sign (0 : ℝ) = 0 := by
          change (if (0 : ℝ) < 0 then 1 else if (0 : ℝ) < 0 then -1 else 0) = 0; simp
        rw [h0] at hsign₁
        rcases lt_or_gt_of_ne hα0 with hlt | hgt
        · have hneg : SignType.sign (α false) = -1 := by
            change (if 0 < α false then 1 else if α false < 0 then -1 else 0) = -1
            simp [hlt, not_lt.mpr hlt.le]
          rw [hneg] at hsign₁; exact absurd hsign₁ (by decide)
        · have hpos : SignType.sign (α false) = 1 := by
            change (if 0 < α false then 1 else if α false < 0 then -1 else 0) = 1
            simp [hgt]
          rw [hpos] at hsign₁; exact absurd hsign₁ (by decide)
      · rfl
    have hs₂D : s₂ = 3 := by fin_cases s₂ <;> simp_all [N₂, cD]
    subst hs₁C; subst hs₂D
    rw [← hα_eq] at hsign₂
    have hEq : SignType.sign (σ 2) = SignType.sign (σ 3) := hsign₁.trans hsign₂.symm
    rw [hrel.2.2] at hEq
    rcases lt_or_gt_of_ne hσC_ne with hlt | hgt
    · have h1 : SignType.sign (σ 2) = -1 := by
        change (if 0 < σ 2 then 1 else if σ 2 < 0 then -1 else 0) = -1
        simp [hlt, not_lt.mpr hlt.le]
      have h2 : SignType.sign (-σ 2) = 1 := by
        change (if 0 < -σ 2 then 1 else if -σ 2 < 0 then -1 else 0) = 1
        simp [neg_pos.mpr hlt]
      rw [h1, h2] at hEq; exact absurd hEq (by decide)
    · have h1 : SignType.sign (σ 2) = 1 := by
        change (if 0 < σ 2 then 1 else if σ 2 < 0 then -1 else 0) = 1
        simp [hgt]
      have h2 : SignType.sign (-σ 2) = -1 := by
        change (if 0 < -σ 2 then 1 else if -σ 2 < 0 then -1 else 0) = -1
        simp [neg_neg_of_pos hgt, not_lt.mpr (neg_neg_of_pos hgt).le]
      rw [h1, h2] at hEq; exact absurd hEq (by decide)

/-- The catalytic cascade interconnection `N₁.interconnect N₂` is concordant. -/
theorem concordant_interconnect : (N₁.interconnect N₂).Concordant :=
  concordant_interconnect_of_cascadeDecoupled cascadeDecoupled concordant_N₁ concordant_N₂

end Examples.CascadeInterconnect

end CRNT
