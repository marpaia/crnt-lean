import CRNT.Multistationarity.InheritanceAddSpecies
import CRNT.Multistationarity.InheritanceDependent
import CRNT.Multistationarity.InheritanceCapacity
import CRNT.Multistationarity.OneReactionReversibleNondegenerate

/-!
# General Composable Inheritance of Nondegenerate Multistationarity (Leaf M11)

This module proves the general, arbitrary-rank, **composable** inheritance theorems of
Joshi–Shiu (2013) and Banaji–Pantea (*Inheritance of nondegenerate multistationarity in chemical
reaction networks*, SIAM J. Appl. Math. 78 (2018), Theorem 1):

* `CRNT.Network.HasNondegenerateMultistationarityClass`: a network admits positive rate constants
  and two distinct positive steady states in a single stoichiometric compatibility class, both
  nondegenerate relative to `N.stoichSubspace`.  Unlike the full-rank predicate, this holds for
  networks of **arbitrary stoichiometric rank** and is closed under all modifications below.
* **Modification 1 — Adding dependent reactions** (`nondegMultistationarity_inherited_dependent`):
  adding any network `M` whose reaction vectors lie in `N.stoichSubspace` preserves
  `HasNondegenerateMultistationarityClass` (with `N.stoichSubspace` unchanged).
* **Modification 2 — Adding a new species with inflow/outflow `0 ⇌ Y`**
  (`nondegMultistationarity_inherited_addSpecies_general`): removing the full-rank hypothesis
  `N.stoichSubspace = ⊤` from `InheritanceAddSpecies`, adding a new species `Y` to arbitrary
  complexes of `N` together with `0 ⇌ Y` preserves `HasNondegenerateMultistationarityClass` for
  **any rank** `N`.
* **Modification 3 — Splitting a reaction with an intermediate species**
  (`nondegMultistationarity_inherited_splitIntermediate`): replacing any reaction `r₀ : c₁ → c₂`
  of `N` by the two-step pathway `c₁ → Y → c₂` with a new intermediate species `Y` preserves
  `HasNondegenerateMultistationarityClass` for **any rank** `N`.

Because every modification outputs `HasNondegenerateMultistationarityClass`, any finite sequence
of dependent-reaction additions, species additions, and intermediate splittings preserves
nondegenerate multistationarity and multistationarity capacity.
-/

set_option maxHeartbeats 800000

namespace CRNT
namespace Network

open Filter Topology
open scoped BigOperators

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Class-relative nondegenerate multistationarity -/

/-- A network has **class-relative nondegenerate multistationarity** when there exist positive rate
constants `κ` and two distinct positive steady states in the same stoichiometric compatibility
class, each nondegenerate relative to `N.stoichSubspace`. -/
def HasNondegenerateMultistationarityClass (N : Network S) : Prop :=
  ∃ (κ : N.RateConstants) (x₁ x₂ : Concentration S),
    x₁.Positive ∧ x₂.Positive ∧ x₁ ≠ x₂ ∧
    x₁ - x₂ ∈ N.stoichSubspace ∧
    N.IsMassActionSteadyState κ x₁ ∧
    N.IsMassActionSteadyState κ x₂ ∧
    (∀ v ∈ N.stoichSubspace, N.massActionJacobianCLM κ x₁ v = 0 → v = 0) ∧
    (∀ v ∈ N.stoichSubspace, N.massActionJacobianCLM κ x₂ v = 0 → v = 0)

theorem HasNondegenerateMultistationarityClass.hasMultistationarityCapacity {N : Network S}
    (h : N.HasNondegenerateMultistationarityClass) : N.HasMultistationarityCapacity := by
  obtain ⟨κ, x₁, x₂, hx₁, hx₂, hne, hcls, hss₁, hss₂, _, _⟩ := h
  refine ⟨κ, x₁, x₁, x₂, ⟨by show x₁ - x₁ ∈ N.stoichSubspace; rw [sub_self]; exact Submodule.zero_mem _, hx₁⟩,
    ⟨by show x₂ - x₁ ∈ N.stoichSubspace; have : x₂ - x₁ = -(x₁ - x₂) := by abel
        rw [this]; exact N.stoichSubspace.neg_mem hcls,
      hx₂⟩, hss₁, hss₂, hne⟩

/-- `HasNondegenerateMultistationarityClass` is equivalent to the repository's existing
`HasNondegenerateMultistationarity` predicate, connecting all arbitrary-rank inheritance theorems
directly to the one- and two-reaction atom classifications. -/
theorem hasNondegenerateMultistationarityClass_iff {N : Network S} :
    N.HasNondegenerateMultistationarityClass ↔ N.HasNondegenerateMultistationarity := by
  constructor
  · rintro ⟨κ, x₁, x₂, hx₁, hx₂, hne, hcls, hss₁, hss₂, hnd₁, hnd₂⟩
    refine ⟨κ, x₁, x₁, x₂,
      ⟨by show x₁ - x₁ ∈ N.stoichSubspace; rw [sub_self]; exact Submodule.zero_mem _, hx₁⟩,
      ⟨by show x₂ - x₁ ∈ N.stoichSubspace; have : x₂ - x₁ = -(x₁ - x₂) := by abel
          rw [this]; exact N.stoichSubspace.neg_mem hcls, hx₂⟩,
      hss₁, hss₂, hne, hnd₁, hnd₂⟩
  · rintro ⟨κ, x₀, x₁, x₂, ⟨hx₁c, hx₁p⟩, ⟨hx₂c, hx₂p⟩, hss₁, hss₂, hne, hnd₁, hnd₂⟩
    refine ⟨κ, x₁, x₂, hx₁p, hx₂p, hne, ?_, hss₁, hss₂, hnd₁, hnd₂⟩
    have hdiff : x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) := by abel
    rw [hdiff]
    exact Submodule.sub_mem _ hx₁c hx₂c

theorem HasNondegenerateMultistationarityClass.of_fullRank {N : Network S}
    (hS : N.stoichSubspace = ⊤) (κ : N.RateConstants) {x₁ x₂ : Concentration S}
    (hx₁ : x₁.Positive) (hx₂ : x₂.Positive) (hne : x₁ ≠ x₂)
    (hss₁ : N.IsMassActionSteadyState κ x₁) (hss₂ : N.IsMassActionSteadyState κ x₂)
    (hnd₁ : (fderiv ℝ (N.massActionVectorField κ) x₁).IsInvertible)
    (hnd₂ : (fderiv ℝ (N.massActionVectorField κ) x₂).IsInvertible) :
    N.HasNondegenerateMultistationarityClass := by
  refine ⟨κ, x₁, x₂, hx₁, hx₂, hne, by rw [hS]; trivial, hss₁, hss₂, ?_, ?_⟩
  · intro v _ hv
    rw [← fderiv_eq_jacobian] at hv
    obtain ⟨A, hA⟩ := hnd₁
    have h1 : (A : Concentration S →L[ℝ] Concentration S) v =
        (A : Concentration S →L[ℝ] Concentration S) 0 := by rw [hA, hv, map_zero]
    exact A.injective (by simpa using h1)
  · intro v _ hv
    rw [← fderiv_eq_jacobian] at hv
    obtain ⟨A, hA⟩ := hnd₂
    have h1 : (A : Concentration S →L[ℝ] Concentration S) v =
        (A : Concentration S →L[ℝ] Concentration S) 0 := by rw [hA, hv, map_zero]
    exact A.injective (by simpa using h1)

/-! ## 2. Composable inheritance under adding dependent reactions (arbitrary rank) -/

/-- Adding reactions whose vectors lie in `N.stoichSubspace` leaves the stoichiometric subspace
unchanged. -/
theorem stoichSubspace_union_of_dependent (N M : Network S)
    (hdep : ∀ r : M.R, M.reactionVector r ∈ N.stoichSubspace) :
    (N.union M).stoichSubspace = N.stoichSubspace := by
  apply le_antisymm
  · unfold stoichSubspace
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r | r, rfl⟩
    · exact N.reactionVector_mem_stoichSubspace r
    · exact hdep r
  · exact stoichSubspace_le_union N M

/-- The Jacobian of `N.union M` at `y` is the linear combination `J_N(y) + ε • J_M(y)`. -/
theorem massActionJacobianCLM_union {N M : Network S} (κ : N.RateConstants)
    (κM : M.RateConstants) {ε : ℝ} (hε : 0 < ε) (y : Concentration S) :
    (N.union M).massActionJacobianCLM (unionRates κ κM ε hε) y =
      N.massActionJacobianCLM κ y + ε • M.massActionJacobianCLM κM y := by
  have h1 := (N.union M).massActionVectorField_hasFDerivAt (unionRates κ κM ε hε) y
  have h2 := (N.massActionVectorField_hasFDerivAt κ y).add
    ((M.massActionVectorField_hasFDerivAt κM y).const_smul ε)
  have heq : (N.union M).massActionVectorField (unionRates κ κM ε hε) =
      fun x => N.massActionVectorField κ x + ε • M.massActionVectorField κM x := by
    funext x; exact massActionVectorField_union κ κM ε hε x
  rw [heq] at h1
  exact h1.unique h2

/-- **Composable inheritance under adding dependent reactions (arbitrary rank).**
Adding reactions `M` whose vectors lie in `N.stoichSubspace` preserves class-relative
nondegenerate multistationarity. -/
theorem nondegMultistationarity_inherited_dependent (N M : Network S)
    (hdep : ∀ r : M.R, M.reactionVector r ∈ N.stoichSubspace)
    (hN : N.HasNondegenerateMultistationarityClass) :
    (N.union M).HasNondegenerateMultistationarityClass := by
  classical
  obtain ⟨κ, x₁, x₂, hx₁, hx₂, hne, hcls, hss₁, hss₂, hnd₁, hnd₂⟩ := hN
  let κM : M.RateConstants := ⟨fun _ => 1, fun _ => one_pos⟩
  obtain ⟨ψ₁, h₁0, h₁c, h₁S, h₁e⟩ := eventually_steadyState_branch_dependent N M κ κM hdep hss₁ hnd₁
  obtain ⟨ψ₂, h₂0, h₂c, h₂S, h₂e⟩ := eventually_steadyState_branch_dependent N M κ κM hdep hss₂ hnd₂
  set V := N.stoichSubspace with hV
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P : (S → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto W hW)
  have hPid : ∀ x (hx : x ∈ V), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW ⟨x, hx⟩
  -- Reduced Jacobian family D(ε, y) = P ∘ (J_N(y) + ε J_M(y)) ∘ ι on V
  let D : ℝ × (S → ℝ) → (V →L[ℝ] V) := fun p =>
    P ∘L (fderiv ℝ (N.massActionVectorField κ) p.2 +
      p.1 • fderiv ℝ (M.massActionVectorField κM) p.2) ∘L V.subtypeL
  have hDc : Continuous D := by
    have h1 := (N.contDiff_massActionVectorField κ).continuous_fderiv (by simp)
    have h2 := (M.contDiff_massActionVectorField κM).continuous_fderiv (by simp)
    have hJ : Continuous (fun p : ℝ × (S → ℝ) =>
        fderiv ℝ (N.massActionVectorField κ) p.2 +
          p.1 • fderiv ℝ (M.massActionVectorField κM) p.2) :=
      (h1.comp continuous_snd).add (continuous_fst.smul (h2.comp continuous_snd))
    exact (ContinuousLinearMap.compL ℝ V (S → ℝ) V P).continuous.comp
      (hJ.clm_comp continuous_const)
  have hinv_at : ∀ {x₀ : Concentration S} {ψ : ℝ → (S → ℝ)},
      ψ 0 = x₀ → ContinuousAt ψ 0 →
      (∀ v ∈ V, N.massActionJacobianCLM κ x₀ v = 0 → v = 0) →
      ∀ᶠ ε in 𝓝 (0 : ℝ), (D (ε, ψ ε)).IsInvertible := by
    intro x₀ ψ hψ0 hψc hnd
    have hD0 : D (0, ψ 0) = P ∘L N.massActionJacobianCLM κ x₀ ∘L V.subtypeL := by
      ext v
      simp only [D, hψ0, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
        fderiv_eq_jacobian]
    have hinj0 : Function.Injective (D (0, ψ 0)) := by
      rw [hD0, injective_iff_map_eq_zero]
      intro u hu
      have hmem := N.massActionJacobianCLM_mem_stoichSubspace κ x₀ (u : S → ℝ)
      have h0 : N.massActionJacobianCLM κ x₀ (u : S → ℝ) = 0 := by
        have := congrArg Subtype.val hu
        simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at this
        rw [hPid _ hmem] at this
        simpa using this
      exact Subtype.ext (hnd u u.2 h0)
    have hinv0 : (D (0, ψ 0)).IsInvertible := by
      let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo (D (0, ψ 0) : V →ₗ[ℝ] V) hinj0
      exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩
    have hc : ContinuousAt (fun ε => D (ε, ψ ε)) 0 :=
      hDc.continuousAt.comp (continuousAt_id.prodMk hψc)
    exact hc.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hinv0)
  have hopen : IsOpen {x : S → ℝ | ∀ s, 0 < x s} := by
    have : {x : S → ℝ | ∀ s, 0 < x s} = ⋂ s, {x : S → ℝ | 0 < x s} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (continuous_apply s)
  have hpos₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, 0 < ψ₁ ε s :=
    h₁c.preimage_mem_nhds (hopen.mem_nhds (by rw [h₁0]; exact hx₁))
  have hpos₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, 0 < ψ₂ ε s :=
    h₂c.preimage_mem_nhds (hopen.mem_nhds (by rw [h₂0]; exact hx₂))
  have hsep : ∀ᶠ ε in 𝓝 (0 : ℝ), ψ₁ ε ≠ ψ₂ ε := by
    have hc : ContinuousAt (fun ε => (ψ₁ ε, ψ₂ ε)) 0 := h₁c.prodMk h₂c
    exact hc.preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (by simpa [h₁0, h₂0] using hne))
  have hall := (((h₁e.and h₂e).and (hpos₁.and hpos₂)).and hsep).and
    ((hinv_at h₁0 h₁c hnd₁).and (hinv_at h₂0 h₂c hnd₂))
  obtain ⟨ε, ⟨⟨⟨⟨e₁, e₂⟩, p₁, p₂⟩, hs⟩, i₁, i₂⟩, hε⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hS_eq := stoichSubspace_union_of_dependent N M hdep
  refine ⟨unionRates κ κM ε hε, ψ₁ ε, ψ₂ ε, p₁, p₂, hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS_eq]
    have e : ψ₁ ε - ψ₂ ε = (ψ₁ ε - x₁) - (ψ₂ ε - x₂) + (x₁ - x₂) := by abel
    rw [e]; exact Submodule.add_mem _ (Submodule.sub_mem _ (h₁S ε) (h₂S ε)) hcls
  · intro s; rw [massActionVectorField_union]; exact congrFun e₁ s
  · intro s; rw [massActionVectorField_union]; exact congrFun e₂ s
  · intro v hv hj
    rw [hS_eq] at hv
    obtain ⟨A, hA⟩ := i₁
    have hDu : D (ε, ψ₁ ε) ⟨v, hv⟩ = 0 := by
      simp only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        fderiv_eq_jacobian]
      rw [← massActionJacobianCLM_union κ κM hε, hj, map_zero]
    have h1 : (A : V →L[ℝ] V) ⟨v, hv⟩ = (A : V →L[ℝ] V) 0 := by rw [hA, hDu, map_zero]
    exact congrArg Subtype.val (A.injective h1)
  · intro v hv hj
    rw [hS_eq] at hv
    obtain ⟨A, hA⟩ := i₂
    have hDu : D (ε, ψ₂ ε) ⟨v, hv⟩ = 0 := by
      simp only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        fderiv_eq_jacobian]
      rw [← massActionJacobianCLM_union κ κM hε, hj, map_zero]
    have h1 : (A : V →L[ℝ] V) ⟨v, hv⟩ = (A : V →L[ℝ] V) 0 := by rw [hA, hDu, map_zero]
    exact congrArg Subtype.val (A.injective h1)

/-! ## 3. Composable inheritance under adding a species with `0 ⇌ Y` (arbitrary rank) -/

/-- For any network `N` (of arbitrary stoichiometric rank), a vector `w : Option S → ℝ` lies in
`(N.addSpecies a b).stoichSubspace` iff its `S`-restriction lies in `N.stoichSubspace`. -/
theorem mem_addSpecies_stoichSubspace_iff (N : Network S) (a b : N.R → ℕ)
    (w : Option S → ℝ) :
    w ∈ (N.addSpecies a b).stoichSubspace ↔ (fun s => w (some s)) ∈ N.stoichSubspace := by
  classical
  have hin : ∀ r, (N.addSpecies a b).reactionVector (Sum.inl r) =
      fun o => Option.elim o ((b r : ℝ) - a r) (N.reactionVector r) := by
    intro r; funext o; cases o <;> simp [reactionVector_apply, addSpecies, extC]
  have hflow0 : (N.addSpecies a b).reactionVector (Sum.inr 0) = Pi.single none 1 := by
    funext o; cases o <;> simp [reactionVector_apply, addSpecies, extC]
  have hflow1 : (N.addSpecies a b).reactionVector (Sum.inr 1) = Pi.single none (-1) := by
    funext o; cases o <;> simp [reactionVector_apply, addSpecies, extC]
  constructor
  · intro hw
    refine Submodule.span_induction (p := fun u _ => (fun s => u (some s)) ∈ N.stoichSubspace)
      ?_ ?_ ?_ ?_ hw
    · rintro u ⟨r | i, rfl⟩
      · have : (fun s => (N.addSpecies a b).reactionVector (Sum.inl r) (some s)) =
            N.reactionVector r := by funext s; simp [hin]
        rw [this]; exact N.reactionVector_mem_stoichSubspace r
      · fin_cases i
        · have : (fun s => (N.addSpecies a b).reactionVector (Sum.inr 0) (some s)) = 0 := by
            funext s; simp [hflow0]
          change (fun s => (N.addSpecies a b).reactionVector (Sum.inr 0) (some s)) ∈ N.stoichSubspace
          rw [this]; exact Submodule.zero_mem _
        · have : (fun s => (N.addSpecies a b).reactionVector (Sum.inr 1) (some s)) = 0 := by
            funext s; simp [hflow1]
          change (fun s => (N.addSpecies a b).reactionVector (Sum.inr 1) (some s)) ∈ N.stoichSubspace
          rw [this]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; exact Submodule.smul_mem _ c hx
  · intro hv
    unfold stoichSubspace reactionVectors at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    have hw : w = ∑ r, c r • (N.addSpecies a b).reactionVector (Sum.inl r) +
        (w none - ∑ r, c r * ((b r : ℝ) - a r)) • (N.addSpecies a b).reactionVector (Sum.inr 0) := by
      funext o
      cases o with
      | none => simp [hin, hflow0, Finset.sum_apply]
      | some s =>
        have := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp [hin, hflow0, Finset.sum_apply, reactionVector_apply] at this ⊢
        linarith
    rw [hw]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)
    · exact (N.addSpecies a b).reactionVector_mem_stoichSubspace (Sum.inl r)
    · exact (N.addSpecies a b).reactionVector_mem_stoichSubspace (Sum.inr 0)

/-- The `S`-restriction of `(N.extNet a b).massActionVectorField` always lies in
`N.stoichSubspace`. -/
theorem extNet_field_restrictSome_mem (N : Network S) (κ : N.RateConstants) (a b : N.R → ℕ)
    (z : Concentration (Option S)) :
    restrictSome ((N.extNet a b).massActionVectorField (extRates κ a b) z) ∈ N.stoichSubspace := by
  have heq : restrictSome ((N.extNet a b).massActionVectorField (extRates κ a b) z) =
      ∑ r : N.R, ((N.extNet a b).massActionRate (extRates κ a b) r z) • N.reactionVector r := by
    funext s
    simp only [restrictSome, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      massActionVectorField_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
  rw [heq]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (N.reactionVector_mem_stoichSubspace r)

/-- **Class-relative branch persistence for adding a species (arbitrary rank).** -/
theorem eventually_steadyState_branch_addSpecies_general (N : Network S) (κ : N.RateConstants)
    (a b : N.R → ℕ) {x₀ : Concentration S} (hss : N.IsMassActionSteadyState κ x₀)
    (hnd : ∀ v ∈ N.stoichSubspace, N.massActionJacobianCLM κ x₀ v = 0 → v = 0) :
    ∃ ψ : ℝ → (Option S → ℝ), ψ 0 = sliceOne x₀ ∧ ContinuousAt ψ 0 ∧
      (∀ ε, ψ ε - sliceOne x₀ ∈ (N.addSpecies a b).stoichSubspace) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), addSpeciesG N κ a b (ε, ψ ε) = 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (hε : 0 < ε) (w : Option S → ℝ),
        w ∈ (N.addSpecies a b).stoichSubspace →
        (N.addSpecies a b).massActionJacobianCLM (addSpeciesRates κ a b (1 / ε) (by positivity))
          (ψ ε) w = 0 → w = 0) := by
  classical
  set V := N.stoichSubspace with hV
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P : (S → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto W hW)
  have hPid : ∀ x (hx : x ∈ V), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW ⟨x, hx⟩
  -- Embed V × ℝ into Option S → ℝ via (v, t) ↦ (t, v)
  let emb : V × ℝ →L[ℝ] (Option S → ℝ) :=
    (sliceLin ∘L V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ) +
    ((ContinuousLinearMap.snd ℝ V ℝ).smulRight (Pi.single none 1 : Option S → ℝ))
  have hemb_apply : ∀ (p : V × ℝ) (o : Option S),
      emb p o = Option.elim o p.2 (p.1 : S → ℝ) := by
    intro p o; cases o <;> simp [emb, sliceLin]
  -- Project Option S → ℝ onto V × ℝ via u ↦ (P (restrictSome u), u none)
  let proj : (Option S → ℝ) →L[ℝ] V × ℝ :=
    (P ∘L restrictSome).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none)
  -- Reduced map H : ℝ × (V × ℝ) → V × ℝ
  let H : ℝ × (V × ℝ) → V × ℝ := fun q =>
    proj (addSpeciesG N κ a b (q.1, sliceOne x₀ + emb q.2))
  have hH_cd : ContDiffAt ℝ 1 H (0, (0, 0)) := by
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × (V × ℝ) => (q.1, sliceOne x₀ + emb q.2)) :=
      contDiff_fst.prodMk (contDiff_const.add (emb.contDiff.comp contDiff_snd))
    have hG_cd : ContDiff ℝ ⊤ (addSpeciesG N κ a b) := by
      unfold addSpeciesG
      have hF : ContDiff ℝ ⊤ (fun p : ℝ × (Option S → ℝ) =>
          (N.extNet a b).massActionVectorField (extRates κ a b) p.2) :=
        ((N.extNet a b).contDiff_massActionVectorField (extRates κ a b)).comp contDiff_snd
      have hFn : ContDiff ℝ ⊤ (fun p : ℝ × (Option S → ℝ) =>
          (N.extNet a b).massActionVectorField (extRates κ a b) p.2 none) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none).contDiff).comp hF
      have hpn : ContDiff ℝ ⊤ (fun p : ℝ × (Option S → ℝ) => p.2 none) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none).contDiff).comp
          contDiff_snd
      exact hF.add ((((contDiff_fst.sub contDiff_const).mul hFn).add
        (contDiff_const.sub hpn)).smul contDiff_const)
    exact ((proj.contDiff.comp (hG_cd.comp h1)).of_le (by simp)).contDiffAt
  -- State derivative of addSpeciesG at (ε, z)
  let DG : ℝ × (Option S → ℝ) → ((Option S → ℝ) →L[ℝ] (Option S → ℝ)) := fun p =>
    let J₁ := fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2
    let pnone : (Option S → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none
    let e : Option S → ℝ := Pi.single none 1
    J₁ + ((p.1 - 1) • (pnone ∘L J₁) - pnone).smulRight e
  have hDG_has : ∀ p : ℝ × (Option S → ℝ),
      HasFDerivAt (fun z => addSpeciesG N κ a b (p.1, z)) (DG p) p.2 := by
    intro p
    have hF1 : HasFDerivAt ((N.extNet a b).massActionVectorField (extRates κ a b))
        (fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) p.2 :=
      (((N.extNet a b).contDiff_massActionVectorField (extRates κ a b)).differentiable
        (by simp) p.2).hasFDerivAt
    let pnone : (Option S → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none
    have hF1n : HasFDerivAt (fun z => (N.extNet a b).massActionVectorField (extRates κ a b) z none)
        (pnone ∘L fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) p.2 :=
      pnone.hasFDerivAt.comp p.2 hF1
    have hzn : HasFDerivAt (fun z : Option S → ℝ => 1 - z none) (-pnone) p.2 := by
      have heq : (fun z : Option S → ℝ => 1 - z none) = fun z => 1 + -(pnone z) := by
        funext z; simp [pnone, sub_eq_add_neg]
      rw [heq]
      exact (pnone.hasFDerivAt.neg).const_add 1
    have hsc : HasFDerivAt
        (fun z => (p.1 - 1) * (N.extNet a b).massActionVectorField (extRates κ a b) z none +
          (1 - z none))
        ((p.1 - 1) • (pnone ∘L fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2)
          - pnone) p.2 := by
      have hadd := (hF1n.const_mul (p.1 - 1)).add hzn
      rw [sub_eq_add_neg]
      exact hadd
    exact hF1.add (hsc.smul_const (Pi.single none 1 : Option S → ℝ))
  have hDG_cont : Continuous DG := by
    have hJ1 : Continuous (fun p : ℝ × (Option S → ℝ) =>
        fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) :=
      (((N.extNet a b).contDiff_massActionVectorField (extRates κ a b)).continuous_fderiv
        (by simp)).comp continuous_snd
    let pnone : (Option S → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none
    have hcomp : Continuous (fun p : ℝ × (Option S → ℝ) => pnone ∘L
        fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) :=
      (ContinuousLinearMap.compL ℝ (Option S → ℝ) (Option S → ℝ) ℝ pnone).continuous.comp hJ1
    have hsc : Continuous (fun p : ℝ × (Option S → ℝ) =>
        (p.1 - 1) • (pnone ∘L
          fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) - pnone) :=
      ((continuous_fst.sub continuous_const).smul hcomp).sub continuous_const
    have hsm : Continuous (fun p : ℝ × (Option S → ℝ) =>
        ((p.1 - 1) • (pnone ∘L
          fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) p.2) - pnone).smulRight
          (Pi.single none 1 : Option S → ℝ)) :=
      (ContinuousLinearMap.smulRightL ℝ (Option S → ℝ) (Option S → ℝ)
        |>.flip (Pi.single none 1 : Option S → ℝ)).continuous.comp hsc
    exact hJ1.add hsm
  -- Reduced state derivative D(ε, z) = proj ∘ DG(ε, z) ∘ emb on V × ℝ
  let D : ℝ × (Option S → ℝ) → (V × ℝ →L[ℝ] V × ℝ) := fun p => proj ∘L DG p ∘L emb
  have hD_cont : Continuous D :=
    (ContinuousLinearMap.compL ℝ (V × ℝ) (Option S → ℝ) (V × ℝ) proj).continuous.comp
      (hDG_cont.clm_comp continuous_const)
  -- Partial derivative of H in (v, t) at (0, (0, 0)) equals D(0, sliceOne x₀)
  have hpart : fderiv ℝ H (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ) =
      D (0, sliceOne x₀) := by
    have hdiff : DifferentiableAt ℝ H (0, (0, 0)) := hH_cd.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun u : V × ℝ => H (0, u))
        (fderiv ℝ H (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ)) (0, 0) :=
      hdiff.hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right (0 : ℝ) (0, 0))
    have hdirect : HasFDerivAt (fun u : V × ℝ => H (0, u)) (D (0, sliceOne x₀)) (0, 0) := by
      have hin : HasFDerivAt (fun u : V × ℝ => sliceOne x₀ + emb u) emb (0, 0) :=
        emb.hasFDerivAt.const_add (sliceOne x₀)
      have hG0 : HasFDerivAt (fun z => addSpeciesG N κ a b (0, z)) (DG (0, sliceOne x₀))
          (sliceOne x₀ + emb (0, 0)) := by
        have hzero : sliceOne x₀ + emb (0, 0) = sliceOne x₀ := by
          change sliceOne x₀ + emb 0 = sliceOne x₀; rw [map_zero, add_zero]
        rw [hzero]; exact hDG_has (0, sliceOne x₀)
      have hcomp0 : HasFDerivAt (fun u : V × ℝ => addSpeciesG N κ a b (0, sliceOne x₀ + emb u))
          (DG (0, sliceOne x₀) ∘L emb) (0, 0) :=
        HasFDerivAt.comp (0, 0) (g := fun z => addSpeciesG N κ a b (0, z)) hG0 hin
      exact proj.hasFDerivAt.comp (0, 0) hcomp0
    exact hcomp.unique hdirect
  -- Slice derivative identity: restrictSome ∘ J₁(sliceOne x₀) ∘ sliceLin = J_N(x₀)
  have hslice : restrictSome ∘L
      fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) (sliceOne x₀) ∘L sliceLin =
      N.massActionJacobianCLM κ x₀ := by
    have h1 : HasFDerivAt (fun x => sliceOne x) sliceLin x₀ := by
      have : (fun x => sliceOne x) = fun x => sliceOne (0 : Concentration S) + sliceLin x := by
        funext x o; cases o <;> simp [sliceOne, sliceLin]
      rw [this]; exact sliceLin.hasFDerivAt.const_add _
    have h2 : HasFDerivAt
        (fun x => restrictSome ((N.extNet a b).massActionVectorField (extRates κ a b) (sliceOne x)))
        (restrictSome ∘L
          fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) (sliceOne x₀) ∘L
          sliceLin) x₀ :=
      restrictSome.hasFDerivAt.comp x₀
        (((((N.extNet a b).contDiff_massActionVectorField (extRates κ a b)).differentiable
          (by simp) (sliceOne x₀)).hasFDerivAt).comp x₀ h1)
    have heq : (fun x => restrictSome ((N.extNet a b).massActionVectorField (extRates κ a b)
        (sliceOne x))) = N.massActionVectorField κ := by
      funext x s; exact N.extNet_field_some κ a b x s
    rw [heq] at h2
    exact h2.unique (N.massActionVectorField_hasFDerivAt κ x₀)
  -- Injectivity and invertibility of D(0, sliceOne x₀)
  have hinv0 : (D (0, sliceOne x₀)).IsInvertible := by
    have hinj : Function.Injective (D (0, sliceOne x₀)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, t⟩ hvt
      have h2 : (D (0, sliceOne x₀) (v, t)).2 = 0 := congrArg Prod.snd hvt
      have ht : t = 0 := by
        simp only [D, DG, proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.proj_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, sub_apply,
          smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_same, mul_one, zero_sub, neg_one_mul] at h2
        have hemb_none : emb (v, t) none = t := hemb_apply (v, t) none
        linarith
      subst ht
      have h1 : (D (0, sliceOne x₀) (v, 0)).1 = 0 := congrArg Prod.fst hvt
      have hemb_v : emb (v, 0) = sliceLin (v : S → ℝ) := by
        funext o; cases o <;> simp [emb, sliceLin]
      have hRS : restrictSome (DG (0, sliceOne x₀) (emb (v, 0))) =
          N.massActionJacobianCLM κ x₀ (v : S → ℝ) := by
        rw [← hslice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hemb_v]
        funext s
        simp [DG, restrictSome]
      have hPv : P (N.massActionJacobianCLM κ x₀ (v : S → ℝ)) = 0 := by
        rw [← hRS]; exact h1
      have hmem := N.massActionJacobianCLM_mem_stoichSubspace κ x₀ (v : S → ℝ)
      have hJv : N.massActionJacobianCLM κ x₀ (v : S → ℝ) = 0 := by
        have := congrArg Subtype.val hPv
        rw [hPid _ hmem] at this
        simpa using this
      have hv0 : (v : S → ℝ) = 0 := hnd v v.2 hJv
      exact Prod.ext (Subtype.ext hv0) rfl
    let e : (V × ℝ) ≃ₗ[ℝ] (V × ℝ) :=
      LinearEquiv.ofInjectiveEndo (D (0, sliceOne x₀) : (V × ℝ) →ₗ[ℝ] (V × ℝ)) hinj
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hinv_part : (fderiv ℝ H (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ)).IsInvertible := by
    rw [hpart]; exact hinv0
  set φ := hH_cd.implicitFunction one_ne_zero hinv_part with hφ
  let ψ : ℝ → (Option S → ℝ) := fun ε => sliceOne x₀ + emb (φ ε)
  have hψ0 : ψ 0 = sliceOne x₀ := by
    have hφ0 : φ 0 = (0, 0) := hH_cd.implicitFunction_apply_self one_ne_zero hinv_part
    change sliceOne x₀ + emb (φ 0) = sliceOne x₀
    rw [hφ0]; change sliceOne x₀ + emb 0 = sliceOne x₀; rw [map_zero, add_zero]
  have hψc : ContinuousAt ψ 0 :=
    continuousAt_const.add (emb.continuous.continuousAt.comp
      (hH_cd.contDiffAt_implicitFunction one_ne_zero hinv_part).continuousAt)
  have hH0 : H (0, (0, 0)) = 0 := by
    have hG0 : addSpeciesG N κ a b (0, sliceOne x₀) = 0 := by
      funext o
      cases o with
      | none => simp [addSpeciesG, sliceOne]
      | some s =>
        simp only [addSpeciesG, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (Option.some_ne_none s), mul_zero, add_zero, Pi.zero_apply]
        unfold sliceOne; rw [N.extNet_field_some κ a b x₀ s]; exact hss s
    have hzero : sliceOne x₀ + emb (0, 0) = sliceOne x₀ := by
      change sliceOne x₀ + emb 0 = sliceOne x₀; rw [map_zero, add_zero]
    show proj (addSpeciesG N κ a b (0, sliceOne x₀ + emb (0, 0))) = 0
    rw [hzero, hG0, map_zero]
  have hG_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), addSpeciesG N κ a b (ε, ψ ε) = 0 := by
    filter_upwards [hH_cd.eventually_apply_implicitFunction one_ne_zero hinv_part] with ε hε
    rw [← hφ] at hε
    have hHε : H (ε, φ ε) = 0 := by rw [hε, hH0]
    have hnone : addSpeciesG N κ a b (ε, ψ ε) none = 0 := congrArg Prod.snd hHε
    have hsome : P (restrictSome (addSpeciesG N κ a b (ε, ψ ε))) = 0 := congrArg Prod.fst hHε
    have hRS_eq : restrictSome (addSpeciesG N κ a b (ε, ψ ε)) =
        restrictSome ((N.extNet a b).massActionVectorField (extRates κ a b) (ψ ε)) := by
      funext s; simp [addSpeciesG, restrictSome]
    have hmem : restrictSome (addSpeciesG N κ a b (ε, ψ ε)) ∈ V := by
      rw [hRS_eq]; exact extNet_field_restrictSome_mem N κ a b (ψ ε)
    have hRS0 : restrictSome (addSpeciesG N κ a b (ε, ψ ε)) = 0 := by
      have := congrArg Subtype.val hsome
      rw [hPid _ hmem] at this; simpa using this
    funext o
    cases o with
    | none => exact hnone
    | some s => exact congrFun hRS0 s
  have hD_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), (D (ε, ψ ε)).IsInvertible := by
    have hc : ContinuousAt (fun ε => D (ε, ψ ε)) 0 :=
      hD_cont.continuousAt.comp (continuousAt_id.prodMk hψc)
    exact hc.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds (by rwa [hψ0]))
  refine ⟨ψ, hψ0, hψc, ?_, hG_ev, ?_⟩
  · intro ε
    rw [mem_addSpecies_stoichSubspace_iff]
    have : (fun s => (ψ ε - sliceOne x₀) (some s)) = ((φ ε).1 : S → ℝ) := by
      funext s; simp [ψ, hemb_apply]
    rw [this]; exact (φ ε).1.2
  · filter_upwards [hD_ev] with ε hDinv hε w hw hj
    have hwV : (fun s => w (some s)) ∈ V := (mem_addSpecies_stoichSubspace_iff N a b w).mp hw
    let u : V × ℝ := (⟨fun s => w (some s), hwV⟩, w none)
    have hemb_u : emb u = w := by funext o; cases o <;> simp [u, hemb_apply]
    -- Show DG (ε, ψ ε) w = 0 from the actual addSpecies Jacobian vanishing on w
    have hJadd : (N.addSpecies a b).massActionJacobianCLM
        (addSpeciesRates κ a b (1 / ε) (by positivity)) (ψ ε) =
        fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b)) (ψ ε) +
        ((-(1 / ε)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none).smulRight
          (Pi.single none 1 : Option S → ℝ) := by
      have h1 := (N.addSpecies a b).massActionVectorField_hasFDerivAt
        (addSpeciesRates κ a b (1 / ε) (by positivity)) (ψ ε)
      have heq : (N.addSpecies a b).massActionVectorField
          (addSpeciesRates κ a b (1 / ε) (by positivity)) =
          fun z => (N.extNet a b).massActionVectorField (extRates κ a b) z +
            ((1 / ε) * (1 - z none)) • Pi.single none 1 := by
        funext z; exact massActionVectorField_addSpecies N κ a b (1 / ε) (by positivity) z
      rw [heq] at h1
      have hF1 := (((N.extNet a b).contDiff_massActionVectorField (extRates κ a b)).differentiable
        (by simp) (ψ ε)).hasFDerivAt
      let pnone : (Option S → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none
      have hlin : HasFDerivAt (fun z : Option S → ℝ => (1 / ε) * (1 - z none))
          ((-(1 / ε)) • pnone) (ψ ε) := by
        have hz : HasFDerivAt (fun z : Option S → ℝ => 1 - z none) (-pnone) (ψ ε) := by
          have heq : (fun z : Option S → ℝ => 1 - z none) = fun z => 1 + -(pnone z) := by
            funext z; simp [pnone, sub_eq_add_neg]
          rw [heq]
          exact (pnone.hasFDerivAt.neg).const_add 1
        have hmul := hz.const_mul (1 / ε)
        convert hmul using 1
        apply ContinuousLinearMap.ext; intro u; simp [neg_mul]
      exact h1.unique (hF1.add (hlin.smul_const (Pi.single none 1 : Option S → ℝ)))
    have hDGw : DG (ε, ψ ε) w = 0 := by
      rw [hJadd] at hj
      funext o
      have hjo := congrFun hj o
      have hjn := congrFun hj none
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjo hjn
      simp only [Pi.single_eq_same, mul_one] at hjn
      cases o with
      | none =>
        simp only [DG, add_apply, ContinuousLinearMap.smulRight_apply,
          sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply]
        have hεne : ε ≠ 0 := hε.ne'
        have hmul : ε * fderiv ℝ ((N.extNet a b).massActionVectorField (extRates κ a b))
            (ψ ε) w none - w none = 0 := by
          have := congrArg (ε * ·) hjn
          field_simp at this ⊢
          linarith
        linarith
      | some s =>
        simp only [Pi.single_eq_of_ne (Option.some_ne_none s), mul_zero, add_zero] at hjo
        simp only [DG, add_apply, ContinuousLinearMap.smulRight_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Option.some_ne_none s),
          mul_zero, add_zero, Pi.zero_apply]
        exact hjo
    have hDu : D (ε, ψ ε) u = 0 := by
      simp only [D, ContinuousLinearMap.comp_apply, hemb_u, hDGw, map_zero]
    obtain ⟨A, hA⟩ := hDinv
    have hu0 : u = 0 := A.injective (by
      have h1 : (A : V × ℝ →L[ℝ] V × ℝ) u = (A : V × ℝ →L[ℝ] V × ℝ) 0 := by rw [hA, hDu, map_zero]
      simpa using h1)
    rw [← hemb_u, hu0, map_zero]

/-- **Composable inheritance under adding a species with `0 ⇌ Y` (arbitrary rank).**
Generalizes `multistationarity_inherited_addSpecies` by removing the full-rank assumption
`N.stoichSubspace = ⊤` and proving that the perturbed equilibria remain nondegenerate. -/
theorem nondegMultistationarity_inherited_addSpecies_general (N : Network S) (a b : N.R → ℕ)
    (hN : N.HasNondegenerateMultistationarityClass) :
    (N.addSpecies a b).HasNondegenerateMultistationarityClass := by
  obtain ⟨κ, x₁, x₂, hx₁, hx₂, hne, hcls, hss₁, hss₂, hnd₁, hnd₂⟩ := hN
  obtain ⟨ψ₁, h₁0, h₁c, h₁S, h₁e, h₁nd⟩ :=
    eventually_steadyState_branch_addSpecies_general N κ a b hss₁ hnd₁
  obtain ⟨ψ₂, h₂0, h₂c, h₂S, h₂e, h₂nd⟩ :=
    eventually_steadyState_branch_addSpecies_general N κ a b hss₂ hnd₂
  have hopen : IsOpen {z : Option S → ℝ | ∀ o, 0 < z o} := by
    have : {z : Option S → ℝ | ∀ o, 0 < z o} = ⋂ o, {z : Option S → ℝ | 0 < z o} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun o => isOpen_lt continuous_const (continuous_apply o)
  have hslpos : ∀ {x : Concentration S}, x.Positive → ∀ o, 0 < sliceOne x o := by
    intro x hx o; cases o
    · simp [sliceOne]
    · exact hx _
  have hpos₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ o, 0 < ψ₁ ε o :=
    h₁c.preimage_mem_nhds (hopen.mem_nhds (by rw [h₁0]; exact hslpos hx₁))
  have hpos₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ o, 0 < ψ₂ ε o :=
    h₂c.preimage_mem_nhds (hopen.mem_nhds (by rw [h₂0]; exact hslpos hx₂))
  have hsl_ne : sliceOne x₁ ≠ sliceOne x₂ := by
    intro h; apply hne; funext s; exact congrFun h (some s)
  have hsep : ∀ᶠ ε in 𝓝 (0 : ℝ), ψ₁ ε ≠ ψ₂ ε := by
    have hc : ContinuousAt (fun ε => (ψ₁ ε, ψ₂ ε)) 0 := h₁c.prodMk h₂c
    exact hc.preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (by simpa [h₁0, h₂0] using hsl_ne))
  have hall := (((h₁e.and h₂e).and (hpos₁.and hpos₂)).and hsep).and (h₁nd.and h₂nd)
  obtain ⟨ε, ⟨⟨⟨⟨e₁, e₂⟩, p₁, p₂⟩, hs⟩, nd₁, nd₂⟩, hε⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨addSpeciesRates κ a b (1 / ε) (by positivity), ψ₁ ε, ψ₂ ε, p₁, p₂, hs, ?_,
    addSpecies_steadyState_of_G N κ a b hε e₁,
    addSpecies_steadyState_of_G N κ a b hε e₂,
    fun w hw hj => nd₁ hε w hw hj,
    fun w hw hj => nd₂ hε w hw hj⟩
  have hdiff : ψ₁ ε - ψ₂ ε = (ψ₁ ε - sliceOne x₁) - (ψ₂ ε - sliceOne x₂) +
      (sliceOne x₁ - sliceOne x₂) := by abel
  rw [hdiff]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (h₁S ε) (h₂S ε)) ?_
  rw [mem_addSpecies_stoichSubspace_iff]
  convert hcls using 1
  funext s; simp [sliceOne]

theorem multistationarityCapacity_inherited_addSpecies_general (N : Network S) (a b : N.R → ℕ)
    (hN : N.HasNondegenerateMultistationarityClass) :
    (N.addSpecies a b).HasMultistationarityCapacity :=
  (nondegMultistationarity_inherited_addSpecies_general N a b hN).hasMultistationarityCapacity

/-! ## 4. Composable inheritance under splitting a reaction with an intermediate (Banaji–Pantea 2018) -/

/-- Replacing reaction `r₀ : c₁ → c₂` of `N` by the two-step intermediate pathway
`c₁ → Y → c₂`, where `Y = none : Option S` is a new intermediate species.
Reactions `r ≠ r₀` are lifted unchanged with `0` copies of `Y`, `r₀` becomes `c₁ → Y`,
and the extra reaction `inr ()` is `Y → c₂`. -/
def splitIntermediate (N : Network S) (r₀ : N.R) : Network (Option S) :=
  ⟨N.R ⊕ Unit, inferInstance, inferInstance, fun i => match i with
    | .inl r =>
        if r = r₀ then ⟨extC (N.reaction r₀).source 0, extC 0 1⟩
        else ⟨extC (N.reaction r).source 0, extC (N.reaction r).target 0⟩
    | .inr () => ⟨extC 0 1, extC (N.reaction r₀).target 0⟩⟩

/-- Rate constants on `splitIntermediate N r₀`: `κ.k r` on `inl r` (including `c₁ → Y` at `r₀`)
and `lam` on `Y → c₂`. -/
def splitIntermediateRates {N : Network S} (κ : N.RateConstants) (r₀ : N.R) (lam : ℝ)
    (hlam : 0 < lam) : (N.splitIntermediate r₀).RateConstants :=
  ⟨Sum.elim κ.k (fun _ => lam), by rintro (r | ⟨⟩); exacts [κ.positive r, hlam]⟩

/-- The stoichiometric subspace of `splitIntermediate N r₀`: a vector `w : Option S → ℝ` belongs
to it iff `(fun s => w (some s) + w none * ((N.reaction r₀).source s : ℝ)) ∈ N.stoichSubspace`. -/
theorem mem_splitIntermediate_stoichSubspace_iff (N : Network S) (r₀ : N.R)
    (w : Option S → ℝ) :
    w ∈ (N.splitIntermediate r₀).stoichSubspace ↔
      (fun s => w (some s) + w none * ((N.reaction r₀).source s : ℝ)) ∈ N.stoichSubspace := by
  classical
  have hr_ne : ∀ r, r ≠ r₀ → (N.splitIntermediate r₀).reactionVector (Sum.inl r) =
      fun o => Option.elim o 0 (N.reactionVector r) := by
    intro r hr; funext o; cases o <;> simp [reactionVector_apply, splitIntermediate, hr, extC]
  have hr0 : (N.splitIntermediate r₀).reactionVector (Sum.inl r₀) =
      fun o => Option.elim o 1 (fun s => -((N.reaction r₀).source s : ℝ)) := by
    funext o; cases o <;> simp [reactionVector_apply, splitIntermediate, extC]
  have hrinr : (N.splitIntermediate r₀).reactionVector (Sum.inr ()) =
      fun o => Option.elim o (-1) (fun s => ((N.reaction r₀).target s : ℝ)) := by
    funext o; cases o <;> simp [reactionVector_apply, splitIntermediate, extC]
  have hsum_r0 : (N.splitIntermediate r₀).reactionVector (Sum.inl r₀) +
      (N.splitIntermediate r₀).reactionVector (Sum.inr ()) =
      fun o => Option.elim o 0 (N.reactionVector r₀) := by
    funext o; cases o with
    | none => simp [hr0, hrinr]
    | some s => simp [hr0, hrinr, reactionVector_apply]; ring
  constructor
  · intro hw
    refine Submodule.span_induction
      (p := fun u _ => (fun s => u (some s) + u none * ((N.reaction r₀).source s : ℝ)) ∈
        N.stoichSubspace) ?_ ?_ ?_ ?_ hw
    · rintro u ⟨r | ⟨⟩, rfl⟩
      · by_cases hr : r = r₀
        · subst hr
          have : (fun s => (N.splitIntermediate r).reactionVector (Sum.inl r) (some s) +
              (N.splitIntermediate r).reactionVector (Sum.inl r) none *
                ((N.reaction r).source s : ℝ)) = 0 := by
            funext s; simp [hr0]
          rw [this]; exact Submodule.zero_mem _
        · have : (fun s => (N.splitIntermediate r₀).reactionVector (Sum.inl r) (some s) +
              (N.splitIntermediate r₀).reactionVector (Sum.inl r) none *
                ((N.reaction r₀).source s : ℝ)) = N.reactionVector r := by
            funext s; simp [hr_ne r hr]
          rw [this]; exact N.reactionVector_mem_stoichSubspace r
      · have : (fun s => (N.splitIntermediate r₀).reactionVector (Sum.inr ()) (some s) +
            (N.splitIntermediate r₀).reactionVector (Sum.inr ()) none *
              ((N.reaction r₀).source s : ℝ)) = N.reactionVector r₀ := by
          funext s; simp [hrinr, reactionVector_apply]; ring
        rw [this]; exact N.reactionVector_mem_stoichSubspace r₀
    · simp; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : (fun s => (x + y) (some s) + (x + y) none * ((N.reaction r₀).source s : ℝ)) =
          (fun s => x (some s) + x none * ((N.reaction r₀).source s : ℝ)) +
          (fun s => y (some s) + y none * ((N.reaction r₀).source s : ℝ)) := by
        funext s; simp; ring
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : (fun s => (c • x) (some s) + (c • x) none * ((N.reaction r₀).source s : ℝ)) =
          c • (fun s => x (some s) + x none * ((N.reaction r₀).source s : ℝ)) := by
        funext s; simp; ring
      rw [this]; exact Submodule.smul_mem _ c hx
  · intro hv
    unfold stoichSubspace reactionVectors at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    have hw : w = ∑ r, c r • (fun o => Option.elim o 0 (N.reactionVector r)) +
        w none • (N.splitIntermediate r₀).reactionVector (Sum.inl r₀) := by
      funext o
      cases o with
      | none => simp [hr0, Finset.sum_apply]
      | some s =>
        have := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp [hr0, Finset.sum_apply] at this ⊢
        linarith
    rw [hw]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ((N.splitIntermediate r₀).reactionVector_mem_stoichSubspace
        (Sum.inl r₀)))
    by_cases hr : r = r₀
    · subst hr
      rw [← hsum_r0]
      exact Submodule.add_mem _
        ((N.splitIntermediate r).reactionVector_mem_stoichSubspace (Sum.inl r))
        ((N.splitIntermediate r).reactionVector_mem_stoichSubspace (Sum.inr ()))
    · rw [← hr_ne r hr]
      exact (N.splitIntermediate r₀).reactionVector_mem_stoichSubspace (Sum.inl r)

/-- Explicit formula for the mass-action vector field of `splitIntermediate N r₀`. -/
theorem massActionVectorField_splitIntermediate (N : Network S) (κ : N.RateConstants) (r₀ : N.R)
    (lam : ℝ) (hlam : 0 < lam) (z : Concentration (Option S)) :
    (N.splitIntermediate r₀).massActionVectorField (splitIntermediateRates κ r₀ lam hlam) z =
      fun o => match o with
        | none => κ.k r₀ * (N.reaction r₀).source.massActionMonomial (fun s => z (some s)) -
            lam * z none
        | some s => N.massActionVectorField κ (fun s' => z (some s')) s +
            (lam * z none -
              κ.k r₀ * (N.reaction r₀).source.massActionMonomial (fun s' => z (some s'))) *
              ((N.reaction r₀).target s : ℝ) := by
  classical
  funext o
  simp only [massActionVectorField_apply, massActionRate]
  erw [Fintype.sum_sum_type]
  have hunit : ∀ f : Unit → ℝ, ∑ u : Unit, f u = f () := fun f => Fintype.sum_unique f
  rw [hunit]
  have hmon0 : ∀ (c : Complex S), (extC c 0).massActionMonomial z =
      c.massActionMonomial (fun s => z (some s)) := fun c => by
    rw [massActionMonomial_extC]; simp
  have hmon1 : (extC (0 : Complex S) 1).massActionMonomial z = z none := by
    rw [massActionMonomial_extC]; simp [Complex.massActionMonomial]
  cases o with
  | none =>
    have hsum : ∑ r : N.R, (splitIntermediateRates κ r₀ lam hlam).k (Sum.inl r) *
        ((N.splitIntermediate r₀).reaction (Sum.inl r)).source.massActionMonomial z *
        (N.splitIntermediate r₀).reactionVector (Sum.inl r) none =
        κ.k r₀ * (N.reaction r₀).source.massActionMonomial (fun s => z (some s)) := by
      rw [Finset.sum_eq_single r₀]
      · simp [splitIntermediateRates, splitIntermediate, reactionVector_apply, extC, hmon0]
      · intro r _ hr
        simp [splitIntermediate, reactionVector_apply, hr, extC]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    rw [hsum]
    simp [splitIntermediateRates, splitIntermediate, reactionVector_apply, extC, hmon1]
    ring
  | some s =>
    have hterm : ∀ r : N.R, (splitIntermediateRates κ r₀ lam hlam).k (Sum.inl r) *
        ((N.splitIntermediate r₀).reaction (Sum.inl r)).source.massActionMonomial z *
        (N.splitIntermediate r₀).reactionVector (Sum.inl r) (some s) =
        N.massActionRate κ r (fun s' => z (some s')) * N.reactionVector r s -
          if r = r₀ then κ.k r₀ * (N.reaction r₀).source.massActionMonomial (fun s' => z (some s'))
            * ((N.reaction r₀).target s : ℝ) else 0 := by
      intro r
      by_cases hr : r = r₀
      · subst hr
        simp [splitIntermediateRates, splitIntermediate, reactionVector_apply, massActionRate,
          extC, hmon0]
        ring
      · simp [splitIntermediateRates, splitIntermediate, reactionVector_apply, massActionRate,
          hr, extC, hmon0]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ r₀]
    simp only [Finset.mem_univ, ↓reduceIte, splitIntermediateRates, splitIntermediate,
      reactionVector_apply, massActionRate, extC, hmon1, Sum.elim_inr, Option.elim_some,
      Pi.zero_apply, Nat.cast_zero, sub_zero]
    ring

/-- **Class-relative branch persistence for splitting a reaction with an intermediate.** -/
theorem eventually_steadyState_branch_splitIntermediate (N : Network S) (κ : N.RateConstants)
    (r₀ : N.R) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hss : N.IsMassActionSteadyState κ x₀)
    (hnd : ∀ v ∈ N.stoichSubspace, N.massActionJacobianCLM κ x₀ v = 0 → v = 0) :
    ∃ ψ : ℝ → Concentration (Option S),
      (∀ s, ψ 0 (some s) = x₀ s) ∧ ψ 0 none = 0 ∧
      ContinuousAt ψ 0 ∧
      (∀ ε, ψ ε - (fun o => Option.elim o 0 x₀) ∈ (N.splitIntermediate r₀).stoichSubspace) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (hε : 0 < ε),
        (ψ ε).Positive ∧
        (N.splitIntermediate r₀).IsMassActionSteadyState
          (splitIntermediateRates κ r₀ (1 / ε) (by positivity)) (ψ ε) ∧
        ∀ w ∈ (N.splitIntermediate r₀).stoichSubspace,
          (N.splitIntermediate r₀).massActionJacobianCLM
            (splitIntermediateRates κ r₀ (1 / ε) (by positivity)) (ψ ε) w = 0 → w = 0) := by
  classical
  set V := N.stoichSubspace with hV
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P : (S → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto W hW)
  have hPid : ∀ x (hx : x ∈ V), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW ⟨x, hx⟩
  let c₁ : S → ℝ := fun s => ((N.reaction r₀).source s : ℝ)
  let c₂ : S → ℝ := fun s => ((N.reaction r₀).target s : ℝ)
  let r0Flux : (S → ℝ) → ℝ := fun x => κ.k r₀ * (N.reaction r₀).source.massActionMonomial x
  have hr0Flux_cd : ContDiff ℝ ⊤ r0Flux := by
    unfold r0Flux Complex.massActionMonomial
    fun_prop
  set z₀ : ℝ := r0Flux x₀ with hz₀_def
  have hz₀_pos : 0 < z₀ := mul_pos (κ.positive r₀) (Complex.massActionMonomial_pos hx₀ _)
  -- Parameterized coordinate x(ε, v, z) = x₀ + v - (ε * z) • c₁
  let xMap : ℝ × (V × ℝ) → (S → ℝ) := fun q => x₀ + (q.2.1 : S → ℝ) - (q.1 * q.2.2) • c₁
  have hxMap_cd : ContDiff ℝ ⊤ xMap :=
    (contDiff_const.add (V.subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd))).sub
      ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).smul contDiff_const)
  -- Rescaled steady-state map H(ε, (v, z)) = (P(F_N(x)), r0Flux(x) - z)
  let H : ℝ × (V × ℝ) → V × ℝ := fun q =>
    (P (N.massActionVectorField κ (xMap q)), r0Flux (xMap q) - q.2.2)
  have hH_cd : ContDiffAt ℝ 1 H (0, (0, z₀)) :=
    (((P.contDiff.comp ((N.contDiff_massActionVectorField κ).comp hxMap_cd)).prodMk
      ((hr0Flux_cd.comp hxMap_cd).sub (contDiff_snd.comp contDiff_snd))).of_le
      (by simp)).contDiffAt
  -- State derivative at (0, (0, z₀)): (dv, dz) ↦ (P(J_N(x₀) dv), dr0Flux(x₀) dv - dz)
  let T : V × ℝ →L[ℝ] V × ℝ :=
    (P ∘L N.massActionJacobianCLM κ x₀ ∘L V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ).prod
      ((fderiv ℝ r0Flux x₀ ∘L V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ) -
        ContinuousLinearMap.snd ℝ V ℝ)
  have hpart : fderiv ℝ H (0, (0, z₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ) = T := by
    have hdiff : DifferentiableAt ℝ H (0, (0, z₀)) := hH_cd.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun u : V × ℝ => H (0, u))
        (fderiv ℝ H (0, (0, z₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ)) (0, z₀) :=
      hdiff.hasFDerivAt.comp (0, z₀) (hasFDerivAt_prodMk_right (0 : ℝ) (0, z₀))
    have hdirect : HasFDerivAt (fun u : V × ℝ => H (0, u)) T (0, z₀) := by
      have hx0 : (fun u : V × ℝ => xMap (0, u)) = fun u => x₀ + (u.1 : S → ℝ) := by
        funext u; simp [xMap]
      have hx_has : HasFDerivAt (fun u : V × ℝ => xMap (0, u))
          (V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ) (0, z₀) := by
        rw [hx0]
        exact (V.subtypeL.comp (ContinuousLinearMap.fst ℝ V ℝ)).hasFDerivAt.const_add x₀
      have h1 : HasFDerivAt (fun u : V × ℝ => P (N.massActionVectorField κ (xMap (0, u))))
          (P ∘L N.massActionJacobianCLM κ x₀ ∘L V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ)
          (0, z₀) := by
        have hF : HasFDerivAt (fun x : S → ℝ => N.massActionVectorField κ x)
            (N.massActionJacobianCLM κ x₀) (xMap (0, (0, z₀))) := by
          simpa [xMap] using N.massActionVectorField_hasFDerivAt κ x₀
        have hcomp1 : HasFDerivAt (fun u : V × ℝ => N.massActionVectorField κ (xMap (0, u)))
            (N.massActionJacobianCLM κ x₀ ∘L (V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ))
            (0, z₀) :=
          HasFDerivAt.comp (0, z₀) (g := fun x : S → ℝ => N.massActionVectorField κ x) hF hx_has
        exact P.hasFDerivAt.comp (0, z₀) hcomp1
      have h2 : HasFDerivAt (fun u : V × ℝ => r0Flux (xMap (0, u)) - u.2)
          ((fderiv ℝ r0Flux x₀ ∘L V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ) -
            ContinuousLinearMap.snd ℝ V ℝ) (0, z₀) := by
        have hr : HasFDerivAt r0Flux (fderiv ℝ r0Flux x₀) (xMap (0, (0, z₀))) := by
          simpa [xMap] using (hr0Flux_cd.differentiable (by simp) x₀).hasFDerivAt
        exact (hr.comp (0, z₀) hx_has).sub (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt
      exact h1.prodMk h2
    exact hcomp.unique hdirect
  have hTinv : T.IsInvertible := by
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, dz⟩ hvd
      have h1 : P (N.massActionJacobianCLM κ x₀ (v : S → ℝ)) = 0 := congrArg Prod.fst hvd
      have hmem := N.massActionJacobianCLM_mem_stoichSubspace κ x₀ (v : S → ℝ)
      have hJv : N.massActionJacobianCLM κ x₀ (v : S → ℝ) = 0 := by
        have := congrArg Subtype.val h1
        rw [hPid _ hmem] at this; simpa using this
      have hv0 : v = 0 := Subtype.ext (hnd v v.2 hJv)
      subst hv0
      have h2 : fderiv ℝ r0Flux x₀ ((0 : V) : S → ℝ) - dz = 0 := congrArg Prod.snd hvd
      simp only [Submodule.coe_zero, map_zero, zero_sub, neg_eq_zero] at h2
      exact Prod.ext rfl h2
    let e : (V × ℝ) ≃ₗ[ℝ] (V × ℝ) := LinearEquiv.ofInjectiveEndo (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) hinj
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hinv_part : (fderiv ℝ H (0, (0, z₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (V × ℝ)).IsInvertible := by
    rw [hpart]; exact hTinv
  set φ := hH_cd.implicitFunction one_ne_zero hinv_part with hφ
  have hφ0 : φ 0 = (0, z₀) := hH_cd.implicitFunction_apply_self one_ne_zero hinv_part
  have hφc : ContinuousAt φ 0 :=
    (hH_cd.contDiffAt_implicitFunction one_ne_zero hinv_part).continuousAt
  -- Define ψ ε = (ε * z(ε), x₀ + v(ε) - ε * z(ε) • c₁)
  let ψ : ℝ → (Option S → ℝ) := fun ε o => match o with
    | none => ε * (φ ε).2
    | some s => xMap (ε, φ ε) s
  have hψ0_some : ∀ s, ψ 0 (some s) = x₀ s := by
    intro s; simp [ψ, xMap, hφ0]
  have hψ0_none : ψ 0 none = 0 := by simp [ψ]
  have hψc : ContinuousAt ψ 0 := by
    rw [continuousAt_pi]
    intro o
    cases o with
    | none => exact continuousAt_id.mul (continuous_snd.continuousAt.comp hφc)
    | some s =>
      exact (continuous_apply s).continuousAt.comp
        ((hxMap_cd.continuous.continuousAt).comp (continuousAt_id.prodMk hφc))
  have hH0 : H (0, (0, z₀)) = 0 := by
    apply Prod.ext
    · apply Subtype.ext
      change (P (N.massActionVectorField κ (xMap (0, (0, z₀)))) : S → ℝ) = 0
      have hx : xMap (0, (0, z₀)) = x₀ := by simp [xMap]
      have hF0 : N.massActionVectorField κ x₀ = 0 := funext hss
      rw [hx, hF0, map_zero, Submodule.coe_zero]
    · change r0Flux (xMap (0, (0, z₀))) - z₀ = 0
      simp [xMap, hz₀_def]
  -- Rescaled Jacobian family on V × ℝ to certify nondegeneracy near ε = 0
  -- At (ε, x), map (dv, dz) ↦ (P(J_N(x) (dv - ε dz c₁) + (dz - dr0Flux(x)(dv - ε dz c₁)) • c₂),
  --                            dr0Flux(x)(dv - ε dz c₁) - dz)
  -- Notice when ε = 0 and x = x₀, if we eliminate the second component into the first,
  -- we can directly use the block-triangular map B(ε, x) whose zero set is identical!
  let B : ℝ × (S → ℝ) → (V × ℝ →L[ℝ] V × ℝ) := fun p =>
    let dx : V × ℝ →L[ℝ] (S → ℝ) :=
      (V.subtypeL ∘L ContinuousLinearMap.fst ℝ V ℝ) -
      (p.1 • ContinuousLinearMap.snd ℝ V ℝ).smulRight c₁
    let df : V × ℝ →L[ℝ] ℝ := (fderiv ℝ r0Flux p.2 ∘L dx) - ContinuousLinearMap.snd ℝ V ℝ
    (P ∘L (fderiv ℝ (N.massActionVectorField κ) p.2 ∘L dx - df.smulRight c₂)).prod df
  have hB_cont : Continuous B := by
    have hJN : Continuous (fun p : ℝ × (S → ℝ) => fderiv ℝ (N.massActionVectorField κ) p.2) :=
      ((N.contDiff_massActionVectorField κ).continuous_fderiv (by simp)).comp continuous_snd
    have hr0 : Continuous (fun p : ℝ × (S → ℝ) => fderiv ℝ r0Flux p.2) :=
      (hr0Flux_cd.continuous_fderiv (by simp)).comp continuous_snd
    -- Lift to the ambient space (S → ℝ) × ℝ where normed-operator arithmetic is directly available
    let projV : (S → ℝ) × ℝ →L[ℝ] V × ℝ := P.prodMap (ContinuousLinearMap.id ℝ ℝ)
    let embV : V × ℝ →L[ℝ] (S → ℝ) × ℝ := V.subtypeL.prodMap (ContinuousLinearMap.id ℝ ℝ)
    let A₀ : (S → ℝ) × ℝ →L[ℝ] (S → ℝ) := ContinuousLinearMap.fst ℝ (S → ℝ) ℝ
    let B₀ : (S → ℝ) × ℝ →L[ℝ] (S → ℝ) := (ContinuousLinearMap.snd ℝ (S → ℝ) ℝ).smulRight c₁
    let df₀ : ℝ × (S → ℝ) → ((S → ℝ) × ℝ →L[ℝ] ℝ) := fun p =>
      (fderiv ℝ r0Flux p.2 ∘L A₀) - p.1 • (fderiv ℝ r0Flux p.2 ∘L B₀) -
        ContinuousLinearMap.snd ℝ (S → ℝ) ℝ
    have hdf₀ : Continuous df₀ :=
      ((hr0.clm_comp continuous_const).sub
        (continuous_fst.smul (hr0.clm_comp continuous_const))).sub continuous_const
    let BG : ℝ × (S → ℝ) → ((S → ℝ) × ℝ →L[ℝ] (S → ℝ) × ℝ) := fun p =>
      ContinuousLinearMap.inl ℝ (S → ℝ) ℝ ∘L
        ((fderiv ℝ (N.massActionVectorField κ) p.2 ∘L A₀) -
          p.1 • (fderiv ℝ (N.massActionVectorField κ) p.2 ∘L B₀) -
          (ContinuousLinearMap.toSpanSingleton ℝ c₂ ∘L df₀ p)) +
      ContinuousLinearMap.inr ℝ (S → ℝ) ℝ ∘L df₀ p
    have hBG_cont : Continuous BG := by
      have hfst₀ : Continuous (fun p : ℝ × (S → ℝ) =>
          (fderiv ℝ (N.massActionVectorField κ) p.2 ∘L A₀) -
          p.1 • (fderiv ℝ (N.massActionVectorField κ) p.2 ∘L B₀) -
          (ContinuousLinearMap.toSpanSingleton ℝ c₂ ∘L df₀ p)) :=
        ((hJN.clm_comp continuous_const).sub
          (continuous_fst.smul (hJN.clm_comp continuous_const))).sub
          (continuous_const.clm_comp hdf₀)
      exact (continuous_const.clm_comp hfst₀).add (continuous_const.clm_comp hdf₀)
    have hB_eq : B = fun p => projV ∘L BG p ∘L embV := by
      funext p; apply ContinuousLinearMap.ext; intro u
      apply Prod.ext
      · apply Subtype.ext; funext s
        simp only [B, projV, BG, embV, df₀, A₀, B₀, ContinuousLinearMap.prodMap,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
          map_sub, map_smul, map_add, map_zero, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_zero,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
      · simp only [B, projV, BG, embV, df₀, A₀, B₀, ContinuousLinearMap.prodMap,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply, map_sub, map_smul,
          Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, sub_zero]
        ring
    rw [hB_eq]
    exact (ContinuousLinearMap.compL ℝ (V × ℝ) ((S → ℝ) × ℝ) (V × ℝ) projV).continuous.comp
      (hBG_cont.clm_comp continuous_const)
  have hB0_inv : (B (0, x₀)).IsInvertible := by
    have hinj : Function.Injective (B (0, x₀)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, dz⟩ hvd
      have h2 : (B (0, x₀) (v, dz)).2 = 0 := congrArg Prod.snd hvd
      have h1 : (B (0, x₀) (v, dz)).1 = 0 := congrArg Prod.fst hvd
      -- Since h2 = df (v, dz) = 0, the `- df.smulRight c₂` term vanishes in h1!
      simp only [B, zero_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply, fderiv_eq_jacobian,
        zero_apply, sub_zero, sub_apply] at h1 h2
      rw [h2, zero_smul, sub_zero] at h1
      have hmem := N.massActionJacobianCLM_mem_stoichSubspace κ x₀ (v : S → ℝ)
      have hJv : N.massActionJacobianCLM κ x₀ (v : S → ℝ) = 0 := by
        have := congrArg Subtype.val h1
        rw [hPid _ hmem] at this; simpa using this
      have hv0 : v = 0 := Subtype.ext (hnd v v.2 hJv)
      subst hv0
      simp only [Submodule.coe_zero, map_zero, zero_sub, neg_eq_zero] at h2
      exact Prod.ext rfl h2
    let e : (V × ℝ) ≃ₗ[ℝ] (V × ℝ) :=
      LinearEquiv.ofInjectiveEndo (B (0, x₀) : (V × ℝ) →ₗ[ℝ] (V × ℝ)) hinj
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hB_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), (B (ε, xMap (ε, φ ε))).IsInvertible := by
    have hc : ContinuousAt (fun ε => B (ε, xMap (ε, φ ε))) 0 :=
      hB_cont.continuousAt.comp
        (continuousAt_id.prodMk (hxMap_cd.continuous.continuousAt.comp
          (continuousAt_id.prodMk hφc)))
    have h0 : B (0, xMap (0, φ 0)) = B (0, x₀) := by simp [xMap, hφ0]
    exact hc.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds (by rw [h0]; exact hB0_inv))
  have hopenS : IsOpen {x : S → ℝ | ∀ s, 0 < x s} := by
    have : {x : S → ℝ | ∀ s, 0 < x s} = ⋂ s, {x : S → ℝ | 0 < x s} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (continuous_apply s)
  have hxpos : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, 0 < xMap (ε, φ ε) s := by
    have hc : ContinuousAt (fun ε => xMap (ε, φ ε)) 0 :=
      hxMap_cd.continuous.continuousAt.comp (continuousAt_id.prodMk hφc)
    exact hc.preimage_mem_nhds (hopenS.mem_nhds (by simpa [xMap, hφ0] using fun s => hx₀ s))
  have hzpos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (φ ε).2 := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (φ 0).2 := isOpen_Ioi.mem_nhds (by rw [hφ0]; exact hz₀_pos)
    exact (continuous_snd.continuousAt.comp hφc).preimage_mem_nhds hmem
  refine ⟨ψ, hψ0_some, hψ0_none, hψc, ?_, ?_⟩
  · intro ε
    rw [mem_splitIntermediate_stoichSubspace_iff]
    have : (fun s => (ψ ε - fun o => Option.elim o 0 x₀) (some s) +
        (ψ ε - fun o => Option.elim o 0 x₀) none * ((N.reaction r₀).source s : ℝ)) =
        ((φ ε).1 : S → ℝ) := by
      funext s; simp only [ψ, xMap, c₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Option.elim_some, Option.elim_none, sub_zero]; ring
    rw [this]; exact (φ ε).1.2
  · filter_upwards [hH_cd.eventually_apply_implicitFunction one_ne_zero hinv_part,
      hxpos, hzpos, hB_ev] with ε hε hxp hzp hBinv hε_pos
    rw [← hφ] at hε
    have hHε : H (ε, φ ε) = 0 := by rw [hε, hH0]
    have hflux : r0Flux (xMap (ε, φ ε)) = (φ ε).2 := sub_eq_zero.mp (congrArg Prod.snd hHε)
    have hF0 : N.massActionVectorField κ (xMap (ε, φ ε)) = 0 := by
      have h1 : P (N.massActionVectorField κ (xMap (ε, φ ε))) = 0 := congrArg Prod.fst hHε
      have hmem := N.massActionVectorField_mem_stoichSubspace κ (xMap (ε, φ ε))
      have := congrArg Subtype.val h1
      rw [hPid _ hmem] at this; simpa using this
    refine ⟨?_, ?_, ?_⟩
    · intro o
      cases o with
      | none => exact mul_pos hε_pos hzp
      | some s => exact hxp s
    · intro o
      rw [massActionVectorField_splitIntermediate]
      have hεne : ε ≠ 0 := hε_pos.ne'
      cases o with
      | none =>
        have h1 : (1 / ε) * (ε * (φ ε).2) = (φ ε).2 := by field_simp
        change r0Flux (xMap (ε, φ ε)) - (1 / ε) * (ε * (φ ε).2) = 0
        rw [h1, hflux, sub_self]
      | some s =>
        have h1 : (1 / ε) * (ε * (φ ε).2) = (φ ε).2 := by field_simp
        change N.massActionVectorField κ (xMap (ε, φ ε)) s +
          ((1 / ε) * (ε * (φ ε).2) - r0Flux (xMap (ε, φ ε))) * c₂ s = 0
        rw [h1, hflux, sub_self, zero_mul, add_zero]
        exact congrFun hF0 s
    · intro w hw hj
      have hwV : (fun s => w (some s) + w none * c₁ s) ∈ V :=
        (mem_splitIntermediate_stoichSubspace_iff N r₀ w).mp hw
      let dv : V := ⟨fun s => w (some s) + w none * c₁ s, hwV⟩
      let dz : ℝ := (1 / ε) * w none
      have hεne : ε ≠ 0 := hε_pos.ne'
      -- Compute the actual Jacobian of splitIntermediate at ψ ε applied to w
      have hJsplit : (N.splitIntermediate r₀).massActionJacobianCLM
          (splitIntermediateRates κ r₀ (1 / ε) (by positivity)) (ψ ε) w =
          fun o => match o with
            | none => fderiv ℝ r0Flux (xMap (ε, φ ε)) (restrictSome w) - (1 / ε) * w none
            | some s => (fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε)) (restrictSome w) +
                ((1 / ε) * w none - fderiv ℝ r0Flux (xMap (ε, φ ε)) (restrictSome w)) • c₂) s := by
        have h1 := (N.splitIntermediate r₀).massActionVectorField_hasFDerivAt
          (splitIntermediateRates κ r₀ (1 / ε) (by positivity)) (ψ ε)
        have heq : (N.splitIntermediate r₀).massActionVectorField
            (splitIntermediateRates κ r₀ (1 / ε) (by positivity)) =
            fun z o => match o with
              | none => r0Flux (restrictSome z) - (1 / ε) * z none
              | some s => N.massActionVectorField κ (restrictSome z) s +
                  ((1 / ε) * z none - r0Flux (restrictSome z)) * c₂ s := by
          funext z o
          rw [massActionVectorField_splitIntermediate]
          cases o <;> rfl
        rw [heq] at h1
        have hRS_at : restrictSome (ψ ε) = xMap (ε, φ ε) := by funext s; rfl
        let pnone : (Option S → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option S => ℝ) none
        have hr0_has : HasFDerivAt (fun z => r0Flux (restrictSome z))
            (fderiv ℝ r0Flux (xMap (ε, φ ε)) ∘L restrictSome) (ψ ε) := by
          have := (hr0Flux_cd.differentiable (by simp) (xMap (ε, φ ε))).hasFDerivAt
          rw [← hRS_at] at this
          exact this.comp (ψ ε) restrictSome.hasFDerivAt
        have hFN_has : HasFDerivAt (fun z => N.massActionVectorField κ (restrictSome z))
            (fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε)) ∘L restrictSome) (ψ ε) := by
          have := ((N.contDiff_massActionVectorField κ).differentiable (by simp)
            (xMap (ε, φ ε))).hasFDerivAt
          rw [← hRS_at] at this
          exact this.comp (ψ ε) restrictSome.hasFDerivAt
        have hpi : HasFDerivAt
            (fun z o => match o with
              | none => r0Flux (restrictSome z) - (1 / ε) * z none
              | some s => N.massActionVectorField κ (restrictSome z) s +
                  ((1 / ε) * z none - r0Flux (restrictSome z)) * c₂ s)
            (ContinuousLinearMap.pi fun o => match o with
              | none => (fderiv ℝ r0Flux (xMap (ε, φ ε)) ∘L restrictSome) - (1 / ε) • pnone
              | some s =>
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s ∘L
                    fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε)) ∘L restrictSome) +
                  (c₂ s) • ((1 / ε) • pnone - (fderiv ℝ r0Flux (xMap (ε, φ ε)) ∘L restrictSome)))
            (ψ ε) := by
          refine hasFDerivAt_pi.mpr fun o => ?_
          cases o with
          | none =>
            exact hr0_has.sub (pnone.hasFDerivAt.const_mul (1 / ε))
          | some s =>
            have h1s := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s).hasFDerivAt.comp
              (ψ ε) hFN_has
            have h2s := ((pnone.hasFDerivAt.const_mul (1 / ε)).sub hr0_has).mul_const (c₂ s)
            have h2s' : HasFDerivAt (fun z => ((1 / ε) * z none - r0Flux (restrictSome z)) * c₂ s)
                ((c₂ s) • ((1 / ε) • pnone - (fderiv ℝ r0Flux (xMap (ε, φ ε)) ∘L restrictSome)))
                (ψ ε) := by
              convert h2s using 1
              ext u; simp [pnone, mul_comm]
            exact h1s.add h2s'
        have huniq := h1.unique hpi
        rw [huniq]
        funext o
        cases o with
        | none => simp [pnone]
        | some s => simp [pnone]; ring
      rw [hJsplit] at hj
      have hdx_eq : (dv : S → ℝ) - (ε * dz) • c₁ = restrictSome w := by
        funext s
        simp only [dv, dz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, restrictSome,
          ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        have : ε * (1 / ε * w none) = w none := by field_simp
        rw [this]; ring
      have hBu : B (ε, xMap (ε, φ ε)) (dv, dz) = 0 := by
        have hnone : fderiv ℝ r0Flux (xMap (ε, φ ε)) (restrictSome w) - dz = 0 := by
          simpa [dz] using congrFun hj none
        have hsome : fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε)) (restrictSome w) +
            (dz - fderiv ℝ r0Flux (xMap (ε, φ ε)) (restrictSome w)) • c₂ = 0 := by
          funext s; simpa [dz] using congrFun hj (some s)
        apply Prod.ext
        · apply Subtype.ext
          change (P (fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε))
            ((dv : S → ℝ) - (ε * dz) • c₁) -
            (fderiv ℝ r0Flux (xMap (ε, φ ε)) ((dv : S → ℝ) - (ε * dz) • c₁) - dz) • c₂) : S → ℝ) = 0
          rw [hdx_eq]
          have hsub : fderiv ℝ (N.massActionVectorField κ) (xMap (ε, φ ε)) (restrictSome w) -
              (fderiv ℝ r0Flux (xMap (ε, φ ε)) (restrictSome w) - dz) • c₂ = 0 := by
            rw [← hsome]; funext s; simp; ring
          rw [hsub, map_zero, Submodule.coe_zero]
        · change fderiv ℝ r0Flux (xMap (ε, φ ε)) ((dv : S → ℝ) - (ε * dz) • c₁) - dz = 0
          rw [hdx_eq]; exact hnone
      obtain ⟨A, hA⟩ := hBinv
      have hu0 : (dv, dz) = 0 := A.injective (by
        have h1 : (A : V × ℝ →L[ℝ] V × ℝ) (dv, dz) = (A : V × ℝ →L[ℝ] V × ℝ) 0 := by
          rw [hA, hBu, map_zero]
        simpa using h1)
      have hdz0 : dz = 0 := congrArg Prod.snd hu0
      have hdv0 : (dv : S → ℝ) = 0 := congrArg (fun p : V × ℝ => (p.1 : S → ℝ)) hu0
      have hwnone : w none = 0 := by
        have := congrArg (ε * ·) hdz0
        simp only [dz, mul_zero] at this
        have hmul : ε * (1 / ε * w none) = w none := by field_simp
        rwa [hmul] at this
      funext o
      cases o with
      | none => exact hwnone
      | some s =>
        have hs := congrFun hdv0 s
        simp only [dv, hwnone, zero_mul, add_zero, Pi.zero_apply] at hs
        exact hs

/-- **Composable inheritance under splitting a reaction with an intermediate (Banaji–Pantea 2018,
Modification 3, arbitrary rank).**
Replacing any reaction `r₀ : c₁ → c₂` of `N` by `c₁ → Y → c₂` preserves class-relative
nondegenerate multistationarity. -/
theorem nondegMultistationarity_inherited_splitIntermediate (N : Network S) (r₀ : N.R)
    (hN : N.HasNondegenerateMultistationarityClass) :
    (N.splitIntermediate r₀).HasNondegenerateMultistationarityClass := by
  obtain ⟨κ, x₁, x₂, hx₁, hx₂, hne, hcls, hss₁, hss₂, hnd₁, hnd₂⟩ := hN
  obtain ⟨ψ₁, h₁s, h₁n, h₁c, h₁S, h₁ev⟩ :=
    eventually_steadyState_branch_splitIntermediate N κ r₀ hx₁ hss₁ hnd₁
  obtain ⟨ψ₂, h₂s, h₂n, h₂c, h₂S, h₂ev⟩ :=
    eventually_steadyState_branch_splitIntermediate N κ r₀ hx₂ hss₂ hnd₂
  have h0_ne : ψ₁ 0 ≠ ψ₂ 0 := by
    intro h; apply hne; funext s
    rw [← h₁s s, ← h₂s s]; exact congrFun h (some s)
  have hsep : ∀ᶠ ε in 𝓝 (0 : ℝ), ψ₁ ε ≠ ψ₂ ε := by
    have hc : ContinuousAt (fun ε => (ψ₁ ε, ψ₂ ε)) 0 := h₁c.prodMk h₂c
    exact hc.preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h0_ne)
  have hall := (h₁ev.and h₂ev).and hsep
  obtain ⟨ε, ⟨⟨ev₁, ev₂⟩, hs⟩, hε⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨p₁, ss₁, nd₁⟩ := ev₁ hε
  obtain ⟨p₂, ss₂, nd₂⟩ := ev₂ hε
  refine ⟨splitIntermediateRates κ r₀ (1 / ε) (by positivity), ψ₁ ε, ψ₂ ε, p₁, p₂, hs, ?_,
    ss₁, ss₂, nd₁, nd₂⟩
  have hdiff : ψ₁ ε - ψ₂ ε =
      (ψ₁ ε - fun o => Option.elim o 0 x₁) - (ψ₂ ε - fun o => Option.elim o 0 x₂) +
      ((fun o => Option.elim o 0 x₁) - (fun o => Option.elim o 0 x₂)) := by abel
  rw [hdiff]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (h₁S ε) (h₂S ε)) ?_
  rw [mem_splitIntermediate_stoichSubspace_iff]
  convert hcls using 1
  funext s; simp

theorem multistationarityCapacity_inherited_splitIntermediate (N : Network S) (r₀ : N.R)
    (hN : N.HasNondegenerateMultistationarityClass) :
    (N.splitIntermediate r₀).HasMultistationarityCapacity :=
  (nondegMultistationarity_inherited_splitIntermediate N r₀ hN).hasMultistationarityCapacity

end Network
end CRNT
