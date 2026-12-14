import CRNT.Deficiency.ADACoplanar
import CRNT.Deficiency.FeinbergDOA
import CRNT.Deficiency.ColinearityClasses

/-!
# The Advanced Deficiency Algorithm: extended system, derived coplanar orderings, and block completeness

This module formalizes the **Ellison (1998) / Ji (2011, §1.7) Advanced Deficiency Algorithm (ADA)**
for networks of higher deficiency (`δ ≥ 1`), preserving all existing declarations in
`CRNT.Deficiency.AdvancedDeficiencyAlgorithm` and `CRNT.Deficiency.ADACoplanar` unchanged.

## Main Results

1. **Cut-pair functionals and derived coplanar `Mᵢ`-orderings**:
   - `cutPairFunctional N y y' : N.deficiencySubspace →ₗ[ℝ] ℝ` evaluates `[g, y→y', y]` on the
     deficiency subspace `ker Y ⊓ Im ∂`.
   - `CoplanarDeficiencyFunctionals` records positive-integer relations `cₖ fₖ = cᵢ fᵢ + cⱼ fⱼ`.
   - `derived_coplanarMOrder_of_linearFunctionals` and `derived_coplanarMOrder_of_steadyStates`
     **derive** (rather than assume) Ji's three-way coplanar ordering
     `(Mᵢ > Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ < Mⱼ)` from any pair of positive steady states.
   - `coplanar_ratio_identity` records the exact nonlinear ratio relation
     `(e^{Mₖ} − e^{Mⱼ}) · pⱼ = (e^{Mᵢ} − e^{Mₖ}) · pᵢ` governing coupled higher-deficiency systems
     (documenting the exact algebraic boundary where linear inequalities cease to be sufficient for
     general coupled `δ ≥ 2` networks).
2. **Extended reaction vectors and extended stoichiometric subspace** (Ji §1.7):
   - `extendedReactionVector` embeds each nonzero reaction into `S ⊕ N.colinearityClasses → ℝ`,
     and `extendedStoichSubspace` is its span; `derived_coplanarMOrder_of_classFluxes` derives the
     coplanar `M`-ordering for reaction-vector colinearity-class fluxes.
3. **General Necessity for all regular networks (`hasMultistationarityCapacity_implies_adaExtendedFeasible`)**:
   - For **every** regular network `N` of arbitrary deficiency `δ ≥ 1`, multistationarity capacity
     implies `N.ADAExtendedFeasible` (producing nonzero `g, h ∈ N.deficiencySubspace`, per-cut-pair
     class ratios `λ = [h, y→y', y] / [g, y→y', y]`, shelf alignment and cut-pair orientation
     inequalities, colinearity-invariance of ratios, and derived coplanar `M`-orderings).
4. **Complete Soundness, Necessity & Fourier–Motzkin Decidability on Ellison's Block-Independent
   Regular Class (`adaBlockFeasible_iff_hasMultistationarityCapacity`,
   `decidableHasMultistationarityCapacity_of_adaBlockBasis`)**:
   - Whenever a weakly reversible regular network `N` admits a `DeficiencyBlockBasis N k` (a
     spanning family `g : Fin k → N.ComplexIdx → ℝ` of `N.deficiencySubspace` whose cut-pair
     functionals have pairwise disjoint support on terminal cut pairs),
     ```text
     N.HasMultistationarityCapacity ↔ N.ADABlockFeasible basis,
     ```
     and `N.ADABlockFeasible basis` reduces to a finite disjunction of `RationalFarkas.Feasible`
     systems over `(μ, m) : Fin (|S| + k) → ℝ`.
5. **Concrete Verified `δ = 2` Example (`ADADeficiencyTwoExample`)**:
   - The 2-species, 8-complex, 4-linkage-class network `0 ⇄ A, 2A ⇄ 3A, B ⇄ 2B, 3B ⇄ 4B` has
     `deficiency = 2` (`¬ DeficiencyOne`, outside DOA), `RegularNetwork`, `WeaklyReversible`, and
     is certified multistationary by `ADABlockFeasible` with distinct class thresholds
     `M₀ = 3/2 ≠ 5/2 = M₁`.
-/

namespace CRNT
namespace Network

open scoped Classical BigOperators
open Finset

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Cut-pair functionals and derived coplanar `Mᵢ`-orderings -/

/-- The cut-pair functional `[·, y→y', y]` restricted to the deficiency subspace `ker Y ⊓ Im ∂`. -/
noncomputable def cutPairFunctional (N : Network S) (y y' : N.ComplexIdx) :
    N.deficiencySubspace →ₗ[ℝ] ℝ where
  toFun g := N.cutSum g.val y y'
  map_add' g₁ g₂ := by
    simp only [cutSum, Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [cutSum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]

/-- Two linear functionals on `N.deficiencySubspace` are colinear if one is a nonzero scalar
multiple of the other. -/
def ColinearDeficiencyFunctionals (N : Network S)
    (f₁ f₂ : N.deficiencySubspace →ₗ[ℝ] ℝ) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ f₂ = a • f₁

/-- Three linear functionals on `N.deficiencySubspace` form a positive coplanar triple when
`cₖ fₖ = cᵢ fᵢ + cⱼ fⱼ` with positive natural numbers `cᵢ, cⱼ, cₖ`. -/
def CoplanarDeficiencyFunctionals (N : Network S)
    (fᵢ fⱼ fₖ : N.deficiencySubspace →ₗ[ℝ] ℝ) : Prop :=
  ∃ cᵢ cⱼ cₖ : ℕ, 0 < cᵢ ∧ 0 < cⱼ ∧ 0 < cₖ ∧
    (cₖ : ℝ) • fₖ = (cᵢ : ℝ) • fᵢ + (cⱼ : ℝ) • fⱼ

/-- Colinear functionals have identical ratio `f(h) / f(g)` whenever `f(g) ≠ 0`. -/
theorem ratio_eq_of_colinearDeficiencyFunctionals (N : Network S)
    {f₁ f₂ : N.deficiencySubspace →ₗ[ℝ] ℝ}
    (hcol : N.ColinearDeficiencyFunctionals f₁ f₂)
    (g h : N.deficiencySubspace) (_hg : f₁ g ≠ 0) :
    f₂ h / f₂ g = f₁ h / f₁ g := by
  obtain ⟨a, ha0, rfl⟩ := hcol
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (f₁ h) (f₁ g) ha0

/-- **Pure algebraic three-way convex ordering lemma** for positive weighted exponential averages:
if `pₖ = pᵢ + pⱼ` and `e^{Mₖ} pₖ = e^{Mᵢ} pᵢ + e^{Mⱼ} pⱼ` with `pᵢ, pⱼ > 0`, then
`Mᵢ > Mₖ > Mⱼ`, or `Mᵢ = Mₖ = Mⱼ`, or `Mᵢ < Mₖ < Mⱼ`. -/
theorem coplanar_threeWay_order {pᵢ pⱼ Mᵢ Mⱼ Mₖ : ℝ}
    (hpᵢ : 0 < pᵢ) (hpⱼ : 0 < pⱼ)
    (hbal : Real.exp Mₖ * (pᵢ + pⱼ) = Real.exp Mᵢ * pᵢ + Real.exp Mⱼ * pⱼ) :
    (Mᵢ > Mₖ ∧ Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ ∧ Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ ∧ Mₖ < Mⱼ) := by
  rcases lt_trichotomy Mᵢ Mⱼ with hlt | heq | hgt
  · right; right
    have he : Real.exp Mᵢ < Real.exp Mⱼ := Real.exp_lt_exp.mpr hlt
    have h1 : Real.exp Mᵢ < Real.exp Mₖ := by nlinarith
    have h2 : Real.exp Mₖ < Real.exp Mⱼ := by nlinarith
    exact ⟨Real.exp_lt_exp.mp h1, Real.exp_lt_exp.mp h2⟩
  · right; left
    rw [heq] at hbal
    have hp : 0 < pᵢ + pⱼ := add_pos hpᵢ hpⱼ
    have hek : Real.exp Mₖ = Real.exp Mⱼ := by nlinarith
    have hkj : Mₖ = Mⱼ := Real.exp_injective hek
    exact ⟨heq.trans hkj.symm, hkj⟩
  · left
    have he : Real.exp Mⱼ < Real.exp Mᵢ := Real.exp_lt_exp.mpr hgt
    have h1 : Real.exp Mₖ < Real.exp Mᵢ := by nlinarith
    have h2 : Real.exp Mⱼ < Real.exp Mₖ := by nlinarith
    exact ⟨Real.exp_lt_exp.mp h1, Real.exp_lt_exp.mp h2⟩

/-- **Exact nonlinear coplanar ratio identity.** For any positive balance `pₖ = pᵢ + pⱼ` and
`e^{Mₖ} pₖ = e^{Mᵢ} pᵢ + e^{Mⱼ} pⱼ`, the exponential gaps satisfy
`(e^{Mₖ} − e^{Mⱼ}) · pⱼ = (e^{Mᵢ} − e^{Mₖ}) · pᵢ`.
This is the exact algebraic constraint linking `M`-values to flux magnitudes in coupled
higher-deficiency (`δ ≥ 2`) networks. -/
theorem coplanar_ratio_identity {pᵢ pⱼ Mᵢ Mⱼ Mₖ : ℝ}
    (hbal : Real.exp Mₖ * (pᵢ + pⱼ) = Real.exp Mᵢ * pᵢ + Real.exp Mⱼ * pⱼ) :
    (Real.exp Mₖ - Real.exp Mⱼ) * pⱼ = (Real.exp Mᵢ - Real.exp Mₖ) * pᵢ := by
  linarith

/-- **Derived coplanar `Mᵢ`-ordering for deficiency-subspace functionals** (Ellison 1998; Ji 2011
§1.7). Given ANY two vectors `g, h ∈ N.deficiencySubspace` and any positive coplanar triple
`cₖ fₖ = cᵢ fᵢ + cⱼ fⱼ` with positive evaluations on `g` and `h`, the log-ratios
`Mₐ := log (fₐ h / fₐ g)` unconditionally satisfy Ji's three-way coplanar ordering. -/
theorem derived_coplanarMOrder_of_linearFunctionals (N : Network S)
    {fᵢ fⱼ fₖ : N.deficiencySubspace →ₗ[ℝ] ℝ}
    (hcop : N.CoplanarDeficiencyFunctionals fᵢ fⱼ fₖ)
    {g h : N.deficiencySubspace}
    (hgi : 0 < fᵢ g) (hgj : 0 < fⱼ g) (hhi : 0 < fᵢ h) (hhj : 0 < fⱼ h) :
    let Mᵢ := Real.log (fᵢ h / fᵢ g)
    let Mⱼ := Real.log (fⱼ h / fⱼ g)
    let Mₖ := Real.log (fₖ h / fₖ g)
    (Mᵢ > Mₖ ∧ Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ ∧ Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ ∧ Mₖ < Mⱼ) := by
  obtain ⟨cᵢ, cⱼ, cₖ, hcᵢ, hcⱼ, hcₖ, hrel⟩ := hcop
  have hcᵢR : (0 : ℝ) < cᵢ := Nat.cast_pos.mpr hcᵢ
  have hcⱼR : (0 : ℝ) < cⱼ := Nat.cast_pos.mpr hcⱼ
  have hcₖR : (0 : ℝ) < cₖ := Nat.cast_pos.mpr hcₖ
  have hg_rel : (cₖ : ℝ) * fₖ g = (cᵢ : ℝ) * fᵢ g + (cⱼ : ℝ) * fⱼ g := by
    have := congrArg (fun f : N.deficiencySubspace →ₗ[ℝ] ℝ => f g) hrel
    simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using this
  have hh_rel : (cₖ : ℝ) * fₖ h = (cᵢ : ℝ) * fᵢ h + (cⱼ : ℝ) * fⱼ h := by
    have := congrArg (fun f : N.deficiencySubspace →ₗ[ℝ] ℝ => f h) hrel
    simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using this
  have hgk : 0 < fₖ g := by nlinarith
  have hhk : 0 < fₖ h := by nlinarith
  have hpᵢ : 0 < (cᵢ : ℝ) * fᵢ g := mul_pos hcᵢR hgi
  have hpⱼ : 0 < (cⱼ : ℝ) * fⱼ g := mul_pos hcⱼR hgj
  have hbal : Real.exp (Real.log (fₖ h / fₖ g)) * ((cᵢ : ℝ) * fᵢ g + (cⱼ : ℝ) * fⱼ g) =
      Real.exp (Real.log (fᵢ h / fᵢ g)) * ((cᵢ : ℝ) * fᵢ g) +
      Real.exp (Real.log (fⱼ h / fⱼ g)) * ((cⱼ : ℝ) * fⱼ g) := by
    rw [Real.exp_log (div_pos hhk hgk), Real.exp_log (div_pos hhi hgi),
      Real.exp_log (div_pos hhj hgj), ← hg_rel]
    have h1 : fₖ h / fₖ g * ((cₖ : ℝ) * fₖ g) = (cₖ : ℝ) * fₖ h := by
      field_simp [hgk.ne']
    have h2 : fᵢ h / fᵢ g * ((cᵢ : ℝ) * fᵢ g) = (cᵢ : ℝ) * fᵢ h := by
      field_simp [hgi.ne']
    have h3 : fⱼ h / fⱼ g * ((cⱼ : ℝ) * fⱼ g) = (cⱼ : ℝ) * fⱼ h := by
      field_simp [hgj.ne']
    rw [h1, h2, h3, hh_rel]
  exact coplanar_threeWay_order hpᵢ hpⱼ hbal

/-- **Derived coplanar `Mᵢ`-ordering directly from a steady-state flux pair `(α, μ)`.** -/
theorem derived_coplanarMOrder_of_steadyStates (N : Network S)
    {α : N.R → ℝ} {μ : S → ℝ}
    (hlb : ∀ s, ∑ r, α r * N.reactionVector r s = 0)
    (hub : ∀ s, ∑ r, α r * Real.exp (complexPairing (N.reaction r).source μ) *
      N.reactionVector r s = 0)
    {fᵢ fⱼ fₖ : N.deficiencySubspace →ₗ[ℝ] ℝ}
    (hcop : N.CoplanarDeficiencyFunctionals fᵢ fⱼ fₖ)
    (hgi : 0 < fᵢ ⟨N.incidenceMap α, (N.incidenceMap_mem_deficiencySubspace_iff α).mpr hlb⟩)
    (hgj : 0 < fⱼ ⟨N.incidenceMap α, (N.incidenceMap_mem_deficiencySubspace_iff α).mpr hlb⟩)
    (hhi : 0 < fᵢ ⟨N.incidenceMap (fun r => α r * Real.exp (complexPairing (N.reaction r).source μ)),
      (N.incidenceMap_mem_deficiencySubspace_iff _).mpr hub⟩)
    (hhj : 0 < fⱼ ⟨N.incidenceMap (fun r => α r * Real.exp (complexPairing (N.reaction r).source μ)),
      (N.incidenceMap_mem_deficiencySubspace_iff _).mpr hub⟩) :
    let g : N.deficiencySubspace :=
      ⟨N.incidenceMap α, (N.incidenceMap_mem_deficiencySubspace_iff α).mpr hlb⟩
    let h : N.deficiencySubspace :=
      ⟨N.incidenceMap (fun r => α r * Real.exp (complexPairing (N.reaction r).source μ)),
        (N.incidenceMap_mem_deficiencySubspace_iff _).mpr hub⟩
    let Mᵢ := Real.log (fᵢ h / fᵢ g)
    let Mⱼ := Real.log (fⱼ h / fⱼ g)
    let Mₖ := Real.log (fₖ h / fₖ g)
    (Mᵢ > Mₖ ∧ Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ ∧ Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ ∧ Mₖ < Mⱼ) :=
  N.derived_coplanarMOrder_of_linearFunctionals hcop hgi hgj hhi hhj

/-! ## 2. Ji §1.7 Extended Reaction Vectors and Extended Stoichiometric Subspace -/

/-- A chosen representative nonzero reaction in each colinearity class. -/
noncomputable def colinearityRep (N : Network S) (C : N.colinearityClasses) : N.NonzeroReaction :=
  Quotient.out C

/-- For any nonzero reaction `r`, its reaction vector is a unique nonzero scalar multiple of its
colinearity-class representative's reaction vector. -/
theorem exists_colinearScalar (N : Network S) (r : N.NonzeroReaction) :
    ∃ a : ℝ, a ≠ 0 ∧
      N.reactionVector r.val = a • N.reactionVector (N.colinearityRep (N.colinearityClass r)).val := by
  have hrel : N.ColinearReactions (N.colinearityRep (N.colinearityClass r)).val r.val := by
    have heq : N.colinearityClass (N.colinearityRep (N.colinearityClass r)) = N.colinearityClass r :=
      Quotient.out_eq (N.colinearityClass r)
    exact (colinearityClass_eq).mp heq
  obtain ⟨a, ha⟩ := hrel
  exact ⟨a, ColinearVec.scalar_ne_zero r.reactionVector_ne_zero ha, ha⟩

/-- The signed scalar `λ_r ≠ 0` expressing `v_r = λ_r • w_{C(r)}`. -/
noncomputable def colinearScalar (N : Network S) (r : N.NonzeroReaction) : ℝ :=
  Classical.choose (N.exists_colinearScalar r)

theorem colinearScalar_spec (N : Network S) (r : N.NonzeroReaction) :
    N.colinearScalar r ≠ 0 ∧
      N.reactionVector r.val =
        N.colinearScalar r • N.reactionVector (N.colinearityRep (N.colinearityClass r)).val :=
  Classical.choose_spec (N.exists_colinearScalar r)

/-- **Extended reaction vector** (Ji 2011, §1.7) in `S ⊕ N.colinearityClasses → ℝ`:
on the species coordinates `Sum.inl s` it carries `N.reactionVector r.val s`, and on the
colinearity-class coordinates `Sum.inr C` it carries `colinearScalar r` if `C = colinearityClass r`
and `0` otherwise. -/
noncomputable def extendedReactionVector (N : Network S) (r : N.NonzeroReaction) :
    S ⊕ N.colinearityClasses → ℝ
  | Sum.inl s => N.reactionVector r.val s
  | Sum.inr C => if N.colinearityClass r = C then N.colinearScalar r else 0

/-- **Extended stoichiometric subspace** (Ji 2011, §1.7): the linear span of the extended reaction
vectors in `ℝ^{S ⊕ CC}`. -/
noncomputable def extendedStoichSubspace (N : Network S) :
    Submodule ℝ (S ⊕ N.colinearityClasses → ℝ) :=
  Submodule.span ℝ (Set.range N.extendedReactionVector)

/-- Fintype instance on nonzero reactions. -/
noncomputable instance fintypeNonzeroReaction (N : Network S) : Fintype N.NonzeroReaction :=
  Subtype.fintype _

/-- Fintype instance on colinearity classes. -/
noncomputable instance fintypeColinearityClasses (N : Network S) : Fintype N.colinearityClasses :=
  Quotient.fintype N.colinearitySetoid

/-- Net class flux along the colinearity-class representative `w_C`. -/
noncomputable def classNetFlux (N : Network S) (α : N.R → ℝ) (C : N.colinearityClasses) : ℝ :=
  ∑ r : N.NonzeroReaction, if N.colinearityClass r = C then N.colinearScalar r * α r.val else 0

/-- Stoichiometric balance of `α` is equivalent to the colinearity-class flux balance
`∑_C classNetFlux α C • w_C = 0`. -/
theorem sum_classNetFlux_eq_reactionSum (N : Network S) (α : N.R → ℝ) (s : S) :
    ∑ C : N.colinearityClasses,
        N.classNetFlux α C * N.reactionVector (N.colinearityRep C).val s =
      ∑ r : N.R, α r * N.reactionVector r s := by
  simp only [classNetFlux, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hnz : ∑ r : N.NonzeroReaction,
      (∑ C : N.colinearityClasses,
        (if N.colinearityClass r = C then N.colinearScalar r * α r.val else 0) *
          N.reactionVector (N.colinearityRep C).val s) =
      ∑ r : N.NonzeroReaction, α r.val * N.reactionVector r.val s := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (N.colinearityClass r)]
    · simp only [ite_true]
      have hvec := congrFun (N.colinearScalar_spec r).2 s
      simp only [Pi.smul_apply, smul_eq_mul] at hvec
      rw [hvec]; ring
    · intro C _ hC; simp [hC.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnz]
  -- Drop zero reaction vectors from the sum over `N.R`
  have hsplit : ∑ r : N.R, α r * N.reactionVector r s =
      ∑ r ∈ Finset.univ.filter (fun r : N.R => N.reactionVector r ≠ 0),
        α r * N.reactionVector r s := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    rw [Finset.mem_filter] at hr
    push Not at hr
    have h0 : N.reactionVector r = 0 := hr (Finset.mem_univ r)
    rw [h0, Pi.zero_apply, mul_zero]
  rw [hsplit]
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
  · intro r₁ _ r₂ _ h; exact Subtype.ext h
  · intro r hr; rw [Finset.mem_filter] at hr; exact ⟨⟨r, hr.2⟩, Finset.mem_univ _, rfl⟩
  · intro r _; rfl

/-- **Derived coplanar `M`-ordering for colinearity-class net fluxes.** If three colinearity
classes carry positive lower net fluxes satisfying `pₖ = pᵢ + pⱼ` and positive upper net fluxes
satisfying `qₖ = qᵢ + qⱼ`, then `Mₐ = log (qₐ / pₐ)` satisfies Ji's three-way coplanar ordering. -/
theorem derived_coplanarMOrder_of_classFluxes
    {pᵢ pⱼ pₖ qᵢ qⱼ qₖ : ℝ}
    (hpᵢ : 0 < pᵢ) (hpⱼ : 0 < pⱼ) (hqᵢ : 0 < qᵢ) (hqⱼ : 0 < qⱼ)
    (hp : pₖ = pᵢ + pⱼ) (hq : qₖ = qᵢ + qⱼ) :
    let Mᵢ := Real.log (qᵢ / pᵢ)
    let Mⱼ := Real.log (qⱼ / pⱼ)
    let Mₖ := Real.log (qₖ / pₖ)
    (Mᵢ > Mₖ ∧ Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ ∧ Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ ∧ Mₖ < Mⱼ) := by
  have hpₖ : 0 < pₖ := by linarith
  have hqₖ : 0 < qₖ := by linarith
  have hbal : Real.exp (Real.log (qₖ / pₖ)) * (pᵢ + pⱼ) =
      Real.exp (Real.log (qᵢ / pᵢ)) * pᵢ + Real.exp (Real.log (qⱼ / pⱼ)) * pⱼ := by
    rw [Real.exp_log (div_pos hqₖ hpₖ), Real.exp_log (div_pos hqᵢ hpᵢ),
      Real.exp_log (div_pos hqⱼ hpⱼ), ← hp,
      div_mul_cancel₀ _ hpₖ.ne', div_mul_cancel₀ _ hpᵢ.ne', div_mul_cancel₀ _ hpⱼ.ne', hq]
  exact coplanar_threeWay_order hpᵢ hpⱼ hbal

/-! ## 3. General ADA Extended Feasibility and Necessity for all regular networks -/

/-- **General ADA Extended System Certificate** (Ellison 1998; Ji 2011 §1.7) for a regular network
of arbitrary deficiency `δ ≥ 1`.

Given `g, h ∈ N.deficiencySubspace` (with `g = ∂ α` for some `α > 0`) and a nonzero
stoichiometrically sign-compatible `μ`:
- Every terminal cut pair `(y, y')` with `[g, y→y', y] ≠ 0` has an intrinsic class ratio
  `λ(y, y') = [h, y→y', y] / [g, y→y', y]` such that `θ_y` and `θ_{y'}` lie on the **same side**
  of `λ(y, y')`, and the sign of `⟨y, μ⟩ − ⟨y', μ⟩` matches the sign of `(θ_y − λ(y, y')) · [g, y→y', y]`.
- Every terminal cut pair `(y, y')` with `[g, y→y', y] = 0` and `[h, y→y', y] = 0` satisfies
  `⟨y, μ⟩ = ⟨y', μ⟩`.
- Colinear cut-pair functionals share the same ratio `λ`.
- Every coplanar triple of deficiency functionals with positive evaluations on `g` and `h`
  satisfies Ji's three-way coplanar `M`-ordering.
- Within every colinearity class, reactions on the same half-line share the sign of `⟨v_r, μ⟩`. -/
structure ADAExtendedCertificate (N : Network S) where
  /-- Lower complex-space flux `g = ∂ α ∈ ker Y ⊓ Im ∂`. -/
  g : N.deficiencySubspace
  /-- Upper complex-space flux `h = ∂ β ∈ ker Y ⊓ Im ∂`. -/
  h : N.deficiencySubspace
  /-- `g` is a Feinberg confluence vector (`g ≠ 0` and realized by some positive flux `α > 0`). -/
  g_feinberg : N.IsFeinbergConfluenceVector g.val
  /-- `h` is nonzero (complex-balanced exclusion). -/
  h_ne_zero : h.val ≠ 0
  /-- Candidate log-ratio `μ ≠ 0`, sign-compatible with `S(N)`. -/
  μ : S → ℝ
  μ_ne_zero : μ ≠ 0
  sign_compatible : N.SignCompatibleWithStoich μ
  /-- Terminal cut-pair shelf alignment and orientation against the per-cut-pair ratio
  `λ = [h, y→y', y] / [g, y→y', y]`. -/
  cutPair_active : ∀ y y' : N.ComplexIdx,
    N.CutPair y y' → N.IsTerminalSLC y.val → N.StronglyLinked y.val y'.val →
    N.cutSum g.val y y' ≠ 0 →
      let lam := N.cutSum h.val y y' / N.cutSum g.val y y'
      let θy := Real.exp (complexPairing y.val μ)
      let θy' := Real.exp (complexPairing y'.val μ)
      ((lam < θy ↔ lam < θy') ∧ (θy = lam ↔ θy' = lam) ∧ (θy < lam ↔ θy' < lam)) ∧
      (lam < θy →
        (0 < N.cutSum g.val y y' → complexPairing y'.val μ < complexPairing y.val μ) ∧
        (N.cutSum g.val y y' < 0 → complexPairing y.val μ < complexPairing y'.val μ)) ∧
      (θy < lam →
        (0 < N.cutSum g.val y y' → complexPairing y.val μ < complexPairing y'.val μ) ∧
        (N.cutSum g.val y y' < 0 → complexPairing y'.val μ < complexPairing y.val μ))
  /-- Inactive terminal cut pairs (`[g, y→y', y] = [h, y→y', y] = 0`) have equal pairings. -/
  cutPair_inactive : ∀ y y' : N.ComplexIdx,
    N.CutPair y y' → N.IsTerminalSLC y.val → N.StronglyLinked y.val y'.val →
    N.cutSum g.val y y' = 0 → N.cutSum h.val y y' = 0 →
      complexPairing y.val μ = complexPairing y'.val μ
  /-- Coplanar triples of deficiency functionals with positive evaluations satisfy Ji's three-way
  `M`-ordering. -/
  coplanar_order : ∀ (fᵢ fⱼ fₖ : N.deficiencySubspace →ₗ[ℝ] ℝ),
    N.CoplanarDeficiencyFunctionals fᵢ fⱼ fₖ →
    0 < fᵢ g → 0 < fⱼ g → 0 < fᵢ h → 0 < fⱼ h →
      let Mᵢ := Real.log (fᵢ h / fᵢ g)
      let Mⱼ := Real.log (fⱼ h / fⱼ g)
      let Mₖ := Real.log (fₖ h / fₖ g)
      (Mᵢ > Mₖ ∧ Mₖ > Mⱼ) ∨ (Mᵢ = Mₖ ∧ Mₖ = Mⱼ) ∨ (Mᵢ < Mₖ ∧ Mₖ < Mⱼ)
  /-- Within-class sign comparison (Ji §1.7). -/
  within_class_sign : ∀ r r' : N.R, N.SameHalfLine r r' →
    SignType.sign (N.wRate μ r') = SignType.sign (N.wRate μ r)

/-- **The general ADA extended system is feasible.** -/
def ADAExtendedFeasible (N : Network S) : Prop := Nonempty (N.ADAExtendedCertificate)

/-- **General Necessity of the Advanced Deficiency Algorithm** (Ellison 1998; Ji 2011 §1.7).
For **every** regular network `N` of arbitrary deficiency `δ ≥ 1`, multistationarity capacity
implies `N.ADAExtendedFeasible`. -/
theorem hasMultistationarityCapacity_implies_adaExtendedFeasible (N : Network S)
    (_hreg : N.RegularNetwork) (hcap : N.HasMultistationarityCapacity) :
    N.ADAExtendedFeasible := by
  obtain ⟨d⟩ := N.capacity_implies_doaFeasible hcap
  let β : N.R → ℝ := fun r => d.α r * Real.exp (complexPairing (N.reaction r).source d.μ)
  have hβpos : ∀ r, 0 < β r := fun r => mul_pos (d.α_pos r) (Real.exp_pos _)
  have hg_mem : N.incidenceMap d.α ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff d.α).mpr d.lower_balance
  have hh_mem : N.incidenceMap β ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff β).mpr d.upper_balance
  have hg0 : N.incidenceMap d.α ≠ 0 :=
    N.incidenceMap_ne_zero_of_steadyState_fluxPair d.α_pos d.μ_ne_zero d.sign_compatible
      d.upper_balance
  -- Also `h = ∂ β ≠ 0`: apply complex-balanced exclusion with swapped pair `(β, -μ)`
  have hh0 : N.incidenceMap β ≠ 0 := by
    have hneg_ne : -d.μ ≠ 0 := neg_ne_zero.mpr d.μ_ne_zero
    have hneg_sc : N.SignCompatibleWithStoich (-d.μ) := by
      obtain ⟨σ, hσmem, hsame⟩ := d.sign_compatible
      refine ⟨-σ, N.stoichSubspace.neg_mem hσmem, fun s => ?_⟩
      simp only [Pi.neg_apply, neg_pos, neg_lt_zero]
      exact ⟨(hsame s).2, (hsame s).1⟩
    have hneg_ub : ∀ s, ∑ r, β r * Real.exp (complexPairing (N.reaction r).source (-d.μ)) *
        N.reactionVector r s = 0 := by
      intro s
      have hterm : ∀ r : N.R,
          β r * Real.exp (complexPairing (N.reaction r).source (-d.μ)) * N.reactionVector r s =
            d.α r * N.reactionVector r s := by
        intro r
        have hpair_neg : complexPairing (N.reaction r).source (-d.μ) =
            - complexPairing (N.reaction r).source d.μ := by
          simp only [complexPairing, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        simp only [β, hpair_neg]
        rw [mul_assoc (d.α r), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      simp_rw [hterm]
      exact d.lower_balance s
    exact N.incidenceMap_ne_zero_of_steadyState_fluxPair hβpos hneg_ne hneg_sc hneg_ub
  let gSub : N.deficiencySubspace := ⟨N.incidenceMap d.α, hg_mem⟩
  let hSub : N.deficiencySubspace := ⟨N.incidenceMap β, hh_mem⟩
  -- Cut-pair conservation helper for arbitrary `g, h`
  have hcut_eqs : ∀ y y' : N.ComplexIdx, N.CutPair y y' →
      N.directedFlux d.α y y' - N.directedFlux d.α y' y = - N.cutSum gSub.val y y' ∧
      Real.exp (complexPairing y.val d.μ) * N.directedFlux d.α y y' -
        Real.exp (complexPairing y'.val d.μ) * N.directedFlux d.α y' y =
          - N.cutSum hSub.val y y' := by
    intro y y' hcut
    have h1 := N.cutSum_incidenceMap_eq_net_flux hcut d.α
    have h2 := N.cutSum_incidenceMap_eq_net_flux hcut β
    have hβ_yy' : N.directedFlux β y y' =
        Real.exp (complexPairing y.val d.μ) * N.directedFlux d.α y y' := by
      simp only [directedFlux, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hsrc : (N.reaction r).source = y.val := congrArg Subtype.val hr.2.1
      rw [hsrc]; ring
    have hβ_y'y : N.directedFlux β y' y =
        Real.exp (complexPairing y'.val d.μ) * N.directedFlux d.α y' y := by
      simp only [directedFlux, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hsrc : (N.reaction r).source = y'.val := congrArg Subtype.val hr.2.1
      rw [hsrc]; ring
    rw [hβ_yy', hβ_y'y] at h2
    exact ⟨h1, h2⟩
  refine ⟨⟨gSub, hSub, ⟨hg_mem, hg0, d.α, d.α_pos, rfl⟩, hh0, d.μ, d.μ_ne_zero,
    d.sign_compatible, ?_, ?_, ?_, fun r r' h => colinear_pairing_sign_agrees h d.μ⟩⟩
  · intro y y' hcut hyterm hsl hKg
    obtain ⟨h1, h2⟩ := hcut_eqs y y' hcut
    have hy'term : N.IsTerminalSLC y'.val := (N.isTerminalSLC_congr hsl).mp hyterm
    have hApos : 0 < N.directedFlux d.α y y' :=
      N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut.symm hy'term)
    have hBpos : 0 < N.directedFlux d.α y' y :=
      N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut hyterm)
    set Kg := N.cutSum gSub.val y y'
    set Kh := N.cutSum hSub.val y y'
    set lam := Kh / Kg
    set θy := Real.exp (complexPairing y.val d.μ)
    set θy' := Real.exp (complexPairing y'.val d.μ)
    have hKh : Kh = lam * Kg := by dsimp [lam]; field_simp [hKg]
    have hid1 : (θy - lam) * N.directedFlux d.α y y' =
        (θy' - lam) * N.directedFlux d.α y' y := by
      rw [hKh] at h2
      linear_combination h2 - lam * h1
    have hid2 : (θy - θy') * N.directedFlux d.α y' y = (θy - lam) * Kg := by
      rw [hKh] at h2
      linear_combination h2 - θy * h1
    refine ⟨⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩, ?_, ?_⟩
    · intro hU
      refine ⟨fun hKpos => Real.exp_lt_exp.mp (by nlinarith),
        fun hKneg => Real.exp_lt_exp.mp (by nlinarith)⟩
    · intro hL
      refine ⟨fun hKpos => Real.exp_lt_exp.mp (by nlinarith),
        fun hKneg => Real.exp_lt_exp.mp (by nlinarith)⟩
  · intro y y' hcut hyterm hsl hKg hKh
    obtain ⟨h1, h2⟩ := hcut_eqs y y' hcut
    have hBpos : 0 < N.directedFlux d.α y' y :=
      N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut hyterm)
    rw [hKg, neg_zero] at h1
    rw [hKh, neg_zero] at h2
    have hθeq : Real.exp (complexPairing y.val d.μ) = Real.exp (complexPairing y'.val d.μ) := by
      have hAB : N.directedFlux d.α y y' = N.directedFlux d.α y' y := by linarith
      rw [hAB] at h2
      nlinarith
    exact Real.exp_injective hθeq
  · intro fᵢ fⱼ fₖ hcop hgi hgj hhi hhj
    exact N.derived_coplanarMOrder_of_linearFunctionals hcop hgi hgj hhi hhj

/-! ## 4. Ellison's Block-Independent Regular Class: Complete Soundness, Necessity & Decidability -/

/-- **A block-independent deficiency basis** of rank `k` (Ellison 1998): a family `g : Fin k →
(N.ComplexIdx → ℝ)` of vectors in `N.deficiencySubspace` spanning `N.deficiencySubspace` such that
every terminal cut pair `(y, y')` has `cutSum (g a) y y' ≠ 0` for at most one block `a : Fin k`.

Examples include any regular deficiency-one network (`k = 1`) and any regular higher-deficiency
network whose linkage-class deficiencies satisfy `δ_θ ≤ 1` and `∑ δ_θ = δ` (`k = δ`), or more
generally any regular network with linearly independent cut-pair colinearity classes. -/
structure DeficiencyBlockBasis (N : Network S) (k : ℕ) where
  /-- The basis vectors in `N.deficiencySubspace`. -/
  g : Fin k → (N.ComplexIdx → ℝ)
  /-- Each basis vector lies in `ker Y ⊓ Im ∂`. -/
  mem : ∀ a : Fin k, g a ∈ N.deficiencySubspace
  /-- Each basis vector is nonzero. -/
  ne_zero : ∀ a : Fin k, g a ≠ 0
  /-- The basis spans `N.deficiencySubspace`. -/
  spans : ∀ w ∈ N.deficiencySubspace, ∃ c : Fin k → ℝ, ∑ a : Fin k, c a • g a = w
  /-- Block-independence on terminal cut pairs: each terminal cut pair is active in at most one
  deficiency block. -/
  cutPair_disjoint : ∀ y y' : N.ComplexIdx,
    N.CutPair y y' → N.IsTerminalSLC y.val → N.StronglyLinked y.val y'.val →
    ∀ a b : Fin k, N.cutSum (g a) y y' ≠ 0 → N.cutSum (g b) y y' ≠ 0 → a = b

/-- Discrete combinatorial configuration for Ellison's block-independent ADA linear system.
For each deficiency block `a : Fin k`:
- `cSign a : SignType` selects the sign of the lower block flux `c_a ∈ {−1, 0, +1}` (not all zero);
- `ratioPos a : Bool` selects whether the upper/lower ratio `λ_a = d_a / c_a` is positive
  (`λ_a = e^{m_a}`) or nonpositive (`λ_a ≤ 0`, placing all active edges of block `a` above `λ_a`);
- `shelf a : N.ComplexIdx → Shelf` assigns shelves to complexes within block `a`. -/
structure ADABlockChoice (N : Network S) (k : ℕ) where
  /-- Sign of the lower coefficient `c_a` for each block `a`. -/
  cSign : Fin k → SignType
  /-- Sign of the upper coefficient `d_a` when `cSign a = 0` (to cover the `c_a = 0, d_a ≠ 0` case
  where a block is complex-balanced at the lower state yet active at the upper state). -/
  dSign : Fin k → SignType
  /-- Whether `λ_a = d_a / c_a > 0` (active when `cSign a ≠ 0`). -/
  ratioPos : Fin k → Bool
  /-- Shelf assignment for each block `a` (used when `cSign a ≠ 0` and `ratioPos a = true`). -/
  shelf : Fin k → N.ComplexIdx → Shelf
  /-- At least one block is active at the lower state (`g ≠ 0`). -/
  cSign_ne_zero : ∃ a : Fin k, cSign a ≠ 0

/-- Linear inequalities imposed by a discrete block choice `ch` on `(μ, m) : (S → ℝ) × (Fin k → ℝ)`. -/
def ADABlockChoice.imposes {N : Network S} {k : ℕ}
    (basis : N.DeficiencyBlockBasis k) (ch : N.ADABlockChoice k)
    (μ : S → ℝ) (m : Fin k → ℝ) : Prop :=
  ∀ y y' : N.ComplexIdx, N.CutPair y y' → N.IsTerminalSLC y.val → N.StronglyLinked y.val y'.val →
    (∀ a : Fin k, N.cutSum (basis.g a) y y' ≠ 0 →
      match ch.cSign a with
      | .zero =>
        match ch.dSign a with
        | .zero => complexPairing y.val μ = complexPairing y'.val μ
        | .pos =>
          (0 < N.cutSum (basis.g a) y y' → complexPairing y.val μ < complexPairing y'.val μ) ∧
          (N.cutSum (basis.g a) y y' < 0 → complexPairing y'.val μ < complexPairing y.val μ)
        | .neg =>
          (0 < N.cutSum (basis.g a) y y' → complexPairing y'.val μ < complexPairing y.val μ) ∧
          (N.cutSum (basis.g a) y y' < 0 → complexPairing y.val μ < complexPairing y'.val μ)
      | .pos =>
        if ch.ratioPos a then
          ch.shelf a y = ch.shelf a y' ∧
          (ch.shelf a y = Shelf.upper →
            m a < complexPairing y.val μ ∧
            (0 < N.cutSum (basis.g a) y y' → complexPairing y'.val μ < complexPairing y.val μ) ∧
            (N.cutSum (basis.g a) y y' < 0 → complexPairing y.val μ < complexPairing y'.val μ)) ∧
          (ch.shelf a y = Shelf.middle →
            complexPairing y.val μ = m a ∧ complexPairing y'.val μ = m a) ∧
          (ch.shelf a y = Shelf.lower →
            complexPairing y.val μ < m a ∧
            (0 < N.cutSum (basis.g a) y y' → complexPairing y.val μ < complexPairing y'.val μ) ∧
            (N.cutSum (basis.g a) y y' < 0 → complexPairing y'.val μ < complexPairing y.val μ))
        else
          (0 < N.cutSum (basis.g a) y y' → complexPairing y'.val μ < complexPairing y.val μ) ∧
          (N.cutSum (basis.g a) y y' < 0 → complexPairing y.val μ < complexPairing y'.val μ)
      | .neg =>
        if ch.ratioPos a then
          ch.shelf a y = ch.shelf a y' ∧
          (ch.shelf a y = Shelf.upper →
            m a < complexPairing y.val μ ∧
            (0 < N.cutSum (basis.g a) y y' → complexPairing y.val μ < complexPairing y'.val μ) ∧
            (N.cutSum (basis.g a) y y' < 0 → complexPairing y'.val μ < complexPairing y.val μ)) ∧
          (ch.shelf a y = Shelf.middle →
            complexPairing y.val μ = m a ∧ complexPairing y'.val μ = m a) ∧
          (ch.shelf a y = Shelf.lower →
            complexPairing y.val μ < m a ∧
            (0 < N.cutSum (basis.g a) y y' → complexPairing y'.val μ < complexPairing y.val μ) ∧
            (N.cutSum (basis.g a) y y' < 0 → complexPairing y.val μ < complexPairing y'.val μ))
        else
          (0 < N.cutSum (basis.g a) y y' → complexPairing y.val μ < complexPairing y'.val μ) ∧
          (N.cutSum (basis.g a) y y' < 0 → complexPairing y'.val μ < complexPairing y.val μ)) ∧
    ((∀ a : Fin k, N.cutSum (basis.g a) y y' = 0) →
      complexPairing y.val μ = complexPairing y'.val μ)

/-- **Block-independent ADA linear feasibility.** Some discrete choice `ch` admits a nonzero
stoichiometrically sign-compatible `μ` and block log-thresholds `m : Fin k → ℝ` satisfying the
purely linear inequalities `ch.imposes basis μ m`. -/
def ADABlockFeasible (N : Network S) {k : ℕ} (basis : N.DeficiencyBlockBasis k) : Prop :=
  ∃ (ch : N.ADABlockChoice k) (μ : S → ℝ) (m : Fin k → ℝ),
    μ ≠ 0 ∧ N.SignCompatibleWithStoich μ ∧ ch.imposes basis μ m

/-- **Necessity of the block-independent ADA linear system** for any regular network admitting a
`DeficiencyBlockBasis N k`. -/
theorem hasMultistationarityCapacity_implies_adaBlockFeasible (N : Network S) {k : ℕ}
    (_hreg : N.RegularNetwork) (basis : N.DeficiencyBlockBasis k)
    (hcap : N.HasMultistationarityCapacity) :
    N.ADABlockFeasible basis := by
  obtain ⟨d⟩ := N.capacity_implies_doaFeasible hcap
  let β : N.R → ℝ := fun r => d.α r * Real.exp (complexPairing (N.reaction r).source d.μ)
  have hg_mem : N.incidenceMap d.α ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff d.α).mpr d.lower_balance
  have hh_mem : N.incidenceMap β ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff β).mpr d.upper_balance
  have hg0 : N.incidenceMap d.α ≠ 0 :=
    N.incidenceMap_ne_zero_of_steadyState_fluxPair d.α_pos d.μ_ne_zero d.sign_compatible
      d.upper_balance
  obtain ⟨c, hc⟩ := basis.spans _ hg_mem
  obtain ⟨c', hc'⟩ := basis.spans _ hh_mem
  have hc_ne : ∃ a : Fin k, SignType.sign (c a) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg0
    rw [← hc]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hca : c a = 0 := sign_eq_zero_iff.mp (hall a)
    rw [hca, zero_smul]
  let m : Fin k → ℝ := fun a =>
    if 0 < c' a / c a then Real.log (c' a / c a) else 0
  let shelfFn : Fin k → N.ComplexIdx → Shelf := fun a y =>
    if m a < complexPairing y.val d.μ then Shelf.upper
    else if complexPairing y.val d.μ < m a then Shelf.lower
    else Shelf.middle
  have hshelf_upper : ∀ a y, shelfFn a y = Shelf.upper ↔ m a < complexPairing y.val d.μ := by
    intro a y; simp only [shelfFn]; split_ifs with h1 h2 <;> simp [h1]
  have hshelf_lower : ∀ a y, shelfFn a y = Shelf.lower ↔ complexPairing y.val d.μ < m a := by
    intro a y; simp only [shelfFn]; split_ifs with h1 h2
    · exact ⟨by simp, fun h => absurd (lt_trans h h1) (lt_irrefl _)⟩
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · exact ⟨by simp, fun h => absurd h h2⟩
  have hshelf_middle : ∀ a y, shelfFn a y = Shelf.middle ↔ complexPairing y.val d.μ = m a := by
    intro a y; simp only [shelfFn]; split_ifs with h1 h2
    · exact ⟨by simp, fun h => absurd h h1.ne'⟩
    · exact ⟨by simp, fun h => absurd h h2.ne⟩
    · exact ⟨fun _ => le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ => rfl⟩
  let ch : N.ADABlockChoice k :=
    { cSign := fun a => SignType.sign (c a)
      dSign := fun a => SignType.sign (c' a)
      ratioPos := fun a => decide (0 < c' a / c a)
      shelf := shelfFn
      cSign_ne_zero := hc_ne }
  -- Helper: cutSum of a linear combination
  have hcut_sum : ∀ (w : Fin k → ℝ) (y y' : N.ComplexIdx),
      N.cutSum (∑ a : Fin k, w a • basis.g a) y y' =
        ∑ a : Fin k, w a * N.cutSum (basis.g a) y y' := by
    intro w y y'
    simp only [cutSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  refine ⟨ch, d.μ, m, d.μ_ne_zero, d.sign_compatible, ?_⟩
  intro y y' hcut hyterm hsl
  have hy'term : N.IsTerminalSLC y'.val := (N.isTerminalSLC_congr hsl).mp hyterm
  have hApos : 0 < N.directedFlux d.α y y' :=
    N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut.symm hy'term)
  have hBpos : 0 < N.directedFlux d.α y' y :=
    N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut hyterm)
  have h1 := N.cutSum_incidenceMap_eq_net_flux hcut d.α
  have h2 := N.cutSum_incidenceMap_eq_net_flux hcut β
  have hβ_yy' : N.directedFlux β y y' =
      Real.exp (complexPairing y.val d.μ) * N.directedFlux d.α y y' := by
    simp only [directedFlux, β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    have hsrc : (N.reaction r).source = y.val := congrArg Subtype.val hr.2.1
    rw [hsrc]; ring
  have hβ_y'y : N.directedFlux β y' y =
      Real.exp (complexPairing y'.val d.μ) * N.directedFlux d.α y' y := by
    simp only [directedFlux, β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    have hsrc : (N.reaction r).source = y'.val := congrArg Subtype.val hr.2.1
    rw [hsrc]; ring
  rw [hβ_yy', hβ_y'y, ← hc'] at h2
  rw [← hc] at h1
  rw [hcut_sum c y y'] at h1
  rw [hcut_sum c' y y'] at h2
  constructor
  · intro a hKa
    -- By block-independence, only block `a` contributes to both sums
    have hsum_c : ∑ b : Fin k, c b * N.cutSum (basis.g b) y y' = c a * N.cutSum (basis.g a) y y' := by
      rw [Finset.sum_eq_single a]
      · intro b _ hba
        have hb0 : N.cutSum (basis.g b) y y' = 0 := by
          by_contra hne; exact hba (basis.cutPair_disjoint y y' hcut hyterm hsl b a hne hKa)
        rw [hb0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum_c' : ∑ b : Fin k, c' b * N.cutSum (basis.g b) y y' =
        c' a * N.cutSum (basis.g a) y y' := by
      rw [Finset.sum_eq_single a]
      · intro b _ hba
        have hb0 : N.cutSum (basis.g b) y y' = 0 := by
          by_contra hne; exact hba (basis.cutPair_disjoint y y' hcut hyterm hsl b a hne hKa)
        rw [hb0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum_c] at h1
    rw [hsum_c'] at h2
    set Ka := N.cutSum (basis.g a) y y'
    set θy := Real.exp (complexPairing y.val d.μ)
    set θy' := Real.exp (complexPairing y'.val d.μ)
    change match SignType.sign (c a) with
      | .zero => _ | .pos => _ | .neg => _
    cases hcs : SignType.sign (c a) with
    | zero =>
      have hca0 : c a = 0 := sign_eq_zero_iff.mp hcs
      rw [hca0, zero_mul, neg_zero] at h1
      have hAB : N.directedFlux d.α y y' = N.directedFlux d.α y' y := by linarith
      rw [hAB] at h2
      change match SignType.sign (c' a) with | .zero => _ | .pos => _ | .neg => _
      cases hds : SignType.sign (c' a) with
      | zero =>
        have hc'a0 : c' a = 0 := sign_eq_zero_iff.mp hds
        rw [hc'a0, zero_mul, neg_zero] at h2
        exact Real.exp_injective (by nlinarith)
      | pos =>
        have hc'a : 0 < c' a := sign_eq_one_iff.mp hds
        refine ⟨fun hKp => Real.exp_lt_exp.mp (by nlinarith),
          fun hKn => Real.exp_lt_exp.mp (by nlinarith)⟩
      | neg =>
        have hc'a : c' a < 0 := sign_eq_neg_one_iff.mp hds
        refine ⟨fun hKp => Real.exp_lt_exp.mp (by nlinarith),
          fun hKn => Real.exp_lt_exp.mp (by nlinarith)⟩
    | pos =>
      have hca : 0 < c a := sign_eq_one_iff.mp hcs
      set lam := c' a / c a
      have hc'a : c' a = lam * c a := by dsimp [lam]; field_simp [hca.ne']
      have hid1 : (θy - lam) * N.directedFlux d.α y y' =
          (θy' - lam) * N.directedFlux d.α y' y := by
        rw [hc'a] at h2; linear_combination h2 - lam * h1
      have hid2 : (θy - θy') * N.directedFlux d.α y' y = (θy - lam) * (c a * Ka) := by
        rw [hc'a] at h2; linear_combination h2 - θy * h1
      dsimp only [ch]
      by_cases hlam : 0 < c' a / c a
      · simp only [decide_eq_true hlam, ite_true]
        have hma : Real.exp (m a) = lam := by
          simp only [m, hlam, ite_true]; exact Real.exp_log hlam
        have hsh_eq : shelfFn a y = shelfFn a y' := by
          rcases lt_trichotomy (m a) (complexPairing y.val d.μ) with hU | hM | hL
          · have hθy : lam < θy := by rw [← hma]; exact Real.exp_lt_exp.mpr hU
            have hθy' : lam < θy' := by nlinarith
            have hU' : m a < complexPairing y'.val d.μ := Real.exp_lt_exp.mp (by rwa [hma])
            rw [(hshelf_upper a y).mpr hU, (hshelf_upper a y').mpr hU']
          · have hθy : θy = lam := by dsimp only [θy]; rw [← hM, hma]
            have hθy' : θy' = lam := by nlinarith
            have hM' : complexPairing y'.val d.μ = m a := Real.exp_injective (hθy'.trans hma.symm)
            rw [(hshelf_middle a y).mpr hM.symm, (hshelf_middle a y').mpr hM']
          · have hθy : θy < lam := by rw [← hma]; exact Real.exp_lt_exp.mpr hL
            have hθy' : θy' < lam := by nlinarith
            have hL' : complexPairing y'.val d.μ < m a := Real.exp_lt_exp.mp (by rwa [hma])
            rw [(hshelf_lower a y).mpr hL, (hshelf_lower a y').mpr hL']
        refine ⟨hsh_eq, ?_, ?_, ?_⟩
        · intro hU
          have hmy : m a < complexPairing y.val d.μ := (hshelf_upper a y).mp hU
          have hθy : lam < θy := by rw [← hma]; exact Real.exp_lt_exp.mpr hmy
          refine ⟨hmy, fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
          · have hprod : 0 < (θy - lam) * (c a * Ka) := mul_pos (sub_pos.mpr hθy) (mul_pos hca hKp)
            exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
          · have hprod : (θy - lam) * (c a * Ka) < 0 :=
              mul_neg_of_pos_of_neg (sub_pos.mpr hθy) (mul_neg_of_pos_of_neg hca hKn)
            exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
        · intro hM
          have hmy : complexPairing y.val d.μ = m a := (hshelf_middle a y).mp hM
          have hθy : θy = lam := by dsimp only [θy]; rw [hmy, hma]
          have h0 : (θy' - lam) * N.directedFlux d.α y' y = 0 := by rw [← hid1, hθy, sub_self, zero_mul]
          have hθy' : θy' = lam := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hBpos.ne')
          exact ⟨hmy, Real.exp_injective (hθy'.trans hma.symm)⟩
        · intro hL
          have hmy : complexPairing y.val d.μ < m a := (hshelf_lower a y).mp hL
          have hθy : θy < lam := by rw [← hma]; exact Real.exp_lt_exp.mpr hmy
          refine ⟨hmy, fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
          · have hprod : (θy - lam) * (c a * Ka) < 0 :=
              mul_neg_of_neg_of_pos (sub_neg.mpr hθy) (mul_pos hca hKp)
            exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
          · have hprod : 0 < (θy - lam) * (c a * Ka) :=
              mul_pos_of_neg_of_neg (sub_neg.mpr hθy) (mul_neg_of_pos_of_neg hca hKn)
            exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
      · simp only [decide_eq_false hlam, Bool.false_eq_true, ite_false]
        have hlam_le : lam ≤ 0 := not_lt.mp hlam
        have hθy : lam < θy := lt_of_le_of_lt hlam_le (Real.exp_pos _)
        refine ⟨fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
        · have hprod : 0 < (θy - lam) * (c a * Ka) := mul_pos (sub_pos.mpr hθy) (mul_pos hca hKp)
          exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
        · have hprod : (θy - lam) * (c a * Ka) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hθy) (mul_neg_of_pos_of_neg hca hKn)
          exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
    | neg =>
      have hca : c a < 0 := sign_eq_neg_one_iff.mp hcs
      set lam := c' a / c a
      have hc'a : c' a = lam * c a := by dsimp [lam]; field_simp [hca.ne]
      have hid1 : (θy - lam) * N.directedFlux d.α y y' =
          (θy' - lam) * N.directedFlux d.α y' y := by
        rw [hc'a] at h2; linear_combination h2 - lam * h1
      have hid2 : (θy - θy') * N.directedFlux d.α y' y = (θy - lam) * (c a * Ka) := by
        rw [hc'a] at h2; linear_combination h2 - θy * h1
      dsimp only [ch]
      by_cases hlam : 0 < c' a / c a
      · simp only [decide_eq_true hlam, ite_true]
        have hma : Real.exp (m a) = lam := by
          simp only [m, hlam, ite_true]; exact Real.exp_log hlam
        have hsh_eq : shelfFn a y = shelfFn a y' := by
          rcases lt_trichotomy (m a) (complexPairing y.val d.μ) with hU | hM | hL
          · have hθy : lam < θy := by rw [← hma]; exact Real.exp_lt_exp.mpr hU
            have hθy' : lam < θy' := sub_pos.mp (pos_of_mul_pos_left
              (hid1 ▸ mul_pos (sub_pos.mpr hθy) hApos) hBpos.le)
            have hU' : m a < complexPairing y'.val d.μ := Real.exp_lt_exp.mp (by rwa [hma])
            rw [(hshelf_upper a y).mpr hU, (hshelf_upper a y').mpr hU']
          · have hθy : θy = lam := by dsimp only [θy]; rw [← hM, hma]
            have h0 : (θy' - lam) * N.directedFlux d.α y' y = 0 := by rw [← hid1, hθy, sub_self, zero_mul]
            have hθy' : θy' = lam := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hBpos.ne')
            have hM' : complexPairing y'.val d.μ = m a := Real.exp_injective (hθy'.trans hma.symm)
            rw [(hshelf_middle a y).mpr hM.symm, (hshelf_middle a y').mpr hM']
          · have hθy : θy < lam := by rw [← hma]; exact Real.exp_lt_exp.mpr hL
            have hθy' : θy' < lam := sub_neg.mp (neg_of_mul_neg_left
              (hid1 ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hθy) hApos) hBpos.le)
            have hL' : complexPairing y'.val d.μ < m a := Real.exp_lt_exp.mp (by rwa [hma])
            rw [(hshelf_lower a y).mpr hL, (hshelf_lower a y').mpr hL']
        refine ⟨hsh_eq, ?_, ?_, ?_⟩
        · intro hU
          have hmy : m a < complexPairing y.val d.μ := (hshelf_upper a y).mp hU
          have hθy : lam < θy := by rw [← hma]; exact Real.exp_lt_exp.mpr hmy
          refine ⟨hmy, fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
          · have hprod : (θy - lam) * (c a * Ka) < 0 :=
              mul_neg_of_pos_of_neg (sub_pos.mpr hθy) (mul_neg_of_neg_of_pos hca hKp)
            exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
          · have hprod : 0 < (θy - lam) * (c a * Ka) :=
              mul_pos (sub_pos.mpr hθy) (mul_pos_of_neg_of_neg hca hKn)
            exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
        · intro hM
          have hmy : complexPairing y.val d.μ = m a := (hshelf_middle a y).mp hM
          have hθy : θy = lam := by dsimp only [θy]; rw [hmy, hma]
          have h0 : (θy' - lam) * N.directedFlux d.α y' y = 0 := by rw [← hid1, hθy, sub_self, zero_mul]
          have hθy' : θy' = lam := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hBpos.ne')
          exact ⟨hmy, Real.exp_injective (hθy'.trans hma.symm)⟩
        · intro hL
          have hmy : complexPairing y.val d.μ < m a := (hshelf_lower a y).mp hL
          have hθy : θy < lam := by rw [← hma]; exact Real.exp_lt_exp.mpr hmy
          refine ⟨hmy, fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
          · have hprod : 0 < (θy - lam) * (c a * Ka) :=
              mul_pos_of_neg_of_neg (sub_neg.mpr hθy) (mul_neg_of_neg_of_pos hca hKp)
            exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
          · have hprod : (θy - lam) * (c a * Ka) < 0 :=
              mul_neg_of_neg_of_pos (sub_neg.mpr hθy) (mul_pos_of_neg_of_neg hca hKn)
            exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
      · simp only [decide_eq_false hlam, Bool.false_eq_true, ite_false]
        have hlam_le : lam ≤ 0 := not_lt.mp hlam
        have hθy : lam < θy := lt_of_le_of_lt hlam_le (Real.exp_pos _)
        refine ⟨fun hKp => Real.exp_lt_exp.mp ?_, fun hKn => Real.exp_lt_exp.mp ?_⟩
        · have hprod : (θy - lam) * (c a * Ka) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hθy) (mul_neg_of_neg_of_pos hca hKp)
          exact sub_neg.mp (neg_of_mul_neg_left (hid2.symm ▸ hprod) hBpos.le)
        · have hprod : 0 < (θy - lam) * (c a * Ka) :=
            mul_pos (sub_pos.mpr hθy) (mul_pos_of_neg_of_neg hca hKn)
          exact sub_pos.mp (pos_of_mul_pos_left (hid2.symm ▸ hprod) hBpos.le)
  · intro hall0
    have hs1 : ∑ a : Fin k, c a * N.cutSum (basis.g a) y y' = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hall0 a, mul_zero]
    have hs2 : ∑ a : Fin k, c' a * N.cutSum (basis.g a) y y' = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hall0 a, mul_zero]
    rw [hs1, neg_zero] at h1
    rw [hs2, neg_zero] at h2
    have hAB : N.directedFlux d.α y y' = N.directedFlux d.α y' y := by linarith
    rw [hAB] at h2
    exact Real.exp_injective (by nlinarith)

/-- **Sufficiency of the block-independent ADA linear system** for any weakly reversible regular
network admitting a `DeficiencyBlockBasis N k` (arbitrary deficiency `k = δ ≥ 1`). -/
theorem adaBlockFeasible_implies_hasMultistationarityCapacity (N : Network S) {k : ℕ}
    (hreg : N.RegularNetwork) (hwr : N.WeaklyReversible)
    (basis : N.DeficiencyBlockBasis k)
    (hfeas : N.ADABlockFeasible basis) :
    N.HasMultistationarityCapacity := by
  obtain ⟨ch, μ, m, hμ0, hsc, himp⟩ := hfeas
  -- Realize lower coefficients c_a ∈ {-1, 0, 1} and upper coefficients d_a
  let c : Fin k → ℝ := fun a =>
    match ch.cSign a with | .pos => 1 | .neg => -1 | .zero => 0
  let d : Fin k → ℝ := fun a =>
    match ch.cSign a with
    | .pos => if ch.ratioPos a then Real.exp (m a) else -1
    | .neg => if ch.ratioPos a then -Real.exp (m a) else 1
    | .zero => match ch.dSign a with | .pos => 1 | .neg => -1 | .zero => 0
  let gTot : N.ComplexIdx → ℝ := ∑ a : Fin k, c a • basis.g a
  let hTot : N.ComplexIdx → ℝ := ∑ a : Fin k, d a • basis.g a
  have hgTot_mem : gTot ∈ N.deficiencySubspace :=
    N.deficiencySubspace.sum_mem fun a _ => N.deficiencySubspace.smul_mem (c a) (basis.mem a)
  have hhTot_mem : hTot ∈ N.deficiencySubspace :=
    N.deficiencySubspace.sum_mem fun a _ => N.deficiencySubspace.smul_mem (d a) (basis.mem a)
  have hgTot_conf : N.IsConfluenceVector gTot := (Submodule.mem_inf.mp hgTot_mem).2
  have hhTot_conf : N.IsConfluenceVector hTot := (Submodule.mem_inf.mp hhTot_mem).2
  let θ : N.ComplexIdx → ℝ := fun y => Real.exp (complexPairing y.val μ)
  -- Helper: cutSum of gTot and hTot
  have hcut_g : ∀ y y', N.cutSum gTot y y' = ∑ a : Fin k, c a * N.cutSum (basis.g a) y y' := by
    intro y y'; simp only [cutSum, gTot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hcut_h : ∀ y y', N.cutSum hTot y y' = ∑ a : Fin k, d a * N.cutSum (basis.g a) y y' := by
    intro y y'; simp only [cutSum, hTot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  -- In a weakly reversible network, every complex is in a terminal SLC
  have hall_term : ∀ v : N.ComplexIdx, N.IsTerminalSLC v.val := by
    intro v r hsl
    exact ⟨hsl.1.trans (N.reaches_of_reaction r), (hwr r).trans hsl.2⟩
  -- Closed-form edge flux A(y, y') solving A(y,y') - A(y',y) = -[gTot, y→y', y]
  -- and θ_y A(y,y') - θ_{y'} A(y',y) = -[hTot, y→y', y]
  let A : N.ComplexIdx → N.ComplexIdx → ℝ := fun y y' =>
    let Kg := N.cutSum gTot y y'
    let Kh := N.cutSum hTot y y'
    if θ y = θ y' then 1 + |Kg| - Kg / 2
    else (θ y' * Kg - Kh) / (θ y - θ y')
  -- Verify positivity and lower/upper balance of A on every adjacent pair (y, y')
  have hA_props : ∀ y y' : N.ComplexIdx, N.linkageGraph.Adj y y' →
      0 < A y y' ∧
      A y y' - A y' y = - N.cutSum gTot y y' ∧
      θ y * A y y' - θ y' * A y' y = - N.cutSum hTot y y' := by
    intro y y' hadj
    have hyterm := hall_term y
    have hy'term := hall_term y'
    have hsl : N.StronglyLinked y.val y'.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N y y').mpr hadj.reachable) hyterm hy'term
    have hcut : N.CutPair y y' := hreg.cutPair hadj hyterm hsl
    have hKg_sym : N.cutSum gTot y' y = - N.cutSum gTot y y' := by
      have := N.cutSum_antisymm hgTot_conf hcut; linarith
    have hKh_sym : N.cutSum hTot y' y = - N.cutSum hTot y y' := by
      have := N.cutSum_antisymm hhTot_conf hcut; linarith
    set Kg := N.cutSum gTot y y'
    set Kh := N.cutSum hTot y y'
    have hbal_ne : θ y ≠ θ y' →
        A y y' - A y' y = - Kg ∧ θ y * A y y' - θ y' * A y' y = - Kh := by
      intro hne
      have hne' : θ y' ≠ θ y := hne.symm
      have hden : θ y - θ y' ≠ 0 := sub_ne_zero.mpr hne
      have hden' : θ y' - θ y ≠ 0 := sub_ne_zero.mpr hne'
      have hAy : A y y' = (θ y' * Kg - Kh) / (θ y - θ y') := by simp [A, hne, Kg, Kh]
      have hAy' : A y' y = (θ y * Kg - Kh) / (θ y - θ y') := by
        change (if θ y' = θ y then _ else (θ y * N.cutSum gTot y' y - N.cutSum hTot y' y) /
          (θ y' - θ y)) = _
        rw [ite_eq_right hne', hKg_sym, hKh_sym]
        field_simp [hden, hden']; ring
      rw [hAy, hAy']
      constructor <;> (field_simp [hden]; ring)
    have hrules := himp y y' hcut hyterm hsl
    by_cases hex : ∃ a : Fin k, N.cutSum (basis.g a) y y' ≠ 0
    · obtain ⟨a, hKa⟩ := hex
      have hKg_eq : Kg = c a * N.cutSum (basis.g a) y y' := by
        dsimp only [Kg]; rw [hcut_g, Finset.sum_eq_single a]
        · intro b _ hba
          have hb0 : N.cutSum (basis.g b) y y' = 0 := by
            by_contra hne; exact hba (basis.cutPair_disjoint y y' hcut hyterm hsl b a hne hKa)
          rw [hb0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hKh_eq : Kh = d a * N.cutSum (basis.g a) y y' := by
        dsimp only [Kh]; rw [hcut_h, Finset.sum_eq_single a]
        · intro b _ hba
          have hb0 : N.cutSum (basis.g b) y y' = 0 := by
            by_contra hne; exact hba (basis.cutPair_disjoint y y' hcut hyterm hsl b a hne hKa)
          rw [hb0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      set Ka := N.cutSum (basis.g a) y y'
      have ha_rule := hrules.1 a hKa
      cases hcs : ch.cSign a with
      | zero =>
        rw [hcs] at ha_rule
        have hca0 : c a = 0 := by simp [c, hcs]
        have hKg0 : Kg = 0 := by rw [hKg_eq, hca0, zero_mul]
        cases hds : ch.dSign a with
        | zero =>
          rw [hds] at ha_rule
          have hda0 : d a = 0 := by simp [d, hcs, hds]
          have hKh0 : Kh = 0 := by rw [hKh_eq, hda0, zero_mul]
          have hθeq : θ y = θ y' := congrArg Real.exp ha_rule
          have hAy : A y y' = 1 := by
            change (if θ y = θ y' then 1 + |Kg| - Kg / 2 else _) = 1
            simp only [hθeq, ite_true, hKg0]; norm_num
          have hAy' : A y' y = 1 := by
            change (if θ y' = θ y then 1 + |N.cutSum gTot y' y| - N.cutSum gTot y' y / 2 else _) = 1
            simp only [hθeq.symm, ite_true, hKg_sym, hKg0]; norm_num
          exact ⟨by rw [hAy]; exact one_pos, by rw [hAy, hAy', hKg0]; ring,
            by rw [hAy, hAy', hKh0, hθeq]; ring⟩
        | pos =>
          rw [hds] at ha_rule
          have hda1 : d a = 1 := by simp [d, hcs, hds]
          have hKh1 : Kh = Ka := by rw [hKh_eq, hda1, one_mul]
          have hne : θ y ≠ θ y' := by
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact (Real.exp_lt_exp.mpr (ha_rule.2 hKn)).ne'
            · exact (Real.exp_lt_exp.mpr (ha_rule.1 hKp)).ne
          have hApos : 0 < A y y' := by
            change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
            rw [ite_eq_right hne, hKg0, mul_zero, zero_sub, hKh1]
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact div_pos (neg_pos.mpr hKn) (sub_pos.mpr (Real.exp_lt_exp.mpr (ha_rule.2 hKn)))
            · exact div_pos_of_neg_of_neg (neg_neg_of_pos hKp)
                (sub_neg.mpr (Real.exp_lt_exp.mpr (ha_rule.1 hKp)))
          exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
        | neg =>
          rw [hds] at ha_rule
          have hda1 : d a = -1 := by simp [d, hcs, hds]
          have hKh1 : Kh = -Ka := by rw [hKh_eq, hda1, neg_one_mul]
          have hne : θ y ≠ θ y' := by
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact (Real.exp_lt_exp.mpr (ha_rule.2 hKn)).ne
            · exact (Real.exp_lt_exp.mpr (ha_rule.1 hKp)).ne'
          have hApos : 0 < A y y' := by
            change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
            rw [ite_eq_right hne, hKg0, mul_zero, zero_sub, hKh1, neg_neg]
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact div_pos_of_neg_of_neg hKn (sub_neg.mpr (Real.exp_lt_exp.mpr (ha_rule.2 hKn)))
            · exact div_pos hKp (sub_pos.mpr (Real.exp_lt_exp.mpr (ha_rule.1 hKp)))
          exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
      | pos =>
        rw [hcs] at ha_rule
        have hca1 : c a = 1 := by simp [c, hcs]
        have hKg1 : Kg = Ka := by rw [hKg_eq, hca1, one_mul]
        cases hrp : ch.ratioPos a with
        | true =>
          simp only [hrp, ite_true] at ha_rule
          have hda : d a = Real.exp (m a) := by simp [d, hcs, hrp]
          have hKh1 : Kh = Real.exp (m a) * Ka := by rw [hKh_eq, hda]
          cases hsy : ch.shelf a y with
          | middle =>
            obtain ⟨hmy, hmy'⟩ := ha_rule.2.2.1 hsy
            have hθy : θ y = Real.exp (m a) := congrArg Real.exp hmy
            have hθy' : θ y' = Real.exp (m a) := congrArg Real.exp hmy'
            have hθeq : θ y = θ y' := hθy.trans hθy'.symm
            have hAy : A y y' = 1 + |Kg| - Kg / 2 := by
              change (if θ y = θ y' then 1 + |Kg| - Kg / 2 else _) = _
              simp only [hθeq, ite_true]
            have hAy' : A y' y = 1 + |Kg| + Kg / 2 := by
              change (if θ y' = θ y then 1 + |N.cutSum gTot y' y| - N.cutSum gTot y' y / 2 else _) = _
              simp only [hθeq.symm, ite_true, hKg_sym, abs_neg]; ring
            refine ⟨?_, ?_, ?_⟩
            · rw [hAy]; linarith [le_abs_self Kg, abs_nonneg Kg]
            · rw [hAy, hAy']; ring
            · rw [hAy, hAy', hθy, hθy', hKh1, ← hKg1]; ring
          | upper =>
            obtain ⟨hmy, hgt, hlt⟩ := ha_rule.2.1 hsy
            have hsy' : ch.shelf a y' = Shelf.upper := ha_rule.1.symm.trans hsy
            have hmy' : m a < complexPairing y'.val μ := by
              have hKa' : N.cutSum (basis.g a) y' y ≠ 0 := by
                have hs := N.cutSum_antisymm (Submodule.mem_inf.mp (basis.mem a)).2 hcut
                intro h0; rw [h0, neg_zero] at hs; exact hKa hs
              have hsym := (himp y' y hcut.symm hy'term hsl.symm).1 a hKa'
              rw [hcs] at hsym; simp only [hrp, ite_true] at hsym
              exact (hsym.2.1 hsy').1
            have hθy' : Real.exp (m a) < θ y' := Real.exp_lt_exp.mpr hmy'
            have hne : θ y ≠ θ y' := by
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact (Real.exp_lt_exp.mpr (hlt hKn)).ne
              · exact (Real.exp_lt_exp.mpr (hgt hKp)).ne'
            have hApos : 0 < A y y' := by
              change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
              rw [ite_eq_right hne, hKg1, hKh1]
              have hnum : θ y' * Ka - Real.exp (m a) * Ka = (θ y' - Real.exp (m a)) * Ka := by ring
              rw [hnum, mul_div_assoc]
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact mul_pos (sub_pos.mpr hθy')
                  (div_pos_of_neg_of_neg hKn (sub_neg.mpr (Real.exp_lt_exp.mpr (hlt hKn))))
              · exact mul_pos (sub_pos.mpr hθy')
                  (div_pos hKp (sub_pos.mpr (Real.exp_lt_exp.mpr (hgt hKp))))
            exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
          | lower =>
            obtain ⟨hmy, hlt, hgt⟩ := ha_rule.2.2.2 hsy
            have hsy' : ch.shelf a y' = Shelf.lower := ha_rule.1.symm.trans hsy
            have hmy' : complexPairing y'.val μ < m a := by
              have hKa' : N.cutSum (basis.g a) y' y ≠ 0 := by
                have hs := N.cutSum_antisymm (Submodule.mem_inf.mp (basis.mem a)).2 hcut
                intro h0; rw [h0, neg_zero] at hs; exact hKa hs
              have hsym := (himp y' y hcut.symm hy'term hsl.symm).1 a hKa'
              rw [hcs] at hsym; simp only [hrp, ite_true] at hsym
              exact (hsym.2.2.2 hsy').1
            have hθy' : θ y' < Real.exp (m a) := Real.exp_lt_exp.mpr hmy'
            have hne : θ y ≠ θ y' := by
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact (Real.exp_lt_exp.mpr (hgt hKn)).ne'
              · exact (Real.exp_lt_exp.mpr (hlt hKp)).ne
            have hApos : 0 < A y y' := by
              change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
              rw [ite_eq_right hne, hKg1, hKh1]
              have hnum : θ y' * Ka - Real.exp (m a) * Ka = (θ y' - Real.exp (m a)) * Ka := by ring
              rw [hnum, mul_div_assoc]
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact mul_pos_of_neg_of_neg (sub_neg.mpr hθy')
                  (div_neg_of_neg_of_pos hKn (sub_pos.mpr (Real.exp_lt_exp.mpr (hgt hKn))))
              · exact mul_pos_of_neg_of_neg (sub_neg.mpr hθy')
                  (div_neg_of_pos_of_neg hKp (sub_neg.mpr (Real.exp_lt_exp.mpr (hlt hKp))))
            exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
        | false =>
          simp only [hrp, Bool.false_eq_true, ite_false] at ha_rule
          have hda : d a = -1 := by simp [d, hcs, hrp]
          have hKh1 : Kh = -Ka := by rw [hKh_eq, hda, neg_one_mul]
          have hne : θ y ≠ θ y' := by
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact (Real.exp_lt_exp.mpr (ha_rule.2 hKn)).ne
            · exact (Real.exp_lt_exp.mpr (ha_rule.1 hKp)).ne'
          have hApos : 0 < A y y' := by
            change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
            rw [ite_eq_right hne, hKg1, hKh1]
            have hnum : θ y' * Ka - -Ka = (θ y' + 1) * Ka := by ring
            rw [hnum, mul_div_assoc]
            have hpos1 : 0 < θ y' + 1 := by linarith [Real.exp_pos (complexPairing y'.val μ)]
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact mul_pos hpos1
                (div_pos_of_neg_of_neg hKn (sub_neg.mpr (Real.exp_lt_exp.mpr (ha_rule.2 hKn))))
            · exact mul_pos hpos1
                (div_pos hKp (sub_pos.mpr (Real.exp_lt_exp.mpr (ha_rule.1 hKp))))
          exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
      | neg =>
        rw [hcs] at ha_rule
        have hca1 : c a = -1 := by simp [c, hcs]
        have hKg1 : Kg = -Ka := by rw [hKg_eq, hca1, neg_one_mul]
        cases hrp : ch.ratioPos a with
        | true =>
          simp only [hrp, ite_true] at ha_rule
          have hda : d a = -Real.exp (m a) := by simp [d, hcs, hrp]
          have hKh1 : Kh = -(Real.exp (m a) * Ka) := by rw [hKh_eq, hda]; ring
          cases hsy : ch.shelf a y with
          | middle =>
            obtain ⟨hmy, hmy'⟩ := ha_rule.2.2.1 hsy
            have hθy : θ y = Real.exp (m a) := congrArg Real.exp hmy
            have hθy' : θ y' = Real.exp (m a) := congrArg Real.exp hmy'
            have hθeq : θ y = θ y' := hθy.trans hθy'.symm
            have hAy : A y y' = 1 + |Kg| - Kg / 2 := by
              change (if θ y = θ y' then 1 + |Kg| - Kg / 2 else _) = _
              simp only [hθeq, ite_true]
            have hAy' : A y' y = 1 + |Kg| + Kg / 2 := by
              change (if θ y' = θ y then 1 + |N.cutSum gTot y' y| - N.cutSum gTot y' y / 2 else _) = _
              simp only [hθeq.symm, ite_true, hKg_sym, abs_neg]; ring
            refine ⟨?_, ?_, ?_⟩
            · rw [hAy]; linarith [le_abs_self Kg, abs_nonneg Kg]
            · rw [hAy, hAy']; ring
            · rw [hAy, hAy', hθy, hθy', hKh1, hKg1]; ring
          | upper =>
            obtain ⟨hmy, hlt, hgt⟩ := ha_rule.2.1 hsy
            have hsy' : ch.shelf a y' = Shelf.upper := ha_rule.1.symm.trans hsy
            have hmy' : m a < complexPairing y'.val μ := by
              have hKa' : N.cutSum (basis.g a) y' y ≠ 0 := by
                have hs := N.cutSum_antisymm (Submodule.mem_inf.mp (basis.mem a)).2 hcut
                intro h0; rw [h0, neg_zero] at hs; exact hKa hs
              have hsym := (himp y' y hcut.symm hy'term hsl.symm).1 a hKa'
              rw [hcs] at hsym; simp only [hrp, ite_true] at hsym
              exact (hsym.2.1 hsy').1
            have hθy' : Real.exp (m a) < θ y' := Real.exp_lt_exp.mpr hmy'
            have hne : θ y ≠ θ y' := by
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact (Real.exp_lt_exp.mpr (hgt hKn)).ne'
              · exact (Real.exp_lt_exp.mpr (hlt hKp)).ne
            have hApos : 0 < A y y' := by
              change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
              rw [ite_eq_right hne, hKg1, hKh1]
              have hnum : θ y' * -Ka - -(Real.exp (m a) * Ka) =
                  (θ y' - Real.exp (m a)) * (-Ka) := by ring
              rw [hnum, mul_div_assoc]
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact mul_pos (sub_pos.mpr hθy')
                  (div_pos (neg_pos.mpr hKn) (sub_pos.mpr (Real.exp_lt_exp.mpr (hgt hKn))))
              · exact mul_pos (sub_pos.mpr hθy')
                  (div_pos_of_neg_of_neg (neg_neg_of_pos hKp)
                    (sub_neg.mpr (Real.exp_lt_exp.mpr (hlt hKp))))
            exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
          | lower =>
            obtain ⟨hmy, hgt, hlt⟩ := ha_rule.2.2.2 hsy
            have hsy' : ch.shelf a y' = Shelf.lower := ha_rule.1.symm.trans hsy
            have hmy' : complexPairing y'.val μ < m a := by
              have hKa' : N.cutSum (basis.g a) y' y ≠ 0 := by
                have hs := N.cutSum_antisymm (Submodule.mem_inf.mp (basis.mem a)).2 hcut
                intro h0; rw [h0, neg_zero] at hs; exact hKa hs
              have hsym := (himp y' y hcut.symm hy'term hsl.symm).1 a hKa'
              rw [hcs] at hsym; simp only [hrp, ite_true] at hsym
              exact (hsym.2.2.2 hsy').1
            have hθy' : θ y' < Real.exp (m a) := Real.exp_lt_exp.mpr hmy'
            have hne : θ y ≠ θ y' := by
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact (Real.exp_lt_exp.mpr (hlt hKn)).ne
              · exact (Real.exp_lt_exp.mpr (hgt hKp)).ne'
            have hApos : 0 < A y y' := by
              change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
              rw [ite_eq_right hne, hKg1, hKh1]
              have hnum : θ y' * -Ka - -(Real.exp (m a) * Ka) =
                  (θ y' - Real.exp (m a)) * (-Ka) := by ring
              rw [hnum, mul_div_assoc]
              rcases lt_or_gt_of_ne hKa with hKn | hKp
              · exact mul_pos_of_neg_of_neg (sub_neg.mpr hθy')
                  (div_neg_of_pos_of_neg (neg_pos.mpr hKn)
                    (sub_neg.mpr (Real.exp_lt_exp.mpr (hlt hKn))))
              · exact mul_pos_of_neg_of_neg (sub_neg.mpr hθy')
                  (div_neg_of_neg_of_pos (neg_neg_of_pos hKp)
                    (sub_pos.mpr (Real.exp_lt_exp.mpr (hgt hKp))))
            exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
        | false =>
          simp only [hrp, Bool.false_eq_true, ite_false] at ha_rule
          have hda : d a = 1 := by simp [d, hcs, hrp]
          have hKh1 : Kh = Ka := by rw [hKh_eq, hda, one_mul]
          have hne : θ y ≠ θ y' := by
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact (Real.exp_lt_exp.mpr (ha_rule.2 hKn)).ne'
            · exact (Real.exp_lt_exp.mpr (ha_rule.1 hKp)).ne
          have hApos : 0 < A y y' := by
            change 0 < if θ y = θ y' then _ else (θ y' * Kg - Kh) / (θ y - θ y')
            rw [ite_eq_right hne, hKg1, hKh1]
            have hnum : θ y' * -Ka - Ka = (θ y' + 1) * (-Ka) := by ring
            rw [hnum, mul_div_assoc]
            have hpos1 : 0 < θ y' + 1 := by linarith [Real.exp_pos (complexPairing y'.val μ)]
            rcases lt_or_gt_of_ne hKa with hKn | hKp
            · exact mul_pos hpos1
                (div_pos (neg_pos.mpr hKn) (sub_pos.mpr (Real.exp_lt_exp.mpr (ha_rule.2 hKn))))
            · exact mul_pos hpos1
                (div_pos_of_neg_of_neg (neg_neg_of_pos hKp)
                  (sub_neg.mpr (Real.exp_lt_exp.mpr (ha_rule.1 hKp))))
          exact ⟨hApos, (hbal_ne hne).1, (hbal_ne hne).2⟩
    · push Not at hex
      have hKg0 : Kg = 0 := by dsimp only [Kg]; rw [hcut_g]; exact Finset.sum_eq_zero fun a _ => by rw [hex a, mul_zero]
      have hKh0 : Kh = 0 := by dsimp only [Kh]; rw [hcut_h]; exact Finset.sum_eq_zero fun a _ => by rw [hex a, mul_zero]
      have hθeq : θ y = θ y' := congrArg Real.exp (hrules.2 hex)
      have hAy : A y y' = 1 := by
        change (if θ y = θ y' then 1 + |Kg| - Kg / 2 else _) = 1
        simp only [hθeq, ite_true, hKg0]; norm_num
      have hAy' : A y' y = 1 := by
        change (if θ y' = θ y then 1 + |N.cutSum gTot y' y| - N.cutSum gTot y' y / 2 else _) = 1
        simp only [hθeq.symm, ite_true, hKg_sym, hKg0]; norm_num
      exact ⟨by rw [hAy]; exact one_pos, by rw [hAy, hAy', hKg0]; ring,
        by rw [hAy, hAy', hKh0, hθeq]; ring⟩
  -- Split A(y, y') evenly across parallel reactions y → y' (unit flux on self-loops)
  let mult : N.ComplexIdx → N.ComplexIdx → ℕ := fun y y' =>
    (Finset.univ.filter (fun r : N.R => N.sourceIdx r = y ∧ N.targetIdx r = y')).card
  let α : N.R → ℝ := fun r =>
    if N.sourceIdx r ≠ N.targetIdx r then
      A (N.sourceIdx r) (N.targetIdx r) / (mult (N.sourceIdx r) (N.targetIdx r) : ℝ)
    else 1
  let β : N.R → ℝ := fun r => α r * θ (N.sourceIdx r)
  have hαpos : ∀ r : N.R, 0 < α r := by
    intro r; simp only [α]
    split_ifs with hne
    · have hadj : N.linkageGraph.Adj (N.sourceIdx r) (N.targetIdx r) :=
        ⟨fun heq => hne (Subtype.ext heq), Or.inl ⟨r, rfl, rfl⟩⟩
      have hcard_pos : 0 < mult (N.sourceIdx r) (N.targetIdx r) :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl, rfl⟩⟩
      exact div_pos (hA_props _ _ hadj).1 (Nat.cast_pos.mpr hcard_pos)
    · exact one_pos
  have hdir_α : ∀ y y' : N.ComplexIdx, N.linkageGraph.Adj y y' → N.directedFlux α y y' = A y y' := by
    intro y y' hadj
    have hyterm := hall_term y
    have hy'term := hall_term y'
    have hsl : N.StronglyLinked y.val y'.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N y y').mpr hadj.reachable) hyterm hy'term
    have hcut : N.CutPair y y' := hreg.cutPair hadj hyterm hsl
    obtain ⟨r₀, hs, ht⟩ := N.exists_reaction_to_terminal_of_cutPair hcut.symm hy'term
    have hcard_pos : 0 < mult y y' :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hs, ht⟩⟩
    have hne : y ≠ y' := hadj.ne
    simp only [directedFlux]
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : N.R => N.sourceIdx r = y ∧ N.targetIdx r = y'),
        α r = A y y' / (mult y y' : ℝ) := by
      intro r hr; rw [Finset.mem_filter] at hr
      simp only [α, hr.2.1, hr.2.2, hne, ne_eq, not_false_eq_true, ite_true]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hdir_β : ∀ y y' : N.ComplexIdx, N.linkageGraph.Adj y y' →
      N.directedFlux β y y' = θ y * A y y' := by
    intro y y' hadj
    have h1 : N.directedFlux β y y' = θ y * N.directedFlux α y y' := by
      simp only [directedFlux, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr; rw [hr.2.1]; ring
    rw [h1, hdir_α y y' hadj]
  -- Since every complex is terminal, terminalCore v = {v} for every v!
  have hcore_sing : ∀ v : N.ComplexIdx, N.terminalCore v = {v} := by
    intro v
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro hu
      by_contra huv
      exact N.not_terminal_of_mem_terminalCore_ne hreg (hall_term v) hu huv (hall_term u)
    · intro huv; rw [huv]; exact N.self_mem_terminalCore hreg (hall_term v)
  have hdα : N.incidenceMap α = gTot := by
    funext v
    have h1 := N.sum_terminalCore_incidenceMap hreg (hall_term v) α
    have h2 := N.sum_terminalCore_confluence hreg (hall_term v) hgTot_conf
    rw [hcore_sing v, Finset.sum_singleton] at h1 h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [terminalNeighbors, Finset.mem_filter] at hw
    rw [hdir_α w v hw.2.1.symm, hdir_α v w hw.2.1]
    linarith [(hA_props v w hw.2.1).2.1]
  have hdβ : N.incidenceMap β = hTot := by
    funext v
    have h1 := N.sum_terminalCore_incidenceMap hreg (hall_term v) β
    have h2 := N.sum_terminalCore_confluence hreg (hall_term v) hhTot_conf
    rw [hcore_sing v, Finset.sum_singleton] at h1 h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [terminalNeighbors, Finset.mem_filter] at hw
    rw [hdir_β w v hw.2.1.symm, hdir_β v w hw.2.1]
    linarith [(hA_props v w hw.2.1).2.2]
  have hlb : ∀ s, ∑ r, α r * N.reactionVector r s = 0 :=
    (N.incidenceMap_mem_deficiencySubspace_iff α).mp (hdα ▸ hgTot_mem)
  have hub : ∀ s, ∑ r, α r * Real.exp (complexPairing (N.reaction r).source μ) *
      N.reactionVector r s = 0 := by
    simpa [β, θ, sourceIdx] using (N.incidenceMap_mem_deficiencySubspace_iff β).mp (hdβ ▸ hhTot_mem)
  exact N.doaFeasible_implies_capacity ⟨⟨μ, α, hμ0, hαpos, hsc, hlb, hub⟩⟩

/-- **Complete Soundness & Necessity of Ellison's Block-Independent ADA** for weakly reversible
regular networks of arbitrary deficiency `k = δ ≥ 1`. -/
theorem adaBlockFeasible_iff_hasMultistationarityCapacity (N : Network S) {k : ℕ}
    (hreg : N.RegularNetwork) (hwr : N.WeaklyReversible)
    (basis : N.DeficiencyBlockBasis k) :
    N.HasMultistationarityCapacity ↔ N.ADABlockFeasible basis :=
  ⟨N.hasMultistationarityCapacity_implies_adaBlockFeasible hreg basis,
   N.adaBlockFeasible_implies_hasMultistationarityCapacity hreg hwr basis⟩

/-! ## 5. Fourier–Motzkin Decidability of Block-Independent ADA -/

section ADADecidability

open RationalFarkas

/-- Encode `⟨y', μ⟩ < ⟨y, μ⟩` (margin 1) in the extended variable space `S ⊕ Fin k`. -/
def extStrictPairRow {k : ℕ} (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (y' y : Complex S) : Ineq (Fintype.card (S ⊕ Fin k)) :=
  encodeRow eSK (fun z => match z with | Sum.inl s => (y' s : ℚ) - (y s : ℚ) | Sum.inr _ => 0) (-1)

/-- Encode `⟨y, μ⟩ = ⟨y', μ⟩` in the extended variable space `S ⊕ Fin k`. -/
def extEqPairRows {k : ℕ} (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (y y' : Complex S) : List (Ineq (Fintype.card (S ⊕ Fin k))) :=
  [encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) - (y' s : ℚ) | Sum.inr _ => 0) 0,
   encodeRow eSK (fun z => match z with | Sum.inl s => (y' s : ℚ) - (y s : ℚ) | Sum.inr _ => 0) 0]

/-- Encode `m a < ⟨y, μ⟩` (`m a − ⟨y, μ⟩ ≤ −1`) in the extended variable space `S ⊕ Fin k`. -/
def extThresholdLtRow {k : ℕ} (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (a : Fin k) (y : Complex S) : Ineq (Fintype.card (S ⊕ Fin k)) :=
  encodeRow eSK (fun z => match z with
    | Sum.inl s => -(y s : ℚ)
    | Sum.inr b => if b = a then 1 else 0) (-1)

/-- Encode `⟨y, μ⟩ < m a` (`⟨y, μ⟩ − m a ≤ −1`) in the extended variable space `S ⊕ Fin k`. -/
def extLtThresholdRow {k : ℕ} (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (y : Complex S) (a : Fin k) : Ineq (Fintype.card (S ⊕ Fin k)) :=
  encodeRow eSK (fun z => match z with
    | Sum.inl s => (y s : ℚ)
    | Sum.inr b => if b = a then -1 else 0) (-1)

/-- Encode `⟨y, μ⟩ = m a` in the extended variable space `S ⊕ Fin k`. -/
def extEqThresholdRows {k : ℕ} (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (y : Complex S) (a : Fin k) : List (Ineq (Fintype.card (S ⊕ Fin k))) :=
  [encodeRow eSK (fun z => match z with
      | Sum.inl s => (y s : ℚ)
      | Sum.inr b => if b = a then -1 else 0) 0,
   encodeRow eSK (fun z => match z with
      | Sum.inl s => -(y s : ℚ)
      | Sum.inr b => if b = a then 1 else 0) 0]

/-- Finite rational linear system encoding `sign μ = τ ∧ ch.imposes basis μ m` over `(μ, m)`
(assuming the discrete shelf consistency `∀ y y' a, ... → ch.shelf a y = ch.shelf a y'`). -/
noncomputable def adaBlockLinearSystem (N : Network S) {k : ℕ}
    (eS : S ≃ Fin (Fintype.card S))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (basis : N.DeficiencyBlockBasis k) (ch : N.ADABlockChoice k) (τ : S → SignType) :
    List (Ineq (Fintype.card (S ⊕ Fin k))) :=
  let signRows : List (Ineq (Fintype.card (S ⊕ Fin k))) :=
    (enumOfEquiv eS).flatMap fun s =>
      match τ s with
      | .pos => [encodeRow eSK (fun z => if z = Sum.inl s then -1 else 0) (-1)]
      | .neg => [encodeRow eSK (fun z => if z = Sum.inl s then 1 else 0) (-1)]
      | .zero =>
        [encodeRow eSK (fun z => if z = Sum.inl s then 1 else 0) 0,
         encodeRow eSK (fun z => if z = Sum.inl s then -1 else 0) 0]
  let pairs := (enumOfEquiv eC).flatMap fun y => (enumOfEquiv eC).map fun y' => (y, y')
  let cutRows : List (Ineq (Fintype.card (S ⊕ Fin k))) :=
    pairs.flatMap fun (y, y') =>
      if N.CutPair y y' ∧ N.IsTerminalSLC y.val ∧ N.StronglyLinked y.val y'.val then
        let activeRows := (List.finRange k).flatMap fun a =>
          if N.cutSum (basis.g a) y y' ≠ 0 then
            let K := N.cutSum (basis.g a) y y'
            match ch.cSign a with
            | .zero =>
              match ch.dSign a with
              | .zero => extEqPairRows eSK y.val y'.val
              | .pos => if 0 < K then [extStrictPairRow eSK y.val y'.val]
                        else [extStrictPairRow eSK y'.val y.val]
              | .neg => if 0 < K then [extStrictPairRow eSK y'.val y.val]
                        else [extStrictPairRow eSK y.val y'.val]
            | .pos =>
              if ch.ratioPos a then
                match ch.shelf a y with
                | .upper =>
                  extThresholdLtRow eSK a y.val ::
                    (if 0 < K then [extStrictPairRow eSK y'.val y.val]
                     else [extStrictPairRow eSK y.val y'.val])
                | .middle =>
                  extEqThresholdRows eSK y.val a ++ extEqThresholdRows eSK y'.val a
                | .lower =>
                  extLtThresholdRow eSK y.val a ::
                    (if 0 < K then [extStrictPairRow eSK y.val y'.val]
                     else [extStrictPairRow eSK y'.val y.val])
              else
                if 0 < K then [extStrictPairRow eSK y'.val y.val]
                else [extStrictPairRow eSK y.val y'.val]
            | .neg =>
              if ch.ratioPos a then
                match ch.shelf a y with
                | .upper =>
                  extThresholdLtRow eSK a y.val ::
                    (if 0 < K then [extStrictPairRow eSK y.val y'.val]
                     else [extStrictPairRow eSK y'.val y.val])
                | .middle =>
                  extEqThresholdRows eSK y.val a ++ extEqThresholdRows eSK y'.val a
                | .lower =>
                  extLtThresholdRow eSK y.val a ::
                    (if 0 < K then [extStrictPairRow eSK y'.val y.val]
                     else [extStrictPairRow eSK y.val y'.val])
              else
                if 0 < K then [extStrictPairRow eSK y.val y'.val]
                else [extStrictPairRow eSK y'.val y.val]
          else []
        let inactiveRows :=
          if ∀ a : Fin k, N.cutSum (basis.g a) y y' = 0 then extEqPairRows eSK y.val y'.val else []
        activeRows ++ inactiveRows
      else []
  signRows ++ cutRows

/-- Discrete shelf-consistency predicate checked before solving `adaBlockLinearSystem`. -/
def ADABlockChoice.shelfConsistent {N : Network S} {k : ℕ}
    (basis : N.DeficiencyBlockBasis k) (ch : N.ADABlockChoice k) : Prop :=
  ∀ y y' : N.ComplexIdx, N.CutPair y y' → N.IsTerminalSLC y.val → N.StronglyLinked y.val y'.val →
    ∀ a : Fin k, N.cutSum (basis.g a) y y' ≠ 0 →
      ch.cSign a ≠ 0 → ch.ratioPos a = true → ch.shelf a y = ch.shelf a y'

/-- Finiteness of `ADABlockChoice N k`. -/
noncomputable instance fintypeADABlockChoice (N : Network S) (k : ℕ) :
    Fintype (N.ADABlockChoice k) := by
  haveI : Fintype SignType :=
    { elems := {SignType.neg, SignType.zero, SignType.pos}
      complete := fun x => by cases x <;> simp }
  haveI : Fintype Shelf :=
    { elems := {Shelf.lower, Shelf.middle, Shelf.upper}
      complete := fun x => by cases x <;> simp }
  let embed : N.ADABlockChoice k ↪
      (Fin k → SignType) × (Fin k → SignType) × (Fin k → Bool) × (Fin k → N.ComplexIdx → Shelf) :=
    ⟨fun ch => (ch.cSign, ch.dSign, ch.ratioPos, ch.shelf), fun c₁ c₂ h => by
      cases c₁; cases c₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl⟩
  exact Fintype.ofInjective embed embed.injective

omit [DecidableEq S] in
private lemma lhsℝ_extRow {k : ℕ}
    (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (f : S → ℚ) (g : Fin k → ℚ) (b : ℚ)
    (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ) :
    (encodeRow eSK (fun z => match z with | Sum.inl s => f s | Sum.inr a => g a) b).lhsℝ x =
      (∑ s : S, (f s : ℝ) * x (eSK (Sum.inl s))) +
      (∑ a : Fin k, (g a : ℝ) * x (eSK (Sum.inr a))) := by
  rw [lhsℝ_encodeRow, Fintype.sum_sum_type]

/-- **Equivalence between `adaBlockLinearSystem` feasibility and real `(μ, m)` solvability**
for a shelf-consistent block choice `ch`. -/
theorem feasible_adaBlockLinearSystem_iff (N : Network S) {k : ℕ}
    (eS : S ≃ Fin (Fintype.card S))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (basis : N.DeficiencyBlockBasis k) (ch : N.ADABlockChoice k) (τ : S → SignType)
    (hcons : ch.shelfConsistent basis) :
    Feasible (N.adaBlockLinearSystem eS eC eSK basis ch τ) ↔
      ∃ (μ : S → ℝ) (m : Fin k → ℝ),
        (∀ s : S, SignType.sign (μ s) = τ s) ∧ ch.imposes basis μ m := by
  rw [← feasibleℝ_iff_feasible]
  -- Helper evaluation lemmas for all 5 row constructors
  have heval_strict : ∀ (y' y : Complex S) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (extStrictPairRow eSK y' y).lhsℝ x =
        complexPairing y' (fun s => x (eSK (Sum.inl s))) -
          complexPairing y (fun s => x (eSK (Sum.inl s))) := by
    intro y' y x
    rw [extStrictPairRow, lhsℝ_extRow]
    simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Rat.cast_sub,
      Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, complexPairing]
  have heval_eq1 : ∀ (y y' : Complex S) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) - (y' s : ℚ) | Sum.inr _ => 0) 0).lhsℝ x =
        complexPairing y (fun s => x (eSK (Sum.inl s))) -
          complexPairing y' (fun s => x (eSK (Sum.inl s))) := by
    intro y y' x; rw [lhsℝ_extRow]
    simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Rat.cast_sub,
      Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, complexPairing]
  have heval_thLt : ∀ (a : Fin k) (y : Complex S) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (extThresholdLtRow eSK a y).lhsℝ x =
        x (eSK (Sum.inr a)) - complexPairing y (fun s => x (eSK (Sum.inl s))) := by
    intro a y x; rw [extThresholdLtRow, lhsℝ_extRow]
    have h1 : ∑ s : S, ((-(y s : ℚ) : ℚ) : ℝ) * x (eSK (Sum.inl s)) =
        - complexPairing y (fun s => x (eSK (Sum.inl s))) := by
      simp only [complexPairing, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [Rat.cast_neg, Rat.cast_natCast, neg_mul]
    rw [h1, Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have heval_ltTh : ∀ (y : Complex S) (a : Fin k) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (extLtThresholdRow eSK y a).lhsℝ x =
        complexPairing y (fun s => x (eSK (Sum.inl s))) - x (eSK (Sum.inr a)) := by
    intro y a x; rw [extLtThresholdRow, lhsℝ_extRow]
    have h1 : ∑ s : S, ((y s : ℚ) : ℝ) * x (eSK (Sum.inl s)) =
        complexPairing y (fun s => x (eSK (Sum.inl s))) := by
      simp only [complexPairing, Rat.cast_natCast]
    rw [h1, Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have heval_eqTh1 : ∀ (y : Complex S) (a : Fin k) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (encodeRow eSK (fun z => match z with
          | Sum.inl s => (y s : ℚ)
          | Sum.inr b => if b = a then -1 else 0) 0).lhsℝ x =
        complexPairing y (fun s => x (eSK (Sum.inl s))) - x (eSK (Sum.inr a)) := by
    intro y a x; exact heval_ltTh y a x
  have heval_eqTh2 : ∀ (y : Complex S) (a : Fin k) (x : Fin (Fintype.card (S ⊕ Fin k)) → ℝ),
      (encodeRow eSK (fun z => match z with
          | Sum.inl s => -(y s : ℚ)
          | Sum.inr b => if b = a then 1 else 0) 0).lhsℝ x =
        x (eSK (Sum.inr a)) - complexPairing y (fun s => x (eSK (Sum.inl s))) := by
    intro y a x; exact heval_thLt a y x
  constructor
  · rintro ⟨x, hx⟩
    let μ : S → ℝ := fun s => x (eSK (Sum.inl s))
    let m : Fin k → ℝ := fun a => x (eSK (Sum.inr a))
    have hpair_mem : ∀ y y' : N.ComplexIdx,
        (y, y') ∈ (enumOfEquiv eC).flatMap (fun y => (enumOfEquiv eC).map (fun y' => (y, y'))) := by
      intro y y'; rw [List.mem_flatMap]
      exact ⟨y, mem_enumOfEquiv eC y, List.mem_map.mpr ⟨y', mem_enumOfEquiv eC y', rfl⟩⟩
    have hstrict : ∀ {y' y : Complex S},
        extStrictPairRow eSK y' y ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ →
        complexPairing y' μ < complexPairing y μ := by
      intro y' y hm
      have hsat := hx _ hm
      rw [Ineq.holdsℝ, heval_strict] at hsat
      simp only [extStrictPairRow, encodeRow, Rat.cast_neg, Rat.cast_one] at hsat
      change complexPairing y' μ - complexPairing y μ ≤ -1 at hsat; linarith
    have heqpair : ∀ {y y' : Complex S},
        (∀ I ∈ extEqPairRows eSK y y', I ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ) →
        complexPairing y μ = complexPairing y' μ := by
      intro y y' hm
      have h1 := hx _ (hm (encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) - (y' s : ℚ) | Sum.inr _ => 0) 0) (by simp [extEqPairRows]))
      have h2 := hx _ (hm (encodeRow eSK (fun z => match z with | Sum.inl s => (y' s : ℚ) - (y s : ℚ) | Sum.inr _ => 0) 0) (by simp [extEqPairRows]))
      rw [Ineq.holdsℝ, heval_eq1] at h1 h2
      simp only [encodeRow, Rat.cast_zero] at h1 h2
      change complexPairing y μ - complexPairing y' μ ≤ 0 at h1
      change complexPairing y' μ - complexPairing y μ ≤ 0 at h2; linarith
    have hthLt : ∀ {a : Fin k} {y : Complex S},
        extThresholdLtRow eSK a y ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ →
        m a < complexPairing y μ := by
      intro a y hm
      have hsat := hx _ hm
      rw [Ineq.holdsℝ, heval_thLt] at hsat
      simp only [extThresholdLtRow, encodeRow, Rat.cast_neg, Rat.cast_one] at hsat
      change m a - complexPairing y μ ≤ -1 at hsat; linarith
    have hltTh : ∀ {y : Complex S} {a : Fin k},
        extLtThresholdRow eSK y a ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ →
        complexPairing y μ < m a := by
      intro y a hm
      have hsat := hx _ hm
      rw [Ineq.holdsℝ, heval_ltTh] at hsat
      simp only [extLtThresholdRow, encodeRow, Rat.cast_neg, Rat.cast_one] at hsat
      change complexPairing y μ - m a ≤ -1 at hsat; linarith
    have heqTh : ∀ {y : Complex S} {a : Fin k},
        (∀ I ∈ extEqThresholdRows eSK y a, I ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ) →
        complexPairing y μ = m a := by
      intro y a hm
      have h1 := hx _ (hm (encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) | Sum.inr b => if b = a then -1 else 0) 0) (by simp [extEqThresholdRows]))
      have h2 := hx _ (hm (encodeRow eSK (fun z => match z with | Sum.inl s => -(y s : ℚ) | Sum.inr b => if b = a then 1 else 0) 0) (by simp [extEqThresholdRows]))
      rw [Ineq.holdsℝ, heval_eqTh1] at h1
      rw [Ineq.holdsℝ, heval_eqTh2] at h2
      simp only [encodeRow, Rat.cast_zero] at h1 h2
      change complexPairing y μ - m a ≤ 0 at h1
      change m a - complexPairing y μ ≤ 0 at h2; linarith
    refine ⟨μ, m, ?_, ?_⟩
    · intro s
      have hs_mem : s ∈ enumOfEquiv eS := mem_enumOfEquiv eS s
      cases hτ : τ s with
      | pos =>
        have hI : encodeRow eSK (fun z => if z = Sum.inl s then -1 else 0) (-1) ∈
            N.adaBlockLinearSystem eS eC eSK basis ch τ := by
          unfold adaBlockLinearSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hsat := hx _ hI
        rw [Ineq.holdsℝ, lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)] at hsat
        · simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_one_mul, encodeRow] at hsat
          exact sign_pos (by change -μ s ≤ -1 at hsat; linarith)
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      | neg =>
        have hI : encodeRow eSK (fun z => if z = Sum.inl s then 1 else 0) (-1) ∈
            N.adaBlockLinearSystem eS eC eSK basis ch τ := by
          unfold adaBlockLinearSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hsat := hx _ hI
        rw [Ineq.holdsℝ, lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)] at hsat
        · simp only [ite_true, Rat.cast_one, one_mul, encodeRow, Rat.cast_neg] at hsat
          exact sign_neg (by change μ s ≤ -1 at hsat; linarith)
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      | zero =>
        have hI1 : encodeRow eSK (fun z => if z = Sum.inl s then 1 else 0) 0 ∈
            N.adaBlockLinearSystem eS eC eSK basis ch τ := by
          unfold adaBlockLinearSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hI2 : encodeRow eSK (fun z => if z = Sum.inl s then -1 else 0) 0 ∈
            N.adaBlockLinearSystem eS eC eSK basis ch τ := by
          unfold adaBlockLinearSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have h1 := hx _ hI1; have h2 := hx _ hI2
        rw [Ineq.holdsℝ, lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)] at h1 h2
        · simp only [ite_true, Rat.cast_one, one_mul, encodeRow, Rat.cast_zero] at h1
          simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_one_mul, encodeRow, Rat.cast_zero] at h2
          have h0 : μ s = 0 := by change μ s ≤ 0 at h1; change -μ s ≤ 0 at h2; linarith
          rw [h0, sign_zero]; rfl
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro y y' hcut hyterm hsl
      have hcut_mem : ∀ I, (I ∈ (List.finRange k).flatMap (fun a =>
          if N.cutSum (basis.g a) y y' ≠ 0 then
            let K := N.cutSum (basis.g a) y y'
            match ch.cSign a with
            | .zero =>
              match ch.dSign a with
              | .zero => extEqPairRows eSK y.val y'.val
              | .pos => if 0 < K then [extStrictPairRow eSK y.val y'.val]
                        else [extStrictPairRow eSK y'.val y.val]
              | .neg => if 0 < K then [extStrictPairRow eSK y'.val y.val]
                        else [extStrictPairRow eSK y.val y'.val]
            | .pos =>
              if ch.ratioPos a then
                match ch.shelf a y with
                | .upper =>
                  extThresholdLtRow eSK a y.val ::
                    (if 0 < K then [extStrictPairRow eSK y'.val y.val]
                     else [extStrictPairRow eSK y.val y'.val])
                | .middle =>
                  extEqThresholdRows eSK y.val a ++ extEqThresholdRows eSK y'.val a
                | .lower =>
                  extLtThresholdRow eSK y.val a ::
                    (if 0 < K then [extStrictPairRow eSK y.val y'.val]
                     else [extStrictPairRow eSK y'.val y.val])
              else
                if 0 < K then [extStrictPairRow eSK y'.val y.val]
                else [extStrictPairRow eSK y.val y'.val]
            | .neg =>
              if ch.ratioPos a then
                match ch.shelf a y with
                | .upper =>
                  extThresholdLtRow eSK a y.val ::
                    (if 0 < K then [extStrictPairRow eSK y.val y'.val]
                     else [extStrictPairRow eSK y'.val y.val])
                | .middle =>
                  extEqThresholdRows eSK y.val a ++ extEqThresholdRows eSK y'.val a
                | .lower =>
                  extLtThresholdRow eSK y.val a ::
                    (if 0 < K then [extStrictPairRow eSK y'.val y.val]
                     else [extStrictPairRow eSK y.val y'.val])
              else
                if 0 < K then [extStrictPairRow eSK y.val y'.val]
                else [extStrictPairRow eSK y'.val y.val]
          else []) ∨ I ∈ (if ∀ a : Fin k, N.cutSum (basis.g a) y y' = 0 then
            extEqPairRows eSK y.val y'.val else [])) →
          I ∈ N.adaBlockLinearSystem eS eC eSK basis ch τ := by
        intro I hI
        unfold adaBlockLinearSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        refine ⟨(y, y'), hpair_mem y y', ?_⟩
        simp only [hcut, hyterm, hsl, and_self, ite_true, List.mem_append]
        exact hI
      constructor
      · intro a hKa
        have ha_in : a ∈ List.finRange k := List.mem_finRange a
        cases hcs : ch.cSign a with
        | zero =>
          cases hds : ch.dSign a with
          | zero =>
            apply heqpair; intro I hI
            exact hcut_mem I (Or.inl (List.mem_flatMap.mpr ⟨a, ha_in, by simp [hKa, hcs, hds, hI]⟩))
          | pos =>
            refine ⟨fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hds, hKp]⟩))),
              fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hds, not_lt.mpr hKn.le]⟩)))⟩
          | neg =>
            refine ⟨fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hds, hKp]⟩))),
              fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hds, not_lt.mpr hKn.le]⟩)))⟩
        | pos =>
          cases hrp : ch.ratioPos a with
          | true =>
            simp only [ite_true]
            refine ⟨hcons y y' hcut hyterm hsl a hKa (by simp [hcs]) hrp, ?_, ?_, ?_⟩
            · intro hsy
              refine ⟨hthLt (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy]⟩))),
                fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hKp]⟩))),
                fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, not_lt.mpr hKn.le]⟩)))⟩
            · intro hsy
              refine ⟨heqTh fun I hI => hcut_mem I (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hI]⟩)),
                heqTh fun I hI => hcut_mem I (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hI]⟩))⟩
            · intro hsy
              refine ⟨hltTh (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy]⟩))),
                fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hKp]⟩))),
                fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, not_lt.mpr hKn.le]⟩)))⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hrp, hKp]⟩))),
              fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hrp, not_lt.mpr hKn.le]⟩)))⟩
        | neg =>
          cases hrp : ch.ratioPos a with
          | true =>
            simp only [ite_true]
            refine ⟨hcons y y' hcut hyterm hsl a hKa (by simp [hcs]) hrp, ?_, ?_, ?_⟩
            · intro hsy
              refine ⟨hthLt (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy]⟩))),
                fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hKp]⟩))),
                fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, not_lt.mpr hKn.le]⟩)))⟩
            · intro hsy
              refine ⟨heqTh fun I hI => hcut_mem I (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hI]⟩)),
                heqTh fun I hI => hcut_mem I (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hI]⟩))⟩
            · intro hsy
              refine ⟨hltTh (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy]⟩))),
                fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, hKp]⟩))),
                fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                  ⟨a, ha_in, by simp [hKa, hcs, hrp, hsy, not_lt.mpr hKn.le]⟩)))⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun hKp => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hrp, hKp]⟩))),
              fun hKn => hstrict (hcut_mem _ (Or.inl (List.mem_flatMap.mpr
                ⟨a, ha_in, by simp [hKa, hcs, hrp, not_lt.mpr hKn.le]⟩)))⟩
      · intro hall0
        apply heqpair; intro I hI
        exact hcut_mem I (Or.inr (by simp [hall0, hI]))
  · rintro ⟨μ, m, hμsign, himp⟩
    let x₀ : Fin (Fintype.card (S ⊕ Fin k)) → ℝ := fun i =>
      match eSK.symm i with | Sum.inl s => μ s | Sum.inr a => m a
    have hx₀_inl : (fun s => x₀ (eSK (Sum.inl s))) = μ := by
      funext s; simp [x₀]
    have hx₀_inr : ∀ a : Fin k, x₀ (eSK (Sum.inr a)) = m a := fun a => by simp [x₀]
    let sys := N.adaBlockLinearSystem eS eC eSK basis ch τ
    let strictRows := sys.filter (fun I => I.bound = -1)
    have hx₀_row : ∀ I ∈ sys, (I.bound = -1 → I.lhsℝ x₀ < 0) ∧ (I.bound ≠ -1 → I.bound = 0 ∧ I.lhsℝ x₀ = 0) := by
      intro I hImem
      have hstrict_lhs : ∀ y' y, (extStrictPairRow eSK y' y).lhsℝ x₀ =
          complexPairing y' μ - complexPairing y μ := fun y' y => by
        rw [heval_strict, hx₀_inl]
      have heq_lhs : ∀ y y',
          (encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) - (y' s : ℚ) | Sum.inr _ => 0) 0).lhsℝ x₀ =
            complexPairing y μ - complexPairing y' μ := fun y y' => by
        rw [heval_eq1, hx₀_inl]
      have hthLt_lhs : ∀ a y, (extThresholdLtRow eSK a y).lhsℝ x₀ = m a - complexPairing y μ :=
        fun a y => by rw [heval_thLt, hx₀_inl, hx₀_inr]
      have hltTh_lhs : ∀ y a, (extLtThresholdRow eSK y a).lhsℝ x₀ = complexPairing y μ - m a :=
        fun y a => by rw [heval_ltTh, hx₀_inl, hx₀_inr]
      have heqTh1_lhs : ∀ y a,
          (encodeRow eSK (fun z => match z with | Sum.inl s => (y s : ℚ) | Sum.inr b => if b = a then -1 else 0) 0).lhsℝ x₀ =
            complexPairing y μ - m a := fun y a => by rw [heval_eqTh1, hx₀_inl, hx₀_inr]
      have heqTh2_lhs : ∀ y a,
          (encodeRow eSK (fun z => match z with | Sum.inl s => -(y s : ℚ) | Sum.inr b => if b = a then 1 else 0) 0).lhsℝ x₀ =
            m a - complexPairing y μ := fun y a => by rw [heval_eqTh2, hx₀_inl, hx₀_inr]
      have hpair_eq_ok : ∀ y y', complexPairing y μ = complexPairing y' μ →
          ∀ J ∈ extEqPairRows eSK y y',
            (J.bound = -1 → J.lhsℝ x₀ < 0) ∧ (J.bound ≠ -1 → J.bound = 0 ∧ J.lhsℝ x₀ = 0) := by
        intro y y' heq J hJ
        simp only [extEqPairRows, List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl
        · exact ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, by rw [heq_lhs, heq, sub_self]⟩⟩
        · exact ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, by rw [heq_lhs, heq, sub_self]⟩⟩
      have hth_eq_ok : ∀ y a, complexPairing y μ = m a →
          ∀ J ∈ extEqThresholdRows eSK y a,
            (J.bound = -1 → J.lhsℝ x₀ < 0) ∧ (J.bound ≠ -1 → J.bound = 0 ∧ J.lhsℝ x₀ = 0) := by
        intro y a heq J hJ
        simp only [extEqThresholdRows, List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl
        · exact ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, by rw [heqTh1_lhs, heq, sub_self]⟩⟩
        · exact ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, by rw [heqTh2_lhs, heq, sub_self]⟩⟩
      have hstrict_ok : ∀ y' y, complexPairing y' μ < complexPairing y μ →
          ((extStrictPairRow eSK y' y).bound = -1 → (extStrictPairRow eSK y' y).lhsℝ x₀ < 0) ∧
          ((extStrictPairRow eSK y' y).bound ≠ -1 →
            (extStrictPairRow eSK y' y).bound = 0 ∧ (extStrictPairRow eSK y' y).lhsℝ x₀ = 0) := by
        intro y' y hlt
        exact ⟨fun _ => by rw [hstrict_lhs]; linarith, fun hne => absurd rfl hne⟩
      unfold sys adaBlockLinearSystem at hImem
      rw [List.mem_append] at hImem
      rcases hImem with hsign | hcut
      · rw [List.mem_flatMap] at hsign
        obtain ⟨s, _, hIs⟩ := hsign
        cases hτ : τ s with
        | pos =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs
          refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          rw [lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)]
          · simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_one_mul, x₀, Equiv.symm_apply_apply]
            linarith [sign_eq_one_iff.mp (hμsign s ▸ hτ)]
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        | neg =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs
          refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          rw [lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)]
          · simp only [ite_true, Rat.cast_one, one_mul, x₀, Equiv.symm_apply_apply]
            exact sign_eq_neg_one_iff.mp (hμsign s ▸ hτ)
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        | zero =>
          have hμ0 : μ s = 0 := sign_eq_zero_iff.mp (hμsign s ▸ hτ)
          simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hIs
          rcases hIs with rfl | rfl
          · refine ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, ?_⟩⟩
            rw [lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)]
            · simp [x₀, hμ0]
            · intro z _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine ⟨fun hb => by simp [encodeRow] at hb, fun _ => ⟨rfl, ?_⟩⟩
            rw [lhsℝ_encodeRow, Finset.sum_eq_single (Sum.inl s)]
            · simp [x₀, hμ0]
            · intro z _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
      · rw [List.mem_flatMap] at hcut
        obtain ⟨⟨y, y'⟩, _, hIy⟩ := hcut
        dsimp only at hIy
        by_cases hcond : N.CutPair y y' ∧ N.IsTerminalSLC y.val ∧ N.StronglyLinked y.val y'.val
        · simp only [hcond, and_self, ite_true] at hIy
          obtain ⟨hcutp, hyterm, hsl⟩ := hcond
          have hrule := himp y y' hcutp hyterm hsl
          rw [List.mem_append] at hIy
          rcases hIy with hact | hinact
          · rw [List.mem_flatMap] at hact
            obtain ⟨a, _, hIa⟩ := hact
            by_cases hKa : N.cutSum (basis.g a) y y' ≠ 0
            · simp only [hKa, ne_eq, not_false_eq_true, ite_true] at hIa
              have ha := hrule.1 a hKa
              cases hcs : ch.cSign a with
              | zero =>
                rw [hcs] at ha hIa
                cases hds : ch.dSign a with
                | zero => rw [hds] at ha hIa; exact hpair_eq_ok _ _ ha I hIa
                | pos =>
                  rw [hds] at ha hIa
                  by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                  · simp only [hKp, ite_true, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.1 hKp)
                  · simp only [hKp, ite_false, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.2 (lt_of_le_of_ne (not_lt.mp hKp) hKa))
                | neg =>
                  rw [hds] at ha hIa
                  by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                  · simp only [hKp, ite_true, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.1 hKp)
                  · simp only [hKp, ite_false, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.2 (lt_of_le_of_ne (not_lt.mp hKp) hKa))
              | pos =>
                rw [hcs] at ha hIa
                cases hrp : ch.ratioPos a with
                | true =>
                  simp only [hrp, ite_true] at ha hIa
                  cases hsy : ch.shelf a y with
                  | upper =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hgt, hlt⟩ := ha.2.1 hsy
                    rcases List.mem_cons.mp hIa with rfl | htail
                    · exact ⟨fun _ => by rw [hthLt_lhs]; linarith, fun hne => absurd rfl hne⟩
                    · by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                      · simp only [hKp, ite_true, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hgt hKp)
                      · simp only [hKp, ite_false, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hlt (lt_of_le_of_ne (not_lt.mp hKp) hKa))
                  | middle =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hmy'⟩ := ha.2.2.1 hsy
                    rw [List.mem_append] at hIa
                    rcases hIa with h1 | h2
                    · exact hth_eq_ok _ _ hmy I h1
                    · exact hth_eq_ok _ _ hmy' I h2
                  | lower =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hlt, hgt⟩ := ha.2.2.2 hsy
                    rcases List.mem_cons.mp hIa with rfl | htail
                    · exact ⟨fun _ => by rw [hltTh_lhs]; linarith, fun hne => absurd rfl hne⟩
                    · by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                      · simp only [hKp, ite_true, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hlt hKp)
                      · simp only [hKp, ite_false, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hgt (lt_of_le_of_ne (not_lt.mp hKp) hKa))
                | false =>
                  simp only [hrp, Bool.false_eq_true, ite_false] at ha hIa
                  by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                  · simp only [hKp, ite_true, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.1 hKp)
                  · simp only [hKp, ite_false, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.2 (lt_of_le_of_ne (not_lt.mp hKp) hKa))
              | neg =>
                rw [hcs] at ha hIa
                cases hrp : ch.ratioPos a with
                | true =>
                  simp only [hrp, ite_true] at ha hIa
                  cases hsy : ch.shelf a y with
                  | upper =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hlt, hgt⟩ := ha.2.1 hsy
                    rcases List.mem_cons.mp hIa with rfl | htail
                    · exact ⟨fun _ => by rw [hthLt_lhs]; linarith, fun hne => absurd rfl hne⟩
                    · by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                      · simp only [hKp, ite_true, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hlt hKp)
                      · simp only [hKp, ite_false, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hgt (lt_of_le_of_ne (not_lt.mp hKp) hKa))
                  | middle =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hmy'⟩ := ha.2.2.1 hsy
                    rw [List.mem_append] at hIa
                    rcases hIa with h1 | h2
                    · exact hth_eq_ok _ _ hmy I h1
                    · exact hth_eq_ok _ _ hmy' I h2
                  | lower =>
                    rw [hsy] at hIa
                    obtain ⟨hmy, hgt, hlt⟩ := ha.2.2.2 hsy
                    rcases List.mem_cons.mp hIa with rfl | htail
                    · exact ⟨fun _ => by rw [hltTh_lhs]; linarith, fun hne => absurd rfl hne⟩
                    · by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                      · simp only [hKp, ite_true, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hgt hKp)
                      · simp only [hKp, ite_false, List.mem_singleton] at htail; subst htail
                        exact hstrict_ok _ _ (hlt (lt_of_le_of_ne (not_lt.mp hKp) hKa))
                | false =>
                  simp only [hrp, Bool.false_eq_true, ite_false] at ha hIa
                  by_cases hKp : 0 < N.cutSum (basis.g a) y y'
                  · simp only [hKp, ite_true, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.1 hKp)
                  · simp only [hKp, ite_false, List.mem_singleton] at hIa; subst hIa
                    exact hstrict_ok _ _ (ha.2 (lt_of_le_of_ne (not_lt.mp hKp) hKa))
            · simp [hKa] at hIa
          · by_cases hall0 : ∀ a : Fin k, N.cutSum (basis.g a) y y' = 0
            · simp only [hall0, implies_true, ite_true] at hinact
              exact hpair_eq_ok _ _ (hrule.2 hall0) I hinact
            · simp [hall0] at hinact
        · simp only [hcond, ite_false] at hIy
          exact False.elim ((List.mem_nil_iff I).mp hIy)
    -- Rescale x₀ by C so every strict row achieves unit margin
    have hx₀_neg : ∀ I ∈ strictRows, I.lhsℝ x₀ < 0 := fun I hI => by
      rw [List.mem_filter] at hI
      exact (hx₀_row I hI.1).1 (by simpa using hI.2)
    let C : ℝ := 1 + (strictRows.map (fun I => (- I.lhsℝ x₀)⁻¹)).sum
    have hsum_nn : ∀ l : List (Ineq (Fintype.card (S ⊕ Fin k))),
        (∀ I ∈ l, I.lhsℝ x₀ < 0) → 0 ≤ (l.map (fun I => (- I.lhsℝ x₀)⁻¹)).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (inv_nonneg.mpr (by linarith [hl a List.mem_cons_self]))
          (ih fun b hb => hl b (List.mem_cons_of_mem a hb))
    have hmem_le : ∀ (l : List (Ineq (Fintype.card (S ⊕ Fin k)))) (I : Ineq _),
        (∀ J ∈ l, J.lhsℝ x₀ < 0) → I ∈ l →
        (- I.lhsℝ x₀)⁻¹ ≤ (l.map (fun J => (- J.lhsℝ x₀)⁻¹)).sum := by
      intro l I hl hI; induction l with
      | nil => simp at hI
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hI with rfl | hIas
        · linarith [hsum_nn as (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
        · have ha : 0 ≤ (- a.lhsℝ x₀)⁻¹ := inv_nonneg.mpr (by linarith [hl a List.mem_cons_self])
          linarith [ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hIas]
    refine ⟨fun i => C * x₀ i, ?_⟩
    intro I hImem
    have hlhs_scale : I.lhsℝ (fun i => C * x₀ i) = C * I.lhsℝ x₀ := by
      simp only [Ineq.lhsℝ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Ineq.holdsℝ, hlhs_scale]
    by_cases hb : I.bound = -1
    · have hIstrict : I ∈ strictRows := List.mem_filter.mpr ⟨hImem, by simp [hb]⟩
      have hpos : 0 < - I.lhsℝ x₀ := by linarith [hx₀_neg I hIstrict]
      have hle : (- I.lhsℝ x₀)⁻¹ ≤ C := by
        dsimp [C]; linarith [hmem_le strictRows I hx₀_neg hIstrict]
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      rw [hb]; simp only [Rat.cast_neg, Rat.cast_one]; linarith
    · obtain ⟨hb0, hlhs0⟩ := (hx₀_row I hImem).2 hb
      rw [hb0, hlhs0, mul_zero, Rat.cast_zero]

/-- **Finite Fourier–Motzkin reduction of `ADABlockFeasible`.** -/
theorem adaBlockFeasible_iff_finite_farkas (N : Network S) {k : ℕ}
    (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (basis : N.DeficiencyBlockBasis k) :
    N.ADABlockFeasible basis ↔
      ∃ (ch : N.ADABlockChoice k) (τ : S → SignType),
        ch.shelfConsistent basis ∧ τ ≠ 0 ∧
        Feasible (N.stoichSignSystem eS eR τ) ∧
        Feasible (N.adaBlockLinearSystem eS eC eSK basis ch τ) := by
  constructor
  · rintro ⟨ch, μ, m, hμ0, hsc, himp⟩
    have hcons : ch.shelfConsistent basis := by
      intro y y' hcut hyterm hsl a hKa hc0 hrp
      have ha := (himp y y' hcut hyterm hsl).1 a hKa
      cases hcs : ch.cSign a with
      | zero => exact absurd hcs hc0
      | pos => rw [hcs] at ha; simp only [hrp, ite_true] at ha; exact ha.1
      | neg => rw [hcs] at ha; simp only [hrp, ite_true] at ha; exact ha.1
    obtain ⟨σ, hσmem, _, hsign⟩ := (N.signCompatibleWithStoich_iff μ hμ0).mp hsc
    let τ : S → SignType := fun s => SignType.sign (μ s)
    have hτ0 : τ ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hμ0
      exact hs (sign_eq_zero_iff.mp (congrFun h0 s))
    refine ⟨ch, τ, hcons, hτ0,
      (N.feasible_stoichSignSystem_iff eS eR τ).mpr ⟨σ, hσmem, hsign⟩,
      (N.feasible_adaBlockLinearSystem_iff eS eC eSK basis ch τ hcons).mpr ⟨μ, m, fun _ => rfl, himp⟩⟩
  · rintro ⟨ch, τ, hcons, hτ0, hstoich, hada⟩
    obtain ⟨σ, hσmem, hσsign⟩ := (N.feasible_stoichSignSystem_iff eS eR τ).mp hstoich
    obtain ⟨μ, m, hμsign, himp⟩ :=
      (N.feasible_adaBlockLinearSystem_iff eS eC eSK basis ch τ hcons).mp hada
    have hμ0 : μ ≠ 0 := by
      intro h0; apply hτ0; funext s; rw [← hμsign s, h0, Pi.zero_apply, sign_zero]; rfl
    have hsc : N.SignCompatibleWithStoich μ :=
      ⟨σ, hσmem, sameSign_of_sign_eq (fun s => (hσsign s).trans (hμsign s).symm)⟩
    exact ⟨ch, μ, m, hμ0, hsc, himp⟩

/-- **Decidability of multistationarity capacity on Ellison's block-independent regular class**
via Fourier–Motzkin elimination over `(μ, m)`. -/
noncomputable def decidableHasMultistationarityCapacity_of_adaBlockBasis (N : Network S) {k : ℕ}
    (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (eSK : S ⊕ Fin k ≃ Fin (Fintype.card (S ⊕ Fin k)))
    (hreg : N.RegularNetwork) (hwr : N.WeaklyReversible)
    (basis : N.DeficiencyBlockBasis k) :
    Decidable N.HasMultistationarityCapacity := by
  haveI : Fintype SignType :=
    { elems := {SignType.neg, SignType.zero, SignType.pos}
      complete := fun x => by cases x <;> simp }
  exact decidable_of_iff _
    ((N.adaBlockFeasible_iff_hasMultistationarityCapacity hreg hwr basis).trans
      (N.adaBlockFeasible_iff_finite_farkas eS eR eC eSK basis)).symm

end ADADecidability

/-! ## 6. Concrete verified `δ = 2` ADA example: `0 ⇄ A, 2A ⇄ 3A, B ⇄ 2B, 3B ⇄ 4B` -/

namespace ADADeficiencyTwoExample

/-- Two species `{A, B}`. -/
inductive Species | A | B deriving DecidableEq, Repr

instance : Fintype Species where
  elems := {Species.A, Species.B}
  complete := fun s => by cases s <;> simp

/-- Eight complexes: `0, A, 2A, 3A, B, 2B, 3B, 4B`. -/
def cA0 : Complex Species := fun _ => 0
def cA1 : Complex Species := fun s => match s with | .A => 1 | .B => 0
def cA2 : Complex Species := fun s => match s with | .A => 2 | .B => 0
def cA3 : Complex Species := fun s => match s with | .A => 3 | .B => 0
def cB1 : Complex Species := fun s => match s with | .A => 0 | .B => 1
def cB2 : Complex Species := fun s => match s with | .A => 0 | .B => 2
def cB3 : Complex Species := fun s => match s with | .A => 0 | .B => 3
def cB4 : Complex Species := fun s => match s with | .A => 0 | .B => 4

/-- Eight reactions forming four reversible pairs. -/
inductive Rxn | a01 | a10 | a23 | a32 | b12 | b21 | b34 | b43 deriving DecidableEq, Repr

instance : Fintype Rxn where
  elems := {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43}
  complete := fun r => by cases r <;> simp

def reaction : Rxn → Reaction Species
  | .a01 => { source := cA0, target := cA1 }
  | .a10 => { source := cA1, target := cA0 }
  | .a23 => { source := cA2, target := cA3 }
  | .a32 => { source := cA3, target := cA2 }
  | .b12 => { source := cB1, target := cB2 }
  | .b21 => { source := cB2, target := cB1 }
  | .b34 => { source := cB3, target := cB4 }
  | .b43 => { source := cB4, target := cB3 }

/-- The deficiency-two regular network `0 ⇄ A, 2A ⇄ 3A, B ⇄ 2B, 3B ⇄ 4B`. -/
abbrev N : Network Species :=
  { R := Rxn, decEqR := inferInstance, fintypeR := inferInstance, reaction := reaction }

def idxA0 : N.ComplexIdx := ⟨cA0, N.source_mem_complexes Rxn.a01⟩
def idxA1 : N.ComplexIdx := ⟨cA1, N.target_mem_complexes Rxn.a01⟩
def idxA2 : N.ComplexIdx := ⟨cA2, N.source_mem_complexes Rxn.a23⟩
def idxA3 : N.ComplexIdx := ⟨cA3, N.target_mem_complexes Rxn.a23⟩
def idxB1 : N.ComplexIdx := ⟨cB1, N.source_mem_complexes Rxn.b12⟩
def idxB2 : N.ComplexIdx := ⟨cB2, N.target_mem_complexes Rxn.b12⟩
def idxB3 : N.ComplexIdx := ⟨cB3, N.source_mem_complexes Rxn.b34⟩
def idxB4 : N.ComplexIdx := ⟨cB4, N.target_mem_complexes Rxn.b34⟩

/-- Coordinate tag distinguishing the 8 complexes without case-explosion. -/
def tag (c : Complex Species) : ℕ × ℕ := (c Species.A, c Species.B)

lemma ne_of_tag_ne {x y : N.ComplexIdx} (h : tag x.val ≠ tag y.val) : x ≠ y :=
  fun heq => h (congrArg (fun z : N.ComplexIdx => tag z.val) heq)

lemma complex_cases (c : N.ComplexIdx) :
    c = idxA0 ∨ c = idxA1 ∨ c = idxA2 ∨ c = idxA3 ∨
    c = idxB1 ∨ c = idxB2 ∨ c = idxB3 ∨ c = idxB4 := by
  have hc := c.property
  simp only [Network.complexes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨r, hr⟩ | ⟨r, hr⟩ <;> cases r <;>
    simp only [reaction] at hr
  all_goals first
    | (left; exact Subtype.ext hr.symm)
    | (right; left; exact Subtype.ext hr.symm)
    | (right; right; left; exact Subtype.ext hr.symm)
    | (right; right; right; left; exact Subtype.ext hr.symm)
    | (right; right; right; right; left; exact Subtype.ext hr.symm)
    | (right; right; right; right; right; left; exact Subtype.ext hr.symm)
    | (right; right; right; right; right; right; left; exact Subtype.ext hr.symm)
    | (right; right; right; right; right; right; right; exact Subtype.ext hr.symm)

/-- Weak reversibility of the `δ = 2` network. -/
theorem weaklyReversible : N.WeaklyReversible := by
  intro r; cases r
  · exact N.reaches_of_reaction Rxn.a10
  · exact N.reaches_of_reaction Rxn.a01
  · exact N.reaches_of_reaction Rxn.a32
  · exact N.reaches_of_reaction Rxn.a23
  · exact N.reaches_of_reaction Rxn.b21
  · exact N.reaches_of_reaction Rxn.b12
  · exact N.reaches_of_reaction Rxn.b43
  · exact N.reaches_of_reaction Rxn.b34

theorem all_terminal (c : N.ComplexIdx) : N.IsTerminalSLC c.val := by
  intro r hsl; exact ⟨hsl.1.trans (N.reaches_of_reaction r), (weaklyReversible r).trans hsl.2⟩

theorem adj_iff (a b : N.ComplexIdx) :
    N.linkageGraph.Adj a b ↔
      (a = idxA0 ∧ b = idxA1) ∨ (a = idxA1 ∧ b = idxA0) ∨
      (a = idxA2 ∧ b = idxA3) ∨ (a = idxA3 ∧ b = idxA2) ∨
      (a = idxB1 ∧ b = idxB2) ∨ (a = idxB2 ∧ b = idxB1) ∨
      (a = idxB3 ∧ b = idxB4) ∨ (a = idxB4 ∧ b = idxB3) := by
  constructor
  · rintro ⟨_, ⟨r, hs, ht⟩ | ⟨r, hs, ht⟩⟩ <;> cases r <;> simp only [reaction] at hs ht
    all_goals first
      | exact Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩
      | exact Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩))))))
      | exact Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩
      | exact Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩))))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxA0, idxA1, cA0, cA1] at this, Or.inl ⟨Rxn.a01, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxA0, idxA1, cA0, cA1] at this, Or.inl ⟨Rxn.a10, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxA2, idxA3, cA2, cA3] at this, Or.inl ⟨Rxn.a23, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxA2, idxA3, cA2, cA3] at this, Or.inl ⟨Rxn.a32, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxB1, idxB2, cB1, cB2] at this, Or.inl ⟨Rxn.b12, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxB1, idxB2, cB1, cB2] at this, Or.inl ⟨Rxn.b21, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxB3, idxB4, cB3, cB4] at this, Or.inl ⟨Rxn.b34, rfl, rfl⟩⟩
    · exact ⟨fun h => by have := congrArg tag h; simp [tag, idxB3, idxB4, cB3, cB4] at this, Or.inl ⟨Rxn.b43, rfl, rfl⟩⟩

/-- Unique neighbor of every vertex: hence every edge is a bridge (`CutPair`) and every cut
component is a singleton. -/
theorem adj_unique {a b c : N.ComplexIdx}
    (hab : N.linkageGraph.Adj a b) (hac : N.linkageGraph.Adj a c) : b = c := by
  have h1 := (adj_iff a b).mp hab
  have h2 := (adj_iff a c).mp hac
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                 ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ |
                 ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩
  all_goals first
    | rfl
    | (exfalso; have := congrArg (fun z : N.ComplexIdx => tag z.val) h3;
       simp [tag, idxA0, idxA1, idxA2, idxA3, idxB1, idxB2, idxB3, idxB4,
         cA0, cA1, cA2, cA3, cB1, cB2, cB3, cB4] at this)

theorem cutComponent_singleton {a b : N.ComplexIdx} (hadj : N.linkageGraph.Adj a b) :
    N.cutComponent a b = {a} := by
  ext v
  rw [mem_cutComponent, Finset.mem_singleton]
  constructor
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have hstay : ∀ {u w : N.ComplexIdx},
        Relation.ReflTransGen (N.linkageGraph.deleteEdges {s(a, b)}).Adj u w → u = a → w = a := by
      intro u w h; induction h with
      | refl => exact id
      | tail _ hs ih =>
        intro hu
        have hua := ih hu
        rw [hua, SimpleGraph.deleteEdges_adj] at hs
        have hwb : _ = b := (adj_unique hadj hs.1).symm
        exact absurd (by rw [hwb]; simp) hs.2
    exact hstay hr rfl
  · rintro rfl; exact SimpleGraph.Reachable.refl _

theorem cutPair_of_adj {a b : N.ComplexIdx} (hadj : N.linkageGraph.Adj a b) :
    N.CutPair a b := by
  refine ⟨hadj, fun hr => ?_⟩
  have hb : b ∈ N.cutComponent a b := mem_cutComponent.mpr hr
  rw [cutComponent_singleton hadj, Finset.mem_singleton] at hb
  exact hadj.ne hb.symm

/-- The `δ = 2` network is regular. -/
theorem regular : N.RegularNetwork := by
  refine ⟨?_, ?_, fun y y' hadj _ _ => cutPair_of_adj hadj⟩
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    funext s
    have h8 : (Finset.univ : Finset Rxn) =
        {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43} := rfl
    cases s <;>
      (simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, h8,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, reactionVector_apply, reaction,
        cA0, cA1, cA2, cA3, cB1, cB2, cB3, cB4, Pi.zero_apply]; norm_num)
  · intro θ
    obtain ⟨c, rfl⟩ := Quotient.exists_rep θ
    refine ⟨Quotient.mk N.stronglyLinkedSetoid c, ⟨rfl, all_terminal c⟩, ?_⟩
    intro σ ⟨hlink, _⟩
    obtain ⟨d, rfl⟩ := Quotient.exists_rep σ
    have hreach : N.linkageGraph.Reachable d c := (linked_iff_reachable N d c).mp (Quotient.exact hlink)
    have hsl_of_adj : ∀ u v : N.ComplexIdx, N.linkageGraph.Adj u v → N.StronglyLinked u.val v.val := by
      intro u v hadj
      rcases hadj.2 with ⟨r, hs, ht⟩ | ⟨r, hs, ht⟩
      · exact ⟨hs ▸ ht ▸ N.reaches_of_reaction r, hs ▸ ht ▸ weaklyReversible r⟩
      · exact ⟨hs ▸ ht ▸ weaklyReversible r, hs ▸ ht ▸ N.reaches_of_reaction r⟩
    have hsl_of_rtg : ∀ {u v : N.ComplexIdx},
        Relation.ReflTransGen N.linkageGraph.Adj u v → N.StronglyLinked u.val v.val := by
      intro u v hr; induction hr with
      | refl => exact StronglyLinked.refl N _
      | tail _ hstep ih => exact ih.trans (hsl_of_adj _ _ hstep)
    exact Quotient.sound (hsl_of_rtg ((N.linkageGraph.reachable_iff_reflTransGen d c).mp hreach))

/-- First deficiency basis vector `g₀` (active on the A-block `{0, A, 2A, 3A}`). -/
def g₀ : N.ComplexIdx → ℝ := fun c =>
  if c = idxA0 ∨ c = idxA3 then 1
  else if c = idxA1 ∨ c = idxA2 then -1
  else 0

/-- Second deficiency basis vector `g₁` (active on the B-block `{B, 2B, 3B, 4B}`). -/
def g₁ : N.ComplexIdx → ℝ := fun c =>
  if c = idxB1 ∨ c = idxB4 then 1
  else if c = idxB2 ∨ c = idxB3 then -1
  else 0

private lemma tag_vals :
    tag idxA0.val = (0, 0) ∧ tag idxA1.val = (1, 0) ∧ tag idxA2.val = (2, 0) ∧ tag idxA3.val = (3, 0) ∧
    tag idxB1.val = (0, 1) ∧ tag idxB2.val = (0, 2) ∧ tag idxB3.val = (0, 3) ∧ tag idxB4.val = (0, 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma g₀_vals :
    g₀ idxA0 = 1 ∧ g₀ idxA1 = -1 ∧ g₀ idxA2 = -1 ∧ g₀ idxA3 = 1 ∧
    g₀ idxB1 = 0 ∧ g₀ idxB2 = 0 ∧ g₀ idxB3 = 0 ∧ g₀ idxB4 = 0 := by
  have h10 : idxA1 ≠ idxA0 := ne_of_tag_ne (by decide)
  have h13 : idxA1 ≠ idxA3 := ne_of_tag_ne (by decide)
  have h20 : idxA2 ≠ idxA0 := ne_of_tag_ne (by decide)
  have h23 : idxA2 ≠ idxA3 := ne_of_tag_ne (by decide)
  have hb1 : idxB1 ≠ idxA0 ∧ idxB1 ≠ idxA3 ∧ idxB1 ≠ idxA1 ∧ idxB1 ≠ idxA2 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have hb2 : idxB2 ≠ idxA0 ∧ idxB2 ≠ idxA3 ∧ idxB2 ≠ idxA1 ∧ idxB2 ≠ idxA2 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have hb3 : idxB3 ≠ idxA0 ∧ idxB3 ≠ idxA3 ∧ idxB3 ≠ idxA1 ∧ idxB3 ≠ idxA2 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have hb4 : idxB4 ≠ idxA0 ∧ idxB4 ≠ idxA3 ∧ idxB4 ≠ idxA1 ∧ idxB4 ≠ idxA2 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  refine ⟨by simp [g₀], by simp [g₀, h10, h13], by simp [g₀, h20, h23], by simp [g₀],
    by simp [g₀, hb1], by simp [g₀, hb2], by simp [g₀, hb3], by simp [g₀, hb4]⟩

lemma g₁_vals :
    g₁ idxA0 = 0 ∧ g₁ idxA1 = 0 ∧ g₁ idxA2 = 0 ∧ g₁ idxA3 = 0 ∧
    g₁ idxB1 = 1 ∧ g₁ idxB2 = -1 ∧ g₁ idxB3 = -1 ∧ g₁ idxB4 = 1 := by
  have ha0 : idxA0 ≠ idxB1 ∧ idxA0 ≠ idxB4 ∧ idxA0 ≠ idxB2 ∧ idxA0 ≠ idxB3 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have ha1 : idxA1 ≠ idxB1 ∧ idxA1 ≠ idxB4 ∧ idxA1 ≠ idxB2 ∧ idxA1 ≠ idxB3 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have ha2 : idxA2 ≠ idxB1 ∧ idxA2 ≠ idxB4 ∧ idxA2 ≠ idxB2 ∧ idxA2 ≠ idxB3 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have ha3 : idxA3 ≠ idxB1 ∧ idxA3 ≠ idxB4 ∧ idxA3 ≠ idxB2 ∧ idxA3 ≠ idxB3 :=
    ⟨ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide), ne_of_tag_ne (by decide)⟩
  have h21 : idxB2 ≠ idxB1 := ne_of_tag_ne (by decide)
  have h24 : idxB2 ≠ idxB4 := ne_of_tag_ne (by decide)
  have h31 : idxB3 ≠ idxB1 := ne_of_tag_ne (by decide)
  have h34 : idxB3 ≠ idxB4 := ne_of_tag_ne (by decide)
  refine ⟨by simp [g₁, ha0], by simp [g₁, ha1], by simp [g₁, ha2], by simp [g₁, ha3],
    by simp [g₁], by simp [g₁, h21, h24], by simp [g₁, h31, h34], by simp [g₁]⟩

private lemma ite_eq_zero_of_tag {x y : N.ComplexIdx} (h : tag x.val ≠ tag y.val) :
    (if x = y then (1 : ℝ) else 0) = 0 :=
  ite_eq_right (fun heq => absurd heq (ne_of_tag_ne h))

private lemma ite_eq_one_refl (x : N.ComplexIdx) :
    (if x = x then (1 : ℝ) else 0) = 1 := by simp

lemma g₀_mem : g₀ ∈ N.deficiencySubspace := by
  let α : Rxn → ℝ | .a10 => 1 | .a23 => 1 | _ => 0
  have hd : N.incidenceMap α = g₀ := by
    funext c
    have h8 : (Finset.univ : Finset Rxn) =
        {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43} := rfl
    rw [incidenceMap_apply, h8]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, α, zero_mul, add_zero, zero_add, one_mul]
    change ((if idxA0 = c then (1 : ℝ) else 0) - if idxA1 = c then 1 else 0) +
      ((if idxA3 = c then 1 else 0) - if idxA2 = c then 1 else 0) = g₀ c
    rcases complex_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g₀_vals.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.2.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.2.2.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.2.2.2.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₀_vals.2.2.2.2.2.2.2, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
  rw [← hd, N.incidenceMap_mem_deficiencySubspace_iff]
  intro s
  have h8 : (Finset.univ : Finset Rxn) =
      {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43} := rfl
  cases s <;>
    (rw [h8]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, α, reactionVector_apply,
      reaction, cA0, cA1, cA2, cA3, cB1, cB2, cB3, cB4]; norm_num)

lemma g₁_mem : g₁ ∈ N.deficiencySubspace := by
  let α : Rxn → ℝ | .b21 => 1 | .b34 => 1 | _ => 0
  have hd : N.incidenceMap α = g₁ := by
    funext c
    have h8 : (Finset.univ : Finset Rxn) =
        {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43} := rfl
    rw [incidenceMap_apply, h8]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, α, zero_mul, add_zero, zero_add, one_mul]
    change ((if idxB1 = c then (1 : ℝ) else 0) - if idxB2 = c then 1 else 0) +
      ((if idxB4 = c then 1 else 0) - if idxB3 = c then 1 else 0) = g₁ c
    rcases complex_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g₁_vals.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.2.1, ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.2.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.2.2.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.2.2.2.2.1, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
    · rw [g₁_vals.2.2.2.2.2.2.2, ite_eq_one_refl, ite_eq_zero_of_tag (by decide),
        ite_eq_zero_of_tag (by decide), ite_eq_zero_of_tag (by decide)]; norm_num
  rw [← hd, N.incidenceMap_mem_deficiencySubspace_iff]
  intro s
  have h8 : (Finset.univ : Finset Rxn) =
      {Rxn.a01, Rxn.a10, Rxn.a23, Rxn.a32, Rxn.b12, Rxn.b21, Rxn.b34, Rxn.b43} := rfl
  cases s <;>
    (rw [h8]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, α, reactionVector_apply,
      reaction, cA0, cA1, cA2, cA3, cB1, cB2, cB3, cB4]; norm_num)

lemma spans_deficiencySubspace (w : N.ComplexIdx → ℝ) (hw : w ∈ N.deficiencySubspace) :
    w idxA0 • g₀ + w idxB1 • g₁ = w := by
  have hker : N.complexMap w = 0 := (Submodule.mem_inf.mp hw).1
  have hconf : N.IsConfluenceVector w := (Submodule.mem_inf.mp hw).2
  have hpair_sum : ∀ a b : N.ComplexIdx, N.linkageGraph.Adj a b → w a + w b = 0 := by
    intro a b hadj
    have hz := N.sum_linkageClass_eq_zero hconf a
    have hL : N.linkageClassFinset a = {a, b} := by
      ext v
      rw [linkageClassFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv
        have hr : N.linkageGraph.Reachable a v :=
          (linked_iff_reachable N a v).mp (classOf_eq_iff_linked.mp hv.2).symm
        rcases N.reachable_full_imp_cut a b hr with h1 | h2
        · left
          have hmem : v ∈ N.cutComponent a b := mem_cutComponent.mpr h1
          rw [cutComponent_singleton hadj, Finset.mem_singleton] at hmem; exact hmem
        · right
          have hmem : v ∈ N.cutComponent b a := by rw [mem_cutComponent, deleteEdges_swap]; exact h2
          rw [cutComponent_singleton hadj.symm, Finset.mem_singleton] at hmem; exact hmem
      · intro hv
        rcases hv with rfl | rfl
        · exact ⟨Finset.mem_univ _, rfl⟩
        · exact ⟨Finset.mem_univ _, classOf_eq_iff_linked.mpr
            ((linked_iff_reachable N a v).mpr hadj.reachable).symm⟩
    rw [hL, Finset.sum_pair hadj.ne] at hz
    exact hz
  have hA01 : w idxA0 + w idxA1 = 0 := hpair_sum idxA0 idxA1 ((adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩))
  have hA23 : w idxA2 + w idxA3 = 0 :=
    hpair_sum idxA2 idxA3 ((adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hB12 : w idxB1 + w idxB2 = 0 :=
    hpair_sum idxB1 idxB2 ((adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hB34 : w idxB3 + w idxB4 = 0 :=
    hpair_sum idxB3 idxB4 ((adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have hall_idx : (Finset.univ : Finset N.ComplexIdx) =
      {idxA0, idxA1, idxA2, idxA3, idxB1, idxB2, idxB3, idxB4} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact complex_cases c
  have hkerA : ∑ c : N.ComplexIdx, w c * (c.val Species.A : ℝ) = 0 := congrFun hker Species.A
  have hkerB : ∑ c : N.ComplexIdx, w c * (c.val Species.B : ℝ) = 0 := congrFun hker Species.B
  have hsum_f : ∀ f : N.ComplexIdx → ℝ,
      ∑ c : N.ComplexIdx, f c =
        f idxA0 + f idxA1 + f idxA2 + f idxA3 + f idxB1 + f idxB2 + f idxB3 + f idxB4 := by
    intro f
    rw [hall_idx]
    have hnot : ∀ (x : N.ComplexIdx) (s : Finset N.ComplexIdx),
        (∀ y ∈ s, tag x.val ≠ tag y.val) → x ∉ s :=
      fun x _ h hmem => h x hmem rfl
    rw [Finset.sum_insert (hnot idxA0 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxA1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxA2 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl | rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxA3 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxB1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxB2 _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl) <;> decide))]
    rw [Finset.sum_insert (hnot idxB3 _ (by simp only [Finset.mem_singleton]; rintro y rfl; decide))]
    rw [Finset.sum_singleton]; ring
  rw [hsum_f] at hkerA hkerB
  have hA_eq : w idxA0 * 0 + w idxA1 * 1 + w idxA2 * 2 + w idxA3 * 3 +
      w idxB1 * 0 + w idxB2 * 0 + w idxB3 * 0 + w idxB4 * 0 = 0 := by
    simpa only [show (idxA0.val Species.A : ℝ) = 0 by rfl,
      show (idxA1.val Species.A : ℝ) = 1 by norm_num [idxA1, cA1],
      show (idxA2.val Species.A : ℝ) = 2 by norm_num [idxA2, cA2],
      show (idxA3.val Species.A : ℝ) = 3 by norm_num [idxA3, cA3],
      show (idxB1.val Species.A : ℝ) = 0 by rfl,
      show (idxB2.val Species.A : ℝ) = 0 by rfl,
      show (idxB3.val Species.A : ℝ) = 0 by rfl,
      show (idxB4.val Species.A : ℝ) = 0 by rfl] using hkerA
  have hB_eq : w idxA0 * 0 + w idxA1 * 0 + w idxA2 * 0 + w idxA3 * 0 +
      w idxB1 * 1 + w idxB2 * 2 + w idxB3 * 3 + w idxB4 * 4 = 0 := by
    simpa only [show (idxA0.val Species.B : ℝ) = 0 by rfl,
      show (idxA1.val Species.B : ℝ) = 0 by rfl,
      show (idxA2.val Species.B : ℝ) = 0 by rfl,
      show (idxA3.val Species.B : ℝ) = 0 by rfl,
      show (idxB1.val Species.B : ℝ) = 1 by norm_num [idxB1, cB1],
      show (idxB2.val Species.B : ℝ) = 2 by norm_num [idxB2, cB2],
      show (idxB3.val Species.B : ℝ) = 3 by norm_num [idxB3, cB3],
      show (idxB4.val Species.B : ℝ) = 4 by norm_num [idxB4, cB4]] using hkerB
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases complex_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [g₀_vals, g₁_vals] <;> linarith

/-- **The network has deficiency `δ = 2`** (hence `¬ N.DeficiencyOne`: outside Feinberg's DOA). -/
theorem deficiency_eq_two : N.deficiency = 2 := by
  have hli : LinearIndependent ℝ (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => (⟨g₀, g₀_mem⟩ : N.deficiencySubspace)
      | ⟨1, _⟩ => (⟨g₁, g₁_mem⟩ : N.deficiencySubspace)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • g₀ + c 1 • g₁ = 0 := by
      have h := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two] using h
    have h0 := congrFun hval idxA0
    have h1 := congrFun hval idxB1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g₀_vals, g₁_vals] at h0 h1
    intro i; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  have hsp : Submodule.span ℝ (Set.range (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => (⟨g₀, g₀_mem⟩ : N.deficiencySubspace)
      | ⟨1, _⟩ => (⟨g₁, g₁_mem⟩ : N.deficiencySubspace))) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨w, hw⟩ _
    have heq : (⟨w, hw⟩ : N.deficiencySubspace) =
        w idxA0 • (⟨g₀, g₀_mem⟩ : N.deficiencySubspace) +
        w idxB1 • (⟨g₁, g₁_mem⟩ : N.deficiencySubspace) :=
      Subtype.ext (spans_deficiencySubspace w hw).symm
    rw [heq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b := Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Network.deficiency, Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem not_deficiencyOne : ¬ N.DeficiencyOne := by
  rw [N.deficiencyOne_iff_deficiency_eq_one, deficiency_eq_two]; decide

/-- The block-independent deficiency basis of rank 2 for the `δ = 2` network. -/
def blockBasis : N.DeficiencyBlockBasis 2 where
  g i := match i with | ⟨0, _⟩ => g₀ | ⟨1, _⟩ => g₁
  mem i := by fin_cases i; exact g₀_mem; exact g₁_mem
  ne_zero i := by
    fin_cases i
    · intro h; have := congrFun h idxA0; dsimp only at this; rw [g₀_vals.1] at this; norm_num at this
    · intro h; have := congrFun h idxB1; dsimp only at this; rw [g₁_vals.2.2.2.2.1] at this; norm_num at this
  spans w hw :=
    ⟨fun i => match i with | ⟨0, _⟩ => w idxA0 | ⟨1, _⟩ => w idxB1, by
      rw [Fin.sum_univ_two]; exact spans_deficiencySubspace w hw⟩
  cutPair_disjoint y y' hcut _ _ a b ha hb := by
    have hcs : ∀ f : N.ComplexIdx → ℝ, N.cutSum f y y' = f y := fun f => by
      rw [cutSum, cutComponent_singleton hcut.1, Finset.sum_singleton]
    rw [hcs] at ha hb
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      rcases complex_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g₀_vals, g₁_vals] at ha hb
    · exfalso
      rcases complex_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g₀_vals, g₁_vals] at ha hb
    · rfl

/-- **ADA certifies multistationarity capacity for the `δ = 2` network** with `μ = (1, 1)` and
distinct block thresholds `m₀ = 3/2 ≠ 5/2 = m₁`. -/
theorem adaBlockFeasible : N.ADABlockFeasible blockBasis := by
  let ch : N.ADABlockChoice 2 :=
    { cSign := fun _ => SignType.pos
      dSign := fun _ => SignType.pos
      ratioPos := fun _ => true
      shelf := fun a c =>
        match a with
        | ⟨0, _⟩ => if c = idxA0 ∨ c = idxA1 then Shelf.lower else Shelf.upper
        | ⟨1, _⟩ => if c = idxB1 ∨ c = idxB2 then Shelf.lower else Shelf.upper
      cSign_ne_zero := ⟨0, by decide⟩ }
  let μ : Species → ℝ := fun _ => 1
  let m : Fin 2 → ℝ := fun a => match a with | ⟨0, _⟩ => 3 / 2 | ⟨1, _⟩ => 5 / 2
  have hμ0 : μ ≠ 0 := fun h => by have := congrFun h Species.A; simp [μ] at this
  have hsc : N.SignCompatibleWithStoich μ := by
    refine ⟨N.reactionVector Rxn.a01 + N.reactionVector Rxn.b12,
      N.stoichSubspace.add_mem (N.reactionVector_mem_stoichSubspace Rxn.a01)
        (N.reactionVector_mem_stoichSubspace Rxn.b12), fun s => ?_⟩
    cases s <;> simp [Pi.add_apply, reactionVector_apply, reaction, cA0, cA1, cB1, cB2, μ]
  have hpair : ∀ c : N.ComplexIdx,
      complexPairing c.val μ = (c.val Species.A : ℝ) + (c.val Species.B : ℝ) := by
    intro c
    have h2 : (Finset.univ : Finset Species) = {Species.A, Species.B} := rfl
    simp [complexPairing, h2, μ]
  refine ⟨ch, μ, m, hμ0, hsc, ?_⟩
  intro y y' hcut _ _
  have hcs : ∀ f : N.ComplexIdx → ℝ, N.cutSum f y y' = f y := fun f => by
    rw [cutSum, cutComponent_singleton hcut.1, Finset.sum_singleton]
  constructor
  · intro a hKa
    rw [hcs] at hKa ⊢
    fin_cases a
    · -- Block 0 (A-block, m₀ = 3/2)
      simp only [ch, blockBasis, ite_true]
      rcases (adj_iff y y').mp hcut.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- (idxA0, idxA1), lower shelf
        have hs0 : (if idxA0 = idxA0 ∨ idxA0 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        have hs1 : (if idxA1 = idxA0 ∨ idxA1 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        rw [hs0, hs1, g₀_vals.1, hpair idxA0, hpair idxA1]
        exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨by simp [m, idxA0, cA0],
            fun _ => by simp [idxA0, idxA1, cA0, cA1], fun h => by norm_num at h⟩⟩
      · -- (idxA1, idxA0), lower shelf
        have hs0 : (if idxA0 = idxA0 ∨ idxA0 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        have hs1 : (if idxA1 = idxA0 ∨ idxA1 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        rw [hs0, hs1, g₀_vals.2.1, hpair idxA0, hpair idxA1]
        exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨by simp [m, idxA1, cA1]; norm_num,
            fun h => by norm_num at h, fun _ => by simp [idxA0, idxA1, cA0, cA1]⟩⟩
      · -- (idxA2, idxA3), upper shelf
        have h20 : idxA2 ≠ idxA0 := ne_of_tag_ne (by decide)
        have h21 : idxA2 ≠ idxA1 := ne_of_tag_ne (by decide)
        have h30 : idxA3 ≠ idxA0 := ne_of_tag_ne (by decide)
        have h31 : idxA3 ≠ idxA1 := ne_of_tag_ne (by decide)
        have hs2 : (if idxA2 = idxA0 ∨ idxA2 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h20, h21]
        have hs3 : (if idxA3 = idxA0 ∨ idxA3 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h30, h31]
        rw [hs2, hs3, g₀_vals.2.2.1, hpair idxA2, hpair idxA3]
        exact ⟨rfl, fun _ => ⟨by simp [m, idxA2, cA2]; norm_num,
            fun h => by norm_num at h, fun _ => by simp [idxA2, idxA3, cA2, cA3]; norm_num⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · -- (idxA3, idxA2), upper shelf
        have h20 : idxA2 ≠ idxA0 := ne_of_tag_ne (by decide)
        have h21 : idxA2 ≠ idxA1 := ne_of_tag_ne (by decide)
        have h30 : idxA3 ≠ idxA0 := ne_of_tag_ne (by decide)
        have h31 : idxA3 ≠ idxA1 := ne_of_tag_ne (by decide)
        have hs2 : (if idxA2 = idxA0 ∨ idxA2 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h20, h21]
        have hs3 : (if idxA3 = idxA0 ∨ idxA3 = idxA1 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h30, h31]
        rw [hs2, hs3, g₀_vals.2.2.2.1, hpair idxA2, hpair idxA3]
        exact ⟨rfl, fun _ => ⟨by simp [m, idxA3, cA3],
            fun _ => by simp [idxA2, idxA3, cA2, cA3]; norm_num, fun h => by norm_num at h⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · exact absurd g₀_vals.2.2.2.2.1 hKa
      · exact absurd g₀_vals.2.2.2.2.2.1 hKa
      · exact absurd g₀_vals.2.2.2.2.2.2.1 hKa
      · exact absurd g₀_vals.2.2.2.2.2.2.2 hKa
    · -- Block 1 (B-block, m₁ = 5/2)
      simp only [ch, blockBasis, ite_true]
      rcases (adj_iff y y').mp hcut.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd g₁_vals.1 hKa
      · exact absurd g₁_vals.2.1 hKa
      · exact absurd g₁_vals.2.2.1 hKa
      · exact absurd g₁_vals.2.2.2.1 hKa
      · -- (idxB1, idxB2), lower shelf
        have hs1 : (if idxB1 = idxB1 ∨ idxB1 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        have hs2 : (if idxB2 = idxB1 ∨ idxB2 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        rw [hs1, hs2, g₁_vals.2.2.2.2.1, hpair idxB1, hpair idxB2]
        exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨by simp [m, idxB1, cB1]; norm_num,
            fun _ => by simp [idxB1, idxB2, cB1, cB2], fun h => by norm_num at h⟩⟩
      · -- (idxB2, idxB1), lower shelf
        have hs1 : (if idxB1 = idxB1 ∨ idxB1 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        have hs2 : (if idxB2 = idxB1 ∨ idxB2 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.lower := by simp
        rw [hs1, hs2, g₁_vals.2.2.2.2.2.1, hpair idxB1, hpair idxB2]
        exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨by simp [m, idxB2, cB2]; norm_num,
            fun h => by norm_num at h, fun _ => by simp [idxB1, idxB2, cB1, cB2]⟩⟩
      · -- (idxB3, idxB4), upper shelf
        have h31 : idxB3 ≠ idxB1 := ne_of_tag_ne (by decide)
        have h32 : idxB3 ≠ idxB2 := ne_of_tag_ne (by decide)
        have h41 : idxB4 ≠ idxB1 := ne_of_tag_ne (by decide)
        have h42 : idxB4 ≠ idxB2 := ne_of_tag_ne (by decide)
        have hs3 : (if idxB3 = idxB1 ∨ idxB3 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h31, h32]
        have hs4 : (if idxB4 = idxB1 ∨ idxB4 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h41, h42]
        rw [hs3, hs4, g₁_vals.2.2.2.2.2.2.1, hpair idxB3, hpair idxB4]
        exact ⟨rfl, fun _ => ⟨by simp [m, idxB3, cB3]; norm_num,
            fun h => by norm_num at h, fun _ => by simp [idxB3, idxB4, cB3, cB4]; norm_num⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · -- (idxB4, idxB3), upper shelf
        have h31 : idxB3 ≠ idxB1 := ne_of_tag_ne (by decide)
        have h32 : idxB3 ≠ idxB2 := ne_of_tag_ne (by decide)
        have h41 : idxB4 ≠ idxB1 := ne_of_tag_ne (by decide)
        have h42 : idxB4 ≠ idxB2 := ne_of_tag_ne (by decide)
        have hs3 : (if idxB3 = idxB1 ∨ idxB3 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h31, h32]
        have hs4 : (if idxB4 = idxB1 ∨ idxB4 = idxB2 then Shelf.lower else Shelf.upper) = Shelf.upper := by simp [h41, h42]
        rw [hs3, hs4, g₁_vals.2.2.2.2.2.2.2, hpair idxB3, hpair idxB4]
        exact ⟨rfl, fun _ => ⟨by simp [m, idxB4, cB4]; norm_num,
            fun _ => by simp [idxB3, idxB4, cB3, cB4]; norm_num, fun h => by norm_num at h⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · intro hall0
    have h0 := hall0 0
    have h1 := hall0 1
    rw [hcs] at h0 h1
    exfalso
    rcases complex_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [blockBasis, g₀_vals, g₁_vals] at h0 h1

/-- **Certified multistationarity capacity of the `δ = 2` network** directly from Ellison's
block-independent ADA (`adaBlockFeasible_implies_hasMultistationarityCapacity`). -/
theorem hasMultistationarityCapacity : N.HasMultistationarityCapacity :=
  N.adaBlockFeasible_implies_hasMultistationarityCapacity regular weaklyReversible
    blockBasis adaBlockFeasible

end ADADeficiencyTwoExample

end Network
end CRNT
