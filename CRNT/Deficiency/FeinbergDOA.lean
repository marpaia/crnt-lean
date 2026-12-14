import CRNT.Deficiency.Confluence
import CRNT.Deficiency.DeficiencyOneAlgorithm
import CRNT.Deficiency.DeficiencyOneLine
import CRNT.Deficiency.Regular
import CRNT.Deficiency.Shelf
import CRNT.Deficiency.SignedDrainage
import CRNT.Multistationarity.DeficiencyOneAlgorithm
import CRNT.Decision.CriticalSiphonDecide
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Feinberg's Deficiency One Algorithm: complete soundness, necessity, and decidability

This module formalizes **Feinberg's Deficiency One Algorithm** (Feinberg 1995b, *Multiple steady
states for chemical reaction networks of deficiency one*, Arch. Rational Mech. Anal. 132(4):
371–406, Theorems 3.1, 4.1, 4.2; Feinberg 2019, *Foundations of Chemical Reaction Network Theory*,
Ch. 17–18; Ji 2011, §1.6) for **regular deficiency-one networks**, proving:

1. **Faithful Feinberg confluence vectors** (`IsFeinbergConfluenceVector`): a nonzero vector
   `g ∈ N.deficiencySubspace` (`ker Y ⊓ Im ∂`) admitting a strictly positive reaction flux `α > 0`
   with `∂ α = g`. Existing exports in `CRNT.Deficiency.Confluence` are preserved unchanged.
   - For a non-weakly-reversible regular deficiency-one network, the Feinberg confluence vector is
     **unique up to positive scalar multiplication** (`feinbergConfluence_unique_up_to_pos_scale_of_not_wr`).
   - For a weakly reversible regular deficiency-one network, **every** nonzero `g ∈ ker Y ⊓ Im ∂`
     (both `±g₀`) is a Feinberg confluence vector (`feinbergConfluence_of_wr`).
2. **Complex-balanced exclusion** (`incidenceMap_ne_zero_of_steadyState_fluxPair`): no pair of
   distinct positive steady states in the same stoichiometric compatibility class can have either
   state complex-balanced (`∂ α ≠ 0` and `∂ β ≠ 0`).
3. **Cut-pair flux conservation & Fundamental Feinberg Identity**
   (`cutSum_incidenceMap_eq_net_flux`, `feinberg_cutPair_identity`):
   for every cut pair `(y, y')`,
   ```text
   ∑_{r : y → y'} α_r − ∑_{r : y' → y} α_r = −[∂α, y→y', y],
   (θ_y − M) A_{y→y'} = (θ_{y'} − M) B_{y'→y},
   (θ_y − θ_{y'}) B_{y'→y} = (θ_y − M) [g, y→y', y].
   ```
4. **Complete Soundness & Necessity (`feinbergDOA_iff_hasMultistationarityCapacity`)**:
   for every regular deficiency-one network `N`,
   ```text
   N.HasMultistationarityCapacity ↔ N.FeinbergDOAAffirmsCapacity.
   ```
   - Necessity uses signed drainage (`kineticMap_eq_zero_of_not_terminal`) to force all nonterminal
     complexes onto the middle shelf (`θ_c = M`) and the Fundamental Feinberg Identity to place
     every terminal strong linkage class on a single shelf and orient every cut pair.
   - Sufficiency chooses `M > 0` strictly separating the shelves, preserves a positive witness flux
     `α₀` on nonterminal reactions, and solves every terminal cut pair in closed form via
     `A(y, y') = ((θ_{y'} − M) / (θ_y − θ_{y'})) [g, y→y', y] > 0`, invoking
     `doaFeasible_implies_capacity`.
5. **Finite Linear-Feasibility Reduction & Fourier–Motzkin Decidability**:
   `feinbergDOA_iff_finite_farkas` reduces `FeinbergDOAAffirmsCapacity` (for a given generator `g₀`)
   to a finite disjunction of rational linear systems decided by `RationalFarkas.decidableFeasible`.
6. **Concrete Verified Example (`SchloglDOAExample`)**: the regular deficiency-one Schlögl network
   `0 ⇄ A`, `2A ⇄ 3A` is certified to satisfy `RegularNetwork`, `DeficiencyOne`,
   `FeinbergDOAAffirmsCapacity`, and hence `HasMultistationarityCapacity`.
-/

namespace CRNT
namespace Network

open scoped Classical BigOperators
open Finset

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Faithful Feinberg confluence vectors -/

/-- **Feinberg confluence vector.** A nonzero vector `g` in the deficiency subspace
`ker Y ⊓ Im ∂` that is realized as the complex-space flux `∂ α` of some strictly positive
reaction flux `α > 0`.

In a non-weakly-reversible regular deficiency-one network, this pins `g` to a unique positive ray
(ruling out `-g`, which admits no positive flux). In a weakly reversible network, both `±g₀` are
Feinberg confluence vectors. -/
def IsFeinbergConfluenceVector (N : Network S) (g : N.ComplexIdx → ℝ) : Prop :=
  g ∈ N.deficiencySubspace ∧ g ≠ 0 ∧
    ∃ α : N.R → ℝ, (∀ r, 0 < α r) ∧ N.incidenceMap α = g

/-- Every Feinberg confluence vector is a confluence vector in the sense of `Confluence.lean`. -/
theorem IsFeinbergConfluenceVector.isConfluenceVector {N : Network S} {g : N.ComplexIdx → ℝ}
    (hg : N.IsFeinbergConfluenceVector g) : N.IsConfluenceVector g :=
  (Submodule.mem_inf.mp hg.1).2

/-- Every Feinberg confluence vector lies in `ker Y`. -/
theorem IsFeinbergConfluenceVector.mem_ker_complexMap {N : Network S} {g : N.ComplexIdx → ℝ}
    (hg : N.IsFeinbergConfluenceVector g) : g ∈ LinearMap.ker N.complexMap :=
  (Submodule.mem_inf.mp hg.1).1

/-- Positive scaling preserves Feinberg confluence vectors. -/
theorem IsFeinbergConfluenceVector.smul_pos {N : Network S} {g : N.ComplexIdx → ℝ}
    (hg : N.IsFeinbergConfluenceVector g) {c : ℝ} (hc : 0 < c) :
    N.IsFeinbergConfluenceVector (c • g) := by
  obtain ⟨hmem, hne, α, hαpos, hαeq⟩ := hg
  refine ⟨N.deficiencySubspace.smul_mem c hmem, smul_ne_zero hc.ne' hne, c • α,
    fun r => mul_pos hc (hαpos r), ?_⟩
  rw [map_smul, hαeq]

/-- Relating `Y (∂ α)` to the weighted reaction-vector sum `∑ r, α r * reactionVector r s`. -/
theorem complexMap_incidenceMap_apply (N : Network S) (α : N.R → ℝ) (s : S) :
    N.complexMap (N.incidenceMap α) s = ∑ r : N.R, α r * N.reactionVector r s := by
  simp only [complexMap_apply, incidenceMap_apply]
  have h1 : ∀ c : N.ComplexIdx,
      (∑ r : N.R, α r * ((if N.targetIdx r = c then (1 : ℝ) else 0) -
        (if N.sourceIdx r = c then 1 else 0))) * (c.val s : ℝ) =
      ∑ r : N.R, α r * (((if N.targetIdx r = c then (1 : ℝ) else 0) * (c.val s : ℝ)) -
        ((if N.sourceIdx r = c then (1 : ℝ) else 0) * (c.val s : ℝ))) := by
    intro c
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, N.sum_ite_complexMap, N.sum_ite_complexMap]
  simp only [sourceIdx, targetIdx, reactionVector_apply]

/-- A flux vector `α` satisfies stoichiometric balance iff `∂ α ∈ N.deficiencySubspace`. -/
theorem incidenceMap_mem_deficiencySubspace_iff (N : Network S) (α : N.R → ℝ) :
    N.incidenceMap α ∈ N.deficiencySubspace ↔
      ∀ s : S, ∑ r : N.R, α r * N.reactionVector r s = 0 := by
  rw [deficiencySubspace, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro ⟨hker, _⟩ s
    rw [← N.complexMap_incidenceMap_apply α s, hker, Pi.zero_apply]
  · intro hbal
    refine ⟨?_, ⟨α, rfl⟩⟩
    funext s
    rw [N.complexMap_incidenceMap_apply α s, hbal s, Pi.zero_apply]

/-- If `α > 0` has `∂ α = 0`, then `N` is weakly reversible. -/
theorem weaklyReversible_of_pos_incidenceMap_eq_zero (N : Network S) {α : N.R → ℝ}
    (hαpos : ∀ r, 0 < α r) (hα0 : N.incidenceMap α = 0) : N.WeaklyReversible := by
  let κ : RateConstants N := ⟨α, hαpos⟩
  have hker : N.kineticMap κ (fun _ => 1) = 0 := by
    rw [N.kineticMap_eq_incidenceMap κ (fun _ => 1)]
    have hfun : (fun r => κ.k r * (1 : ℝ)) = α := by funext r; simp [κ]
    simpa [hfun] using hα0
  exact N.weaklyReversible_of_exists_pos_kernelVector κ (fun _ => one_pos) hker

/-- In a weakly reversible network, every nonzero vector in `N.deficiencySubspace` is a Feinberg
confluence vector (both `g` and `-g` admit positive preimages under `∂`). -/
theorem feinbergConfluence_of_wr (N : Network S) (hwr : N.WeaklyReversible)
    {g : N.ComplexIdx → ℝ} (hg : g ∈ N.deficiencySubspace) (hg0 : g ≠ 0) :
    N.IsFeinbergConfluenceVector g := by
  refine ⟨hg, hg0, ?_⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_inf.mp hg).2
  let κ1 : RateConstants N := ⟨fun _ => 1, fun _ => one_pos⟩
  obtain ⟨b, hbpos, hbker⟩ := (N.weaklyReversible_iff_exists_pos_kernelVector κ1).mp hwr
  let αker : N.R → ℝ := fun r => b (N.sourceIdx r)
  have hαker_pos : ∀ r, 0 < αker r := fun r => hbpos (N.sourceIdx r)
  have hαker_zero : N.incidenceMap αker = 0 := by
    have h := N.kineticMap_eq_incidenceMap κ1 b
    rw [hbker] at h
    have hfun : (fun r => κ1.k r * b (N.sourceIdx r)) = αker := by funext r; simp [κ1, αker]
    rw [hfun] at h
    exact h.symm
  let t : ℝ := 1 + ∑ r : N.R, |w r| / αker r
  have ht_nonneg : 0 ≤ t := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun r _ => ?_)
    exact div_nonneg (abs_nonneg _) (hαker_pos r).le
  refine ⟨fun r => w r + t * αker r, ?_, ?_⟩
  · intro r
    have hdiv : |w r| / αker r ≤ ∑ q : N.R, |w q| / αker q :=
      Finset.single_le_sum (fun q _ => div_nonneg (abs_nonneg _) (hαker_pos q).le) (Finset.mem_univ r)
    have hlt : |w r| / αker r < t := by dsimp [t]; linarith
    have hmul : |w r| < t * αker r := (div_lt_iff₀ (hαker_pos r)).mp hlt
    linarith [neg_abs_le (w r)]
  · have hadd : (fun r => w r + t * αker r) = w + t • αker := by
      funext r; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hadd, map_add, map_smul, hw, hαker_zero, smul_zero, add_zero]

/-- In a non-weakly-reversible consistent deficiency-one network, the Feinberg confluence vector
is unique up to a strictly positive scalar factor. -/
theorem feinbergConfluence_unique_up_to_pos_scale_of_not_wr (N : Network S)
    (hδ : N.DeficiencyOne) (hnwr : ¬ N.WeaklyReversible)
    {g₁ g₂ : N.ComplexIdx → ℝ}
    (hg₁ : N.IsFeinbergConfluenceVector g₁) (hg₂ : N.IsFeinbergConfluenceVector g₂) :
    ∃ c : ℝ, 0 < c ∧ c • g₁ = g₂ := by
  have hrank : Module.finrank ℝ N.deficiencySubspace = 1 :=
    (N.deficiencyOne_iff_deficiency_eq_one).mp hδ
  have hg₁_sub : (⟨g₁, hg₁.1⟩ : N.deficiencySubspace) ≠ 0 := by
    intro h; exact hg₁.2.1 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank hg₁_sub ⟨g₂, hg₂.1⟩
  have hce : c • g₁ = g₂ := congrArg Subtype.val hc
  refine ⟨c, ?_, hce⟩
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · exfalso
    obtain ⟨α₁, hα₁pos, hα₁eq⟩ := hg₁.2.2
    obtain ⟨α₂, hα₂pos, hα₂eq⟩ := hg₂.2.2
    let α : N.R → ℝ := fun r => (-c) * α₁ r + α₂ r
    have hαpos : ∀ r, 0 < α r := fun r =>
      add_pos (mul_pos (neg_pos.mpr hneg) (hα₁pos r)) (hα₂pos r)
    have hα0 : N.incidenceMap α = 0 := by
      have hfun : α = (-c) • α₁ + α₂ := by
        funext r; simp [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfun, map_add, map_smul, hα₁eq, hα₂eq, ← hce, neg_smul, neg_add_cancel]
    exact hnwr (N.weaklyReversible_of_pos_incidenceMap_eq_zero hαpos hα0)
  · rw [zero_smul] at hce
    exact absurd hce.symm hg₂.2.1
  · exact hpos

/-- Every consistent deficiency-one network admits a Feinberg confluence vector. -/
theorem exists_feinbergConfluenceVector_of_consistent_deficiencyOne (N : Network S)
    (hcons : N.IsConsistent) (hδ : N.DeficiencyOne) :
    ∃ g : N.ComplexIdx → ℝ, N.IsFeinbergConfluenceVector g := by
  by_cases hwr : N.WeaklyReversible
  · obtain ⟨g, hgmem, hg0, _⟩ := N.exists_spanning_deficiencySubspace_of_deficiencyOne hδ
    exact ⟨g, N.feinbergConfluence_of_wr hwr hgmem hg0⟩
  · obtain ⟨α, hαpos, hαbal⟩ := hcons
    have hbal : ∀ s, ∑ r, α r * N.reactionVector r s = 0 := by
      intro s
      have h := congrFun hαbal s
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hmem : N.incidenceMap α ∈ N.deficiencySubspace :=
      (N.incidenceMap_mem_deficiencySubspace_iff α).mpr hbal
    have hne : N.incidenceMap α ≠ 0 := fun h0 =>
      hwr (N.weaklyReversible_of_pos_incidenceMap_eq_zero hαpos h0)
    exact ⟨N.incidenceMap α, hmem, hne, α, hαpos, rfl⟩

/-! ## 2. Complex-balanced exclusion for distinct compatible steady states -/

/-- Pairing `∂ α` with any complex-indexed potential `v` transfers to reaction differences. -/
theorem sum_incidenceMap_mul (N : Network S) (α : N.R → ℝ) (v : N.ComplexIdx → ℝ) :
    ∑ c : N.ComplexIdx, N.incidenceMap α c * v c =
      ∑ r : N.R, α r * (v (N.targetIdx r) - v (N.sourceIdx r)) := by
  simp only [incidenceMap_apply]
  have h1 : ∀ c : N.ComplexIdx,
      (∑ r : N.R, α r * ((if N.targetIdx r = c then (1 : ℝ) else 0) -
        (if N.sourceIdx r = c then 1 else 0))) * v c =
      ∑ r : N.R, α r * (((if N.targetIdx r = c then (1 : ℝ) else 0) * v c) -
        ((if N.sourceIdx r = c then (1 : ℝ) else 0) * v c)) := by
    intro c
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have ht : (∑ c : N.ComplexIdx, (if N.targetIdx r = c then (1 : ℝ) else 0) * v c) =
      v (N.targetIdx r) := by
    rw [Finset.sum_eq_single (N.targetIdx r)]
    · simp
    · intro c _ hc; rw [ite_eq_right (fun h => absurd h.symm hc), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs : (∑ c : N.ComplexIdx, (if N.sourceIdx r = c then (1 : ℝ) else 0) * v c) =
      v (N.sourceIdx r) := by
    rw [Finset.sum_eq_single (N.sourceIdx r)]
    · simp
    · intro c _ hc; rw [ite_eq_right (fun h => absurd h.symm hc), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [ht, hs]

/-- **Complex-balanced exclusion.** If `(α, μ)` is a positive steady-state flux pair with `μ ≠ 0`
sign-compatible with `S(N)`, then `∂ α ≠ 0` (the lower state cannot be complex-balanced). -/
theorem incidenceMap_ne_zero_of_steadyState_fluxPair (N : Network S)
    {α : N.R → ℝ} {μ : S → ℝ}
    (hαpos : ∀ r, 0 < α r) (hμ0 : μ ≠ 0) (hsc : N.SignCompatibleWithStoich μ)
    (hub : ∀ s, ∑ r, α r * Real.exp (complexPairing (N.reaction r).source μ) *
      N.reactionVector r s = 0) :
    N.incidenceMap α ≠ 0 := by
  intro hzero
  let θ : N.ComplexIdx → ℝ := fun c => Real.exp (complexPairing c.val μ)
  have hθpos : ∀ c, 0 < θ c := fun c => Real.exp_pos _
  -- Step 1: ∑_r α_r (θ_{tgt r} - θ_{src r}) = ∑_c (∂ α)_c θ_c = 0
  have hsum1 : ∑ r : N.R, α r * (θ (N.targetIdx r) - θ (N.sourceIdx r)) = 0 := by
    rw [← N.sum_incidenceMap_mul α θ, hzero]
    simp
  -- Step 2: ∑_r α_r θ_{src r} (⟨tgt r, μ⟩ - ⟨src r, μ⟩) = ∑_s μ_s (upper balance s) = 0
  have hsum2 : ∑ r : N.R, α r * θ (N.sourceIdx r) *
      (complexPairing (N.reaction r).target μ - complexPairing (N.reaction r).source μ) = 0 := by
    have hpair : ∀ r : N.R,
        complexPairing (N.reaction r).target μ - complexPairing (N.reaction r).source μ =
          ∑ s : S, N.reactionVector r s * μ s := by
      intro r
      simp only [complexPairing, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [reactionVector_apply]; ring
    simp_rw [hpair, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hfactor : (∑ r : N.R, α r * θ (N.sourceIdx r) * (N.reactionVector r s * μ s)) =
        (∑ r : N.R, α r * θ (N.sourceIdx r) * N.reactionVector r s) * μ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfactor]
    have hb := hub s
    have hbe : (∑ r : N.R, α r * θ (N.sourceIdx r) * N.reactionVector r s) = 0 := by
      simpa [θ, sourceIdx] using hb
    rw [hbe, zero_mul]
  -- Step 3: combine into ∑_r α_r θ_{src r} (e^{d_r} - 1 - d_r) = 0, with each term ≥ 0
  let d : N.R → ℝ := fun r =>
    complexPairing (N.reaction r).target μ - complexPairing (N.reaction r).source μ
  have hterm_eq : ∀ r : N.R,
      α r * θ (N.sourceIdx r) * (Real.exp (d r) - 1 - d r) =
      α r * (θ (N.targetIdx r) - θ (N.sourceIdx r)) -
        α r * θ (N.sourceIdx r) * d r := by
    intro r
    have hexp : θ (N.sourceIdx r) * Real.exp (d r) = θ (N.targetIdx r) := by
      simp only [θ, sourceIdx, targetIdx, d, ← Real.exp_add]
      congr 1; ring
    linear_combination α r * hexp
  have hnonneg : ∀ r ∈ (Finset.univ : Finset N.R),
      0 ≤ α r * θ (N.sourceIdx r) * (Real.exp (d r) - 1 - d r) := by
    intro r _
    refine mul_nonneg (mul_pos (hαpos r) (hθpos _)).le ?_
    linarith [Real.add_one_le_exp (d r)]
  have htot : ∑ r : N.R, α r * θ (N.sourceIdx r) * (Real.exp (d r) - 1 - d r) = 0 := by
    simp_rw [hterm_eq, Finset.sum_sub_distrib, hsum1]
    change 0 - ∑ r : N.R, α r * θ (N.sourceIdx r) *
      (complexPairing (N.reaction r).target μ - complexPairing (N.reaction r).source μ) = 0
    rw [hsum2, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htot
  -- Hence d r = 0 for all reactions r, so μ ⊥ S(N)
  have hd0 : ∀ r : N.R, ∑ s : S, N.reactionVector r s * μ s = 0 := by
    intro r
    have hr := hall r (Finset.mem_univ r)
    have hcoeff : α r * θ (N.sourceIdx r) ≠ 0 := (mul_pos (hαpos r) (hθpos _)).ne'
    have heq0 : Real.exp (d r) - 1 - d r = 0 := (mul_eq_zero.mp hr).resolve_left hcoeff
    have hdr0 : d r = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      linarith
    have hpair : d r = ∑ s : S, N.reactionVector r s * μ s := by
      simp only [d, complexPairing, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [reactionVector_apply]; ring
    linarith
  -- Contradiction with sign-compatibility of μ ≠ 0 with S(N)
  obtain ⟨σ, hσmem, hsame⟩ := hsc
  have horth : ∑ s : S, σ s * μ s = 0 := by
    refine Submodule.span_induction (p := fun v _ => ∑ s : S, v s * μ s = 0)
      ?_ ?_ ?_ ?_ hσmem
    · rintro _ ⟨r, rfl⟩; exact hd0 r
    · simp
    · intro x y _ _ hx hy
      have : (∑ s : S, (x + y) s * μ s) = (∑ s : S, x s * μ s) + ∑ s : S, y s * μ s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by simp [Pi.add_apply]; ring
      rw [this, hx, hy, add_zero]
    · intro a x _ hx
      have : (∑ s : S, (a • x) s * μ s) = a * ∑ s : S, x s * μ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hx, mul_zero]
  have hprod_nonneg : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ σ s * μ s := by
    intro s _
    rcases lt_trichotomy (μ s) 0 with hneg | h0 | hpos
    · exact mul_nonneg_of_nonpos_of_nonpos ((hsame s).2.mpr hneg).le hneg.le
    · rw [h0, mul_zero]
    · exact mul_nonneg ((hsame s).1.mpr hpos).le hpos.le
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hμ0
  simp only [Pi.zero_apply] at hs₀
  have hpos_term : 0 < σ s₀ * μ s₀ := by
    rcases lt_or_gt_of_ne hs₀ with hneg | hpos
    · exact mul_pos_of_neg_of_neg ((hsame s₀).2.mpr hneg) hneg
    · exact mul_pos ((hsame s₀).1.mpr hpos) hpos
  have hsum_pos : 0 < ∑ s : S, σ s * μ s :=
    Finset.sum_pos' hprod_nonneg ⟨s₀, Finset.mem_univ s₀, hpos_term⟩
  linarith

/-! ## 3. Cut-pair flux conservation and the Fundamental Feinberg Identity -/

/-- Total flux of reactions directed from `y` to `y'`. -/
noncomputable def directedFlux (N : Network S) (α : N.R → ℝ) (y y' : N.ComplexIdx) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => N.sourceIdx r = y ∧ N.targetIdx r = y'), α r

/-- Any reaction crossing between `W(y)` and its complement across a cut pair `(y, y')` must have
endpoints `{y, y'}`. -/
theorem cutPair_crossing_endpoints (N : Network S) {y y' : N.ComplexIdx}
    (_hcut : N.CutPair y y') (r : N.R) :
    (N.sourceIdx r ∈ N.cutComponent y y' → N.targetIdx r ∉ N.cutComponent y y' →
      N.sourceIdx r = y ∧ N.targetIdx r = y') ∧
    (N.sourceIdx r ∉ N.cutComponent y y' → N.targetIdx r ∈ N.cutComponent y y' →
      N.sourceIdx r = y' ∧ N.targetIdx r = y) := by
  have hstep : ∀ (a b : N.ComplexIdx), N.linkageGraph.Adj a b →
      a ∈ N.cutComponent y y' → b ∉ N.cutComponent y y' → a = y ∧ b = y' := by
    intro a b hadj ha hb
    by_cases he : s(a, b) = s(y, y')
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
      · exact ⟨ha_eq, hb_eq⟩
      · exfalso
        exact hb (hb_eq ▸ N.self_mem_cutComponent y y')
    · exfalso
      have hG'adj : (N.linkageGraph.deleteEdges {s(y, y')}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, by simpa using he⟩
      exact hb (mem_cutComponent.mpr ((mem_cutComponent.mp ha).trans hG'adj.reachable))
  constructor
  · intro hsrc htgt
    have hne : (N.sourceIdx r).val ≠ (N.targetIdx r).val := by
      intro heq
      have hsub : N.sourceIdx r = N.targetIdx r := Subtype.ext heq
      exact htgt (hsub ▸ hsrc)
    have hadj : N.linkageGraph.Adj (N.sourceIdx r) (N.targetIdx r) :=
      ⟨hne, Or.inl ⟨r, rfl, rfl⟩⟩
    exact hstep _ _ hadj hsrc htgt
  · intro hsrc htgt
    have hne : (N.targetIdx r).val ≠ (N.sourceIdx r).val := by
      intro heq
      have hsub : N.targetIdx r = N.sourceIdx r := Subtype.ext heq
      exact hsrc (hsub ▸ htgt)
    have hadj : N.linkageGraph.Adj (N.targetIdx r) (N.sourceIdx r) :=
      ⟨hne, Or.inr ⟨r, rfl, rfl⟩⟩
    have ⟨h1, h2⟩ := hstep _ _ hadj htgt hsrc
    exact ⟨h2, h1⟩

/-- **Cut-pair flux conservation lemma.** For any cut pair `(y, y')` and any reaction flux `α`,
the net flux across the bridge equals minus the cut-pair functional of `∂ α`:
```text
A_{y→y'} − B_{y'→y} = −[∂ α, y→y', y].
``` -/
theorem cutSum_incidenceMap_eq_net_flux (N : Network S) {y y' : N.ComplexIdx}
    (hcut : N.CutPair y y') (α : N.R → ℝ) :
    N.directedFlux α y y' - N.directedFlux α y' y =
      - N.cutSum (N.incidenceMap α) y y' := by
  have hy_mem : y ∈ N.cutComponent y y' := N.self_mem_cutComponent y y'
  have hy'_not : y' ∉ N.cutComponent y y' := by
    intro h; exact hcut.2 (mem_cutComponent.mp h)
  -- Expand cutSum (∂ α) y y' = ∑_{p ∈ W(y)} (∂ α)_p
  have hsum : N.cutSum (N.incidenceMap α) y y' =
      ∑ r : N.R, α r * ((if N.targetIdx r ∈ N.cutComponent y y' then (1 : ℝ) else 0) -
        (if N.sourceIdx r ∈ N.cutComponent y y' then 1 else 0)) := by
    unfold cutSum
    simp_rw [incidenceMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq (N.cutComponent y y') (N.targetIdx r) (fun _ => (1 : ℝ)),
      Finset.sum_ite_eq (N.cutComponent y y') (N.sourceIdx r) (fun _ => (1 : ℝ))]
  -- Simplify each reaction's contribution using cutPair_crossing_endpoints
  have hterm : ∀ r : N.R,
      α r * ((if N.targetIdx r ∈ N.cutComponent y y' then (1 : ℝ) else 0) -
        (if N.sourceIdx r ∈ N.cutComponent y y' then 1 else 0)) =
      (if N.sourceIdx r = y' ∧ N.targetIdx r = y then α r else 0) -
        (if N.sourceIdx r = y ∧ N.targetIdx r = y' then α r else 0) := by
    intro r
    have hcross := N.cutPair_crossing_endpoints hcut r
    by_cases hs : N.sourceIdx r ∈ N.cutComponent y y'
    · by_cases ht : N.targetIdx r ∈ N.cutComponent y y'
      · have hne1 : ¬ (N.sourceIdx r = y' ∧ N.targetIdx r = y) := fun h => hy'_not (h.1 ▸ hs)
        have hne2 : ¬ (N.sourceIdx r = y ∧ N.targetIdx r = y') := fun h => hy'_not (h.2 ▸ ht)
        simp [hs, ht, hne1, hne2]
      · obtain ⟨hsy, hty'⟩ := hcross.1 hs ht
        simp only [hsy, hty', hy_mem, hy'_not, hcut.1.ne, and_self, false_and, ite_true, ite_false]
        ring
    · by_cases ht : N.targetIdx r ∈ N.cutComponent y y'
      · obtain ⟨hsy', hty⟩ := hcross.2 hs ht
        simp only [hsy', hty, hy_mem, hy'_not, hcut.1.ne.symm, and_self, false_and, ite_true, ite_false]
        ring
      · have hne1 : ¬ (N.sourceIdx r = y' ∧ N.targetIdx r = y) := fun h => ht (h.2 ▸ hy_mem)
        have hne2 : ¬ (N.sourceIdx r = y ∧ N.targetIdx r = y') := fun h => hs (h.1 ▸ hy_mem)
        simp [hs, ht, hne1, hne2]
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [directedFlux]
  ring

/-- **Fundamental Feinberg Identity on a cut pair.** If `∂ α = g` and `∂ (θ · α) = M · g` where
`θ_c = exp(⟨c, μ⟩)`, then on every cut pair `(y, y')`:
1. `(θ_y − M) A_{y→y'} = (θ_{y'} − M) B_{y'→y}`, and
2. `(θ_y − θ_{y'}) B_{y'→y} = (θ_y − M) [g, y→y', y]`. -/
theorem feinberg_cutPair_identity (N : Network S) {y y' : N.ComplexIdx}
    (hcut : N.CutPair y y') {α : N.R → ℝ} {g : N.ComplexIdx → ℝ} {μ : S → ℝ} {M : ℝ}
    (hα : N.incidenceMap α = g)
    (hβ : N.incidenceMap (fun r => α r * Real.exp (complexPairing (N.reaction r).source μ)) =
      M • g) :
    (Real.exp (complexPairing y.val μ) - M) * N.directedFlux α y y' =
      (Real.exp (complexPairing y'.val μ) - M) * N.directedFlux α y' y ∧
    (Real.exp (complexPairing y.val μ) - Real.exp (complexPairing y'.val μ)) *
      N.directedFlux α y' y =
      (Real.exp (complexPairing y.val μ) - M) * N.cutSum g y y' := by
  let β : N.R → ℝ := fun r => α r * Real.exp (complexPairing (N.reaction r).source μ)
  have h1 := N.cutSum_incidenceMap_eq_net_flux hcut α
  rw [hα] at h1
  have h2 := N.cutSum_incidenceMap_eq_net_flux hcut β
  rw [hβ] at h2
  have hcut_smul : N.cutSum (M • g) y y' = M * N.cutSum g y y' := by
    simp only [cutSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hcut_smul] at h2
  have hβ_yy' : N.directedFlux β y y' =
      Real.exp (complexPairing y.val μ) * N.directedFlux α y y' := by
    simp only [directedFlux, β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    have hsrc : (N.reaction r).source = y.val := congrArg Subtype.val hr.2.1
    rw [hsrc]; ring
  have hβ_y'y : N.directedFlux β y' y =
      Real.exp (complexPairing y'.val μ) * N.directedFlux α y' y := by
    simp only [directedFlux, β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    have hsrc : (N.reaction r).source = y'.val := congrArg Subtype.val hr.2.1
    rw [hsrc]; ring
  rw [hβ_yy', hβ_y'y] at h2
  constructor
  · linear_combination h2 - M * h1
  · linear_combination h2 - Real.exp (complexPairing y.val μ) * h1

/-- Any directed path from `a ∈ W(y)` to `b ∉ W(y)` across a cut pair `(y, y')` must traverse a
directed reaction `y → y'`. -/
theorem exists_reaction_of_reaches_across_cutPair (N : Network S) {y y' : N.ComplexIdx}
    (hcut : N.CutPair y y') {a b : Complex S} (hreach : N.Reaches a b) :
    ∀ (ha : a ∈ N.complexes) (hb : b ∈ N.complexes),
      ⟨a, ha⟩ ∈ N.cutComponent y y' → ⟨b, hb⟩ ∉ N.cutComponent y y' →
      ∃ r : N.R, N.sourceIdx r = y ∧ N.targetIdx r = y' := by
  induction hreach with
  | refl =>
    intro ha hb hmem hnot
    exact absurd hmem hnot
  | @tail c d _ hcd ih =>
    intro ha hd hamem hdnot
    obtain ⟨r, hsrc, htgt⟩ := hcd
    have hc : c ∈ N.complexes := hsrc ▸ N.source_mem_complexes r
    by_cases hcmem : ⟨c, hc⟩ ∈ N.cutComponent y y'
    · have hsrceq : N.sourceIdx r = ⟨c, hc⟩ := Subtype.ext hsrc
      have htgteq : N.targetIdx r = ⟨d, hd⟩ := Subtype.ext htgt
      have hcross := (N.cutPair_crossing_endpoints hcut r).1 (hsrceq ▸ hcmem) (htgteq ▸ hdnot)
      exact ⟨r, hcross.1, hcross.2⟩
    · exact ih ha hc hamem hcmem

/-- If `(y, y')` is a cut pair and `y` lies in a terminal strong linkage class, then there exists a
directed reaction `y' → y` (hence `directedFlux α y' y > 0` for any positive `α`). -/
theorem exists_reaction_to_terminal_of_cutPair (N : Network S) {y y' : N.ComplexIdx}
    (hcut : N.CutPair y y') (hterm : N.IsTerminalSLC y.val) :
    ∃ r : N.R, N.sourceIdx r = y' ∧ N.targetIdx r = y := by
  rcases hcut.1.2 with ⟨r, hs, ht⟩ | ⟨r, hs, ht⟩
  · -- Reaction `y → y'`; since `y` is terminal, `y'` reaches `y`, hence must cross the bridge.
    have hsl : N.StronglyLinked y.val y'.val := by
      have h := hterm r
      rw [hs, ht] at h
      exact h (StronglyLinked.refl N y.val)
    have hcut' : N.CutPair y' y := hcut.symm
    have hy_not : y ∉ N.cutComponent y' y := by
      intro h; exact hcut'.2 (mem_cutComponent.mp h)
    exact N.exists_reaction_of_reaches_across_cutPair hcut' hsl.2 y'.property y.property
      (N.self_mem_cutComponent y' y) hy_not
  · exact ⟨r, Subtype.ext hs, Subtype.ext ht⟩

/-- Positive fluxes produce strictly positive `directedFlux` whenever a reaction exists. -/
theorem directedFlux_pos_of_exists (N : Network S) {α : N.R → ℝ} (hαpos : ∀ r, 0 < α r)
    {y y' : N.ComplexIdx} (hex : ∃ r : N.R, N.sourceIdx r = y ∧ N.targetIdx r = y') :
    0 < N.directedFlux α y y' := by
  obtain ⟨r₀, hs, ht⟩ := hex
  exact Finset.sum_pos' (fun r _ => (hαpos r).le)
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hs, ht⟩, hαpos r₀⟩

/-! ## 4. Feinberg's Deficiency One Algorithm verdict and Necessity -/

/-- **Feinberg's Deficiency One Algorithm affirms capacity.** There exist a Feinberg confluence
vector `g` (`g ∈ ker Y ⊓ Im ∂`, `g ≠ 0`, `g = ∂ α` for some `α > 0`), a shelf partition `sp`,
and a nonzero stoichiometric-sign-compatible log-ratio `μ` satisfying `sp.imposes g μ`. -/
def FeinbergDOAAffirmsCapacity (N : Network S) : Prop :=
  ∃ g : N.ComplexIdx → ℝ, N.IsFeinbergConfluenceVector g ∧
    ∃ (sp : N.ShelfPartition) (μ : S → ℝ),
      μ ≠ 0 ∧ N.SignCompatibleWithStoich μ ∧ sp.imposes g μ

/-- Every Feinberg DOA certificate also satisfies the weaker `DOAAffirmsCapacity` predicate. -/
theorem doaAffirmsCapacity_of_feinbergDOAAffirmsCapacity {N : Network S}
    (h : N.FeinbergDOAAffirmsCapacity) : N.DOAAffirmsCapacity := by
  obtain ⟨g, hg, sp, μ, hμ0, hsc, himp⟩ := h
  exact ⟨g, hg.isConfluenceVector, hg.2.1, sp, μ, hμ0, hsc, himp⟩

/-- Positive scaling of `g` preserves `sp.imposes g μ`. -/
theorem ShelfPartition.imposes_smul_pos {N : Network S} (sp : N.ShelfPartition)
    {g : N.ComplexIdx → ℝ} {μ : S → ℝ} {c : ℝ} (hc : 0 < c) :
    sp.imposes (c • g) μ ↔ sp.imposes g μ := by
  have hcut : ∀ y y', N.cutSum (c • g) y y' = c * N.cutSum g y y' := fun y y' => by
    simp only [cutSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hpos : ∀ x : ℝ, (0 < c * x ↔ 0 < x) := fun x =>
    ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  have hneg : ∀ x : ℝ, (c * x < 0 ↔ x < 0) := fun x =>
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
  have hzero : ∀ x : ℝ, (c * x = 0 ↔ x = 0) := fun x =>
    ⟨fun h => (mul_eq_zero.mp h).resolve_left hc.ne', fun h => by rw [h, mul_zero]⟩
  simp only [ShelfPartition.imposes, hcut, hpos, hneg, hzero]

/-- **Necessity of Feinberg's Deficiency One Algorithm** (Feinberg 1995b, Theorem 4.1).
Every regular deficiency-one network with the capacity for multiple positive steady states
satisfies `N.FeinbergDOAAffirmsCapacity`. -/
theorem hasMultistationarityCapacity_implies_feinbergDOA (N : Network S)
    (hreg : N.RegularNetwork) (hδ : N.DeficiencyOne)
    (hcap : N.HasMultistationarityCapacity) :
    N.FeinbergDOAAffirmsCapacity := by
  obtain ⟨d⟩ := N.capacity_implies_doaFeasible hcap
  let θ : N.ComplexIdx → ℝ := fun c => Real.exp (complexPairing c.val d.μ)
  let β : N.R → ℝ := fun r => d.α r * θ (N.sourceIdx r)
  let g : N.ComplexIdx → ℝ := N.incidenceMap d.α
  let h : N.ComplexIdx → ℝ := N.incidenceMap β
  have hg_mem : g ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff d.α).mpr d.lower_balance
  have hh_mem : h ∈ N.deficiencySubspace :=
    (N.incidenceMap_mem_deficiencySubspace_iff β).mpr (by simpa [β, θ, sourceIdx] using d.upper_balance)
  have hg0 : g ≠ 0 :=
    N.incidenceMap_ne_zero_of_steadyState_fluxPair d.α_pos d.μ_ne_zero d.sign_compatible
      d.upper_balance
  have hfein : N.IsFeinbergConfluenceVector g := ⟨hg_mem, hg0, d.α, d.α_pos, rfl⟩
  -- Since δ = 1, h = M • g for some scalar M ∈ ℝ
  have hrank : Module.finrank ℝ N.deficiencySubspace = 1 :=
    (N.deficiencyOne_iff_deficiency_eq_one).mp hδ
  have hg_sub : (⟨g, hg_mem⟩ : N.deficiencySubspace) ≠ 0 := fun heq =>
    hg0 (congrArg Subtype.val heq)
  obtain ⟨M, hM⟩ := exists_smul_eq_of_finrank_eq_one hrank hg_sub ⟨h, hh_mem⟩
  have hheq : h = M • g := (congrArg Subtype.val hM).symm
  -- Signed drainage forces θ_c = M on every nonterminal complex c
  let κtilde : RateConstants N := ⟨d.α, d.α_pos⟩
  let v : N.ComplexIdx → ℝ := fun c => θ c - M
  have hvker : N.kineticMap κtilde v = 0 := by
    rw [N.kineticMap_eq_incidenceMap κtilde v]
    have hfun : (fun r => κtilde.k r * v (N.sourceIdx r)) = β - M • d.α := by
      funext r; simp only [κtilde, v, β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, map_sub, map_smul]
    change h - M • g = 0
    rw [hheq, sub_self]
  have hnt : ∀ c : N.ComplexIdx, ¬ N.IsTerminalSLC c.val → θ c = M := by
    intro c hc
    have hv0 := N.kineticMap_eq_zero_of_not_terminal κtilde hvker hc
    exact sub_eq_zero.mp hv0
  -- Define the shelf assignment by comparing θ c against M
  let shelfFn : N.ComplexIdx → Shelf := fun c =>
    if M < θ c then Shelf.upper
    else if θ c < M then Shelf.lower
    else Shelf.middle
  have hshelf_upper : ∀ c, shelfFn c = Shelf.upper ↔ M < θ c := by
    intro c; simp only [shelfFn]
    split_ifs with h1 h2 <;> simp [h1]
  have hshelf_lower : ∀ c, shelfFn c = Shelf.lower ↔ θ c < M := by
    intro c; simp only [shelfFn]
    split_ifs with h1 h2
    · exact ⟨by simp, fun h => absurd (lt_trans h h1) (lt_irrefl _)⟩
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · exact ⟨by simp, fun h => absurd h h2⟩
  have hshelf_middle : ∀ c, shelfFn c = Shelf.middle ↔ θ c = M := by
    intro c; simp only [shelfFn]
    split_ifs with h1 h2
    · exact ⟨by simp, fun h => absurd h h1.ne'⟩
    · exact ⟨by simp, fun h => absurd h h2.ne⟩
    · exact ⟨fun _ => le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ => rfl⟩
  -- Along any single directed reaction within a terminal SLC, shelfFn is preserved
  have hstep_shelf : ∀ (a b : N.ComplexIdx), N.IsTerminalSLC a.val →
      N.DirectlyReacts a.val b.val → shelfFn a = shelfFn b := by
    intro a b haterm ⟨r, hsrc, htgt⟩
    by_cases hab : a = b
    · rw [hab]
    · have hadj : N.linkageGraph.Adj a b :=
        ⟨fun h => hab (Subtype.ext h), Or.inl ⟨r, hsrc, htgt⟩⟩
      have hsl : N.StronglyLinked a.val b.val := by
        have h := haterm r
        rw [hsrc, htgt] at h
        exact h (StronglyLinked.refl N a.val)
      have hcut : N.CutPair a b := hreg.cutPair hadj haterm hsl
      have hid := (N.feinberg_cutPair_identity hcut (α := d.α) (g := g) (μ := d.μ) (M := M)
        rfl hheq).1
      have hApos : 0 < N.directedFlux d.α a b :=
        N.directedFlux_pos_of_exists d.α_pos ⟨r, Subtype.ext hsrc, Subtype.ext htgt⟩
      have hBpos : 0 < N.directedFlux d.α b a :=
        N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut haterm)
      rcases lt_trichotomy M (θ a) with haU | haM | haL
      · have hbU : M < θ b := by nlinarith [hid, hApos, hBpos]
        rw [(hshelf_upper a).mpr haU, (hshelf_upper b).mpr hbU]
      · have hbM : θ b = M := by nlinarith [hid, hApos, hBpos]
        rw [(hshelf_middle a).mpr haM.symm, (hshelf_middle b).mpr hbM]
      · have hbL : θ b < M := by nlinarith [hid, hApos, hBpos]
        rw [(hshelf_lower a).mpr haL, (hshelf_lower b).mpr hbL]
  have hreach_shelf : ∀ {x y : Complex S}, N.Reaches x y →
      ∀ (hx : x ∈ N.complexes) (hy : y ∈ N.complexes),
        N.IsTerminalSLC x → shelfFn ⟨x, hx⟩ = shelfFn ⟨y, hy⟩ := by
    intro x y hreach
    induction hreach with
    | refl => intro hx hy _; rfl
    | @tail w z hxw hwz ih =>
      intro hx hz hxterm
      obtain ⟨r, hs, ht⟩ := hwz
      have hw : w ∈ N.complexes := hs ▸ N.source_mem_complexes r
      have hwterm : N.IsTerminalSLC w := by
        -- Every complex reachable from a terminal complex is strongly linked to it, hence terminal
        have hrec : ∀ {u v : Complex S}, N.Reaches u v → N.IsTerminalSLC u → N.IsTerminalSLC v := by
          intro u v huv
          induction huv with
          | refl => exact id
          | @tail p q _ hpq ih2 =>
            intro huterm
            have hpterm := ih2 huterm
            obtain ⟨r', hs', ht'⟩ := hpq
            have hsl : N.StronglyLinked p q := by
              have h := hpterm r'; rw [hs', ht'] at h; exact h (StronglyLinked.refl N p)
            exact (N.isTerminalSLC_congr hsl).mp hpterm
        exact hrec hxw hxterm
      exact (ih hx hw hxterm).trans (hstep_shelf ⟨w, hw⟩ ⟨z, hz⟩ hwterm ⟨r, hs, ht⟩)
  let sp : N.ShelfPartition :=
    { shelf := shelfFn
      nonterminal_middle := fun c hc => (hshelf_middle c).mpr (hnt c hc)
      sameClass_sameShelf := fun c d' hsl => by
        by_cases hcterm : N.IsTerminalSLC c.val
        · exact hreach_shelf hsl.1 c.property d'.property hcterm
        · have hdterm : ¬ N.IsTerminalSLC d'.val :=
            fun ht => hcterm ((N.isTerminalSLC_congr hsl).mpr ht)
          rw [(hshelf_middle c).mpr (hnt c hcterm), (hshelf_middle d').mpr (hnt d' hdterm)] }
  -- Verify `sp.imposes g d.μ`
  refine ⟨g, hfein, sp, d.μ, d.μ_ne_zero, d.sign_compatible, ?_, ?_, ?_, ?_⟩
  · -- Height comparison
    intro y y' hrank_lt
    have hθlt : θ y' < θ y := by
      cases hsy : sp.shelf y <;> cases hsy' : sp.shelf y' <;>
        simp [hsy, hsy', Shelf.rank] at hrank_lt
      · have h1 := (hshelf_lower y').mp hsy'
        have h2 := (hshelf_middle y).mp hsy
        linarith
      · have h1 := (hshelf_lower y').mp hsy'
        have h2 := (hshelf_upper y).mp hsy
        linarith
      · have h1 := (hshelf_middle y').mp hsy'
        have h2 := (hshelf_upper y).mp hsy
        linarith
    exact Real.exp_lt_exp.mp hθlt
  · -- Middle shelf equality
    intro y y' hy hy'
    have h1 := (hshelf_middle y).mp hy
    have h2 := (hshelf_middle y').mp hy'
    exact Real.exp_injective (h1.trans h2.symm)
  · -- Upper shelf cut-pair orientation
    intro y y' hcut hyU
    have hθy : M < θ y := (hshelf_upper y).mp hyU
    have hyterm : N.IsTerminalSLC y.val := by
      by_contra hnt_y
      have := hnt y hnt_y
      linarith
    have hBpos : 0 < N.directedFlux d.α y' y :=
      N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut hyterm)
    have hid := (N.feinberg_cutPair_identity hcut (α := d.α) (g := g) (μ := d.μ) (M := M)
      rfl hheq).2
    refine ⟨?_, ?_, ?_⟩
    · intro hK
      have hgt : θ y' < θ y := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_lt_exp.mp hgt
    · intro hK
      have hlt : θ y < θ y' := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_lt_exp.mp hlt
    · intro hK
      have heq : θ y = θ y' := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_injective heq
  · -- Lower shelf cut-pair orientation
    intro y y' hcut hyL
    have hθy : θ y < M := (hshelf_lower y).mp hyL
    have hyterm : N.IsTerminalSLC y.val := by
      by_contra hnt_y
      have := hnt y hnt_y
      linarith
    have hBpos : 0 < N.directedFlux d.α y' y :=
      N.directedFlux_pos_of_exists d.α_pos (N.exists_reaction_to_terminal_of_cutPair hcut hyterm)
    have hid := (N.feinberg_cutPair_identity hcut (α := d.α) (g := g) (μ := d.μ) (M := M)
      rfl hheq).2
    refine ⟨?_, ?_, ?_⟩
    · intro hK
      have hlt : θ y < θ y' := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_lt_exp.mp hlt
    · intro hK
      have hgt : θ y' < θ y := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_lt_exp.mp hgt
    · intro hK
      have heq : θ y = θ y' := by nlinarith [hid, hθy, hBpos, hK]
      exact Real.exp_injective heq

/-! ## 5. Tree-partition lemmas and Sufficiency of Feinberg's DOA -/

/-- In a network with one terminal SLC per linkage class, any two linked terminal complexes are
strongly linked. -/
theorem stronglyLinked_of_linked_of_terminal (N : Network S)
    (hone : N.OneTerminalSLCPerLinkageClass) {v w : N.ComplexIdx}
    (hlink : N.Linked v.val w.val) (hv : N.IsTerminalSLC v.val) (hw : N.IsTerminalSLC w.val) :
    N.StronglyLinked v.val w.val := by
  obtain ⟨σ, _, huniq⟩ := hone (N.classOf v)
  have h1 : Quotient.mk N.stronglyLinkedSetoid v = σ :=
    huniq _ ⟨rfl, hv⟩
  have h2 : Quotient.mk N.stronglyLinkedSetoid w = σ := by
    refine huniq _ ⟨?_, hw⟩
    change N.classOf w = N.classOf v
    exact classOf_eq_iff_linked.mpr hlink.symm
  exact Quotient.exact (h1.trans h2.symm)

/-- Terminal neighbors of a terminal complex `v` in the undirected linkage graph. -/
noncomputable def terminalNeighbors (N : Network S) (v : N.ComplexIdx) : Finset N.ComplexIdx :=
  Finset.univ.filter (fun w => N.linkageGraph.Adj v w ∧ N.IsTerminalSLC w.val)

/-- **Lemma G1 (Disjointness of cut components around a terminal vertex).** For distinct terminal
neighbors `w₁, w₂` of `v` in a regular network, `W(w₁, v)` and `W(w₂, v)` are disjoint. -/
theorem disjoint_cutComponent_terminalNeighbors (N : Network S) (hreg : N.RegularNetwork)
    {v w₁ w₂ : N.ComplexIdx} (hv : N.IsTerminalSLC v.val)
    (hw₁ : w₁ ∈ N.terminalNeighbors v) (hw₂ : w₂ ∈ N.terminalNeighbors v) (hne : w₁ ≠ w₂) :
    Disjoint (N.cutComponent w₁ v) (N.cutComponent w₂ v) := by
  rw [terminalNeighbors, Finset.mem_filter] at hw₁ hw₂
  have hsl₁ : N.StronglyLinked v.val w₁.val :=
    N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
      ((linked_iff_reachable N v w₁).mpr hw₁.2.1.reachable) hv hw₁.2.2
  have hsl₂ : N.StronglyLinked v.val w₂.val :=
    N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
      ((linked_iff_reachable N v w₂).mpr hw₂.2.1.reachable) hv hw₂.2.2
  have hcut₁ : N.CutPair v w₁ := hreg.cutPair hw₁.2.1 hv hsl₁
  have hcut₂ : N.CutPair v w₂ := hreg.cutPair hw₂.2.1 hv hsl₂
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_cutComponent, deleteEdges_swap] at hu₁ hu₂
  -- `hu₂` gives a walk `P` from `w₂` to `u` in `G - s(v, w₂)`
  obtain ⟨P⟩ := hu₂
  by_cases hedge : s(v, w₁) ∈ P.edges
  · -- If `P` uses `s(v, w₁)`, then `v ∈ P.support`, contradicting `CutPair v w₂`
    have hv_sup : v ∈ P.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges P hedge
    have hreach_w2_v : (N.linkageGraph.deleteEdges {s(v, w₂)}).Reachable w₂ v :=
      ⟨P.takeUntil v hv_sup⟩
    exact hcut₂.2 hreach_w2_v.symm
  · -- Otherwise `P` is a walk in `G - s(v, w₁)` from `w₂` to `u`, and `s(v, w₂)` is in `G - s(v, w₁)`
    have hsub : ∀ e ∈ P.edges, e ∈ (N.linkageGraph.deleteEdges {s(v, w₁)}).edgeSet := by
      intro e he
      have hG : e ∈ N.linkageGraph.edgeSet :=
        SimpleGraph.edgeSet_mono (N.linkageGraph.deleteEdges_le _) (P.edges_subset_edgeSet he)
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
      exact ⟨hG, fun hmem => hedge (by simpa using hmem ▸ he)⟩
    have hreach_w2_u : (N.linkageGraph.deleteEdges {s(v, w₁)}).Reachable w₂ u :=
      ⟨P.transfer (N.linkageGraph.deleteEdges {s(v, w₁)}) (fun e he => hsub e he)⟩
    have hedge_vw2 : (N.linkageGraph.deleteEdges {s(v, w₁)}).Adj v w₂ := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hw₂.2.1, ?_⟩
      intro heq
      have hsym : s(v, w₂) = s(v, w₁) := by simpa using heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2.symm
      · exact hw₁.2.1.ne h1
    have hreach_v_u : (N.linkageGraph.deleteEdges {s(v, w₁)}).Reachable v u :=
      hedge_vw2.reachable.trans hreach_w2_u
    exact hcut₁.2 (hreach_v_u.trans hu₁.symm)

/-- The non-branching neighborhood `U_v := L(v) \ ⋃_{w ∈ N_T(v)} W(w, v)` around a terminal
complex `v`. -/
noncomputable def terminalCore (N : Network S) (v : N.ComplexIdx) : Finset N.ComplexIdx :=
  N.linkageClassFinset v \ (N.terminalNeighbors v).biUnion (fun w => N.cutComponent w v)

/-- `v` itself always lies in `terminalCore v`. -/
theorem self_mem_terminalCore (N : Network S) (hreg : N.RegularNetwork)
    {v : N.ComplexIdx} (hv : N.IsTerminalSLC v.val) :
    v ∈ N.terminalCore v := by
  rw [terminalCore, Finset.mem_sdiff]
  refine ⟨by simp [linkageClassFinset], ?_⟩
  rw [Finset.mem_biUnion]
  rintro ⟨w, hw, hvw⟩
  rw [terminalNeighbors, Finset.mem_filter] at hw
  have hsl : N.StronglyLinked v.val w.val :=
    N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
      ((linked_iff_reachable N v w).mpr hw.2.1.reachable) hv hw.2.2
  have hcut : N.CutPair v w := hreg.cutPair hw.2.1 hv hsl
  rw [mem_cutComponent, deleteEdges_swap] at hvw
  exact hcut.2 hvw.symm

/-- **Lemma G2 (Every complex in `terminalCore v \ {v}` is nonterminal).** -/
theorem not_terminal_of_mem_terminalCore_ne (N : Network S) (hreg : N.RegularNetwork)
    {v u : N.ComplexIdx} (hv : N.IsTerminalSLC v.val)
    (hu : u ∈ N.terminalCore v) (huv : u ≠ v) :
    ¬ N.IsTerminalSLC u.val := by
  intro huterm
  rw [terminalCore, Finset.mem_sdiff] at hu
  have huL : N.Linked v.val u.val := by
    rw [linkageClassFinset, Finset.mem_filter] at hu
    exact (classOf_eq_iff_linked.mp hu.1.2).symm
  have hsl : N.StronglyLinked v.val u.val :=
    N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass huL hv huterm
  -- Directed reachability from `v` to `u` inside the terminal SLC gives a simple graph walk
  -- inside the terminal SLC; taking the suffix after the last visit to `v` gives a neighbor `w ∈ N_T(v)`
  -- and a walk from `w` to `u` avoiding `v` (hence avoiding `s(v, w)`).
  have hex_path : ∀ {a b : Complex S}, N.Reaches a b →
      ∀ (ha : a ∈ N.complexes) (hb : b ∈ N.complexes),
        N.IsTerminalSLC a → (⟨a, ha⟩ : N.ComplexIdx) ≠ ⟨b, hb⟩ →
        ∃ w : N.ComplexIdx, N.linkageGraph.Adj (⟨a, ha⟩ : N.ComplexIdx) w ∧ N.IsTerminalSLC w.val ∧
          (N.linkageGraph.deleteEdges {s((⟨a, ha⟩ : N.ComplexIdx), w)}).Reachable w
            (⟨b, hb⟩ : N.ComplexIdx) := by
    intro a b hreach
    induction hreach with
    | refl => intro ha hb _ hne; exact absurd rfl hne
    | @tail c d hac hcd ih =>
      intro ha hd haterm hne_ad
      obtain ⟨r, hsrc, htgt⟩ := hcd
      have hc : c ∈ N.complexes := hsrc ▸ N.source_mem_complexes r
      by_cases hac_eq : (⟨a, ha⟩ : N.ComplexIdx) = ⟨c, hc⟩
      · have hadj : N.linkageGraph.Adj (⟨a, ha⟩ : N.ComplexIdx) (⟨d, hd⟩ : N.ComplexIdx) := by
          refine ⟨fun h => hne_ad (Subtype.ext h), ?_⟩
          have ha_c : a = c := congrArg Subtype.val hac_eq
          exact Or.inl ⟨r, ha_c ▸ hsrc, htgt⟩
        have hdterm : N.IsTerminalSLC d := by
          have ha_c : a = c := congrArg Subtype.val hac_eq
          have hsrc' : (N.reaction r).source = a := hsrc.trans ha_c.symm
          have h := haterm r
          rw [hsrc', htgt] at h
          exact (N.isTerminalSLC_congr (h (StronglyLinked.refl N a))).mp haterm
        exact ⟨⟨d, hd⟩, hadj, hdterm, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨w, hadj_aw, hwterm, hreach_wc⟩ := ih ha hc haterm hac_eq
        by_cases hcd_eq : (⟨c, hc⟩ : N.ComplexIdx) = ⟨d, hd⟩
        · exact ⟨w, hadj_aw, hwterm, hcd_eq ▸ hreach_wc⟩
        · have hadj_cd : N.linkageGraph.Adj (⟨c, hc⟩ : N.ComplexIdx) (⟨d, hd⟩ : N.ComplexIdx) :=
            ⟨fun h => hcd_eq (Subtype.ext h), Or.inl ⟨r, hsrc, htgt⟩⟩
          have hedge_ne :
              s((⟨c, hc⟩ : N.ComplexIdx), (⟨d, hd⟩ : N.ComplexIdx)) ≠
                s((⟨a, ha⟩ : N.ComplexIdx), w) := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hac_eq h1.symm
            · exact hne_ad h2.symm
          have hstep :
              (N.linkageGraph.deleteEdges {s((⟨a, ha⟩ : N.ComplexIdx), w)}).Adj
                (⟨c, hc⟩ : N.ComplexIdx) (⟨d, hd⟩ : N.ComplexIdx) := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hadj_cd, by simpa using hedge_ne⟩
          exact ⟨w, hadj_aw, hwterm, hreach_wc.trans hstep.reachable⟩
  obtain ⟨w, hadj_vw, hwterm, hreach_wu⟩ := hex_path hsl.1 v.property u.property hv huv.symm
  have hw_mem : w ∈ N.terminalNeighbors v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj_vw, hwterm⟩
  have hu_mem : u ∈ N.cutComponent w v := by
    rw [mem_cutComponent, deleteEdges_swap]; exact hreach_wu
  exact hu.2 (Finset.mem_biUnion.mpr ⟨w, hw_mem, hu_mem⟩)

/-- **Lemma G3 (Boundary flux conservation on `terminalCore v`).** For any terminal complex `v` in
a regular network and any flux `f : N.R → ℝ`,
```text
∑_{p ∈ terminalCore v} (∂ f)_p = ∑_{w ∈ terminalNeighbors v} (A_{w→v} − A_{v→w}).
``` -/
theorem sum_terminalCore_incidenceMap (N : Network S) (hreg : N.RegularNetwork)
    {v : N.ComplexIdx} (hv : N.IsTerminalSLC v.val) (f : N.R → ℝ) :
    ∑ p ∈ N.terminalCore v, N.incidenceMap f p =
      ∑ w ∈ N.terminalNeighbors v, (N.directedFlux f w v - N.directedFlux f v w) := by
  have hdisj : (N.terminalNeighbors v : Set N.ComplexIdx).PairwiseDisjoint
      (fun w => N.cutComponent w v) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact N.disjoint_cutComponent_terminalNeighbors hreg hv hw₁ hw₂ hne
  have hsub : (N.terminalNeighbors v).biUnion (fun w => N.cutComponent w v) ⊆
      N.linkageClassFinset v := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨w, hw, hpw⟩ := hp
    rw [terminalNeighbors, Finset.mem_filter] at hw
    have hcls : N.classOf w = N.classOf v :=
      classOf_eq_iff_linked.mpr ((linked_iff_reachable N v w).mpr hw.2.1.reachable).symm
    have hmem := N.cutComponent_subset_linkageClass w v hpw
    rwa [linkageClassFinset, hcls] at hmem
  have hsplit : ∑ p ∈ N.terminalCore v, N.incidenceMap f p +
      ∑ p ∈ (N.terminalNeighbors v).biUnion (fun w => N.cutComponent w v), N.incidenceMap f p =
      ∑ p ∈ N.linkageClassFinset v, N.incidenceMap f p :=
    Finset.sum_sdiff hsub
  have hzero : ∑ p ∈ N.linkageClassFinset v, N.incidenceMap f p = 0 :=
    N.sum_linkageClass_eq_zero ⟨f, rfl⟩ v
  have hbi : ∑ p ∈ (N.terminalNeighbors v).biUnion (fun w => N.cutComponent w v),
      N.incidenceMap f p =
      ∑ w ∈ N.terminalNeighbors v, N.cutSum (N.incidenceMap f) w v := by
    rw [Finset.sum_biUnion hdisj]
    rfl
  rw [hzero, hbi] at hsplit
  have hterm : ∑ w ∈ N.terminalNeighbors v, N.cutSum (N.incidenceMap f) w v =
      ∑ w ∈ N.terminalNeighbors v, (N.directedFlux f v w - N.directedFlux f w v) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [terminalNeighbors, Finset.mem_filter] at hw
    have hsl : N.StronglyLinked v.val w.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N v w).mpr hw.2.1.reachable) hv hw.2.2
    have hcut : N.CutPair w v := (hreg.cutPair hw.2.1 hv hsl).symm
    have hnet := N.cutSum_incidenceMap_eq_net_flux hcut f
    linarith
  rw [hterm] at hsplit
  have hneg : ∑ w ∈ N.terminalNeighbors v, (N.directedFlux f w v - N.directedFlux f v w) =
      - ∑ w ∈ N.terminalNeighbors v, (N.directedFlux f v w - N.directedFlux f w v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  linarith

/-- Same partition identity applied directly to any confluence vector `g ∈ Im ∂`. -/
theorem sum_terminalCore_confluence (N : Network S) (hreg : N.RegularNetwork)
    {v : N.ComplexIdx} (hv : N.IsTerminalSLC v.val)
    {g : N.ComplexIdx → ℝ} (hg : N.IsConfluenceVector g) :
    ∑ p ∈ N.terminalCore v, g p =
      ∑ w ∈ N.terminalNeighbors v, N.cutSum g v w := by
  have hdisj : (N.terminalNeighbors v : Set N.ComplexIdx).PairwiseDisjoint
      (fun w => N.cutComponent w v) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact N.disjoint_cutComponent_terminalNeighbors hreg hv hw₁ hw₂ hne
  have hsub : (N.terminalNeighbors v).biUnion (fun w => N.cutComponent w v) ⊆
      N.linkageClassFinset v := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨w, hw, hpw⟩ := hp
    rw [terminalNeighbors, Finset.mem_filter] at hw
    have hcls : N.classOf w = N.classOf v :=
      classOf_eq_iff_linked.mpr ((linked_iff_reachable N v w).mpr hw.2.1.reachable).symm
    have hmem := N.cutComponent_subset_linkageClass w v hpw
    rwa [linkageClassFinset, hcls] at hmem
  have hsplit := Finset.sum_sdiff (f := g) hsub
  rw [N.sum_linkageClass_eq_zero hg v, Finset.sum_biUnion hdisj] at hsplit
  have hanti : ∑ w ∈ N.terminalNeighbors v, ∑ p ∈ N.cutComponent w v, g p =
      - ∑ w ∈ N.terminalNeighbors v, N.cutSum g v w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [terminalNeighbors, Finset.mem_filter] at hw
    have hsl : N.StronglyLinked v.val w.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N v w).mpr hw.2.1.reachable) hv hw.2.2
    have hcut : N.CutPair v w := hreg.cutPair hw.2.1 hv hsl
    have ha := N.cutSum_antisymm hg hcut
    change ∑ p ∈ N.cutComponent w v, g p = - N.cutSum g v w
    change N.cutSum g v w = - ∑ p ∈ N.cutComponent w v, g p at ha
    linarith
  unfold terminalCore
  linarith

/-- Separating threshold `M > 0` for a shelf partition satisfying `sp.imposes g μ`. -/
theorem exists_shelf_threshold (N : Network S) (sp : N.ShelfPartition)
    {g : N.ComplexIdx → ℝ} {μ : S → ℝ} (himp : sp.imposes g μ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ c : N.ComplexIdx, sp.shelf c = Shelf.upper → M < Real.exp (complexPairing c.val μ)) ∧
      (∀ c : N.ComplexIdx, sp.shelf c = Shelf.middle → Real.exp (complexPairing c.val μ) = M) ∧
      (∀ c : N.ComplexIdx, sp.shelf c = Shelf.lower → Real.exp (complexPairing c.val μ) < M) := by
  let θ : N.ComplexIdx → ℝ := fun c => Real.exp (complexPairing c.val μ)
  by_cases hmid : ∃ c₀ : N.ComplexIdx, sp.shelf c₀ = Shelf.middle
  · obtain ⟨c₀, hc₀⟩ := hmid
    refine ⟨θ c₀, Real.exp_pos _, ?_, ?_, ?_⟩
    · intro c hc
      exact Real.exp_lt_exp.mpr (himp.1 c c₀ (by simp [hc, hc₀, Shelf.rank]))
    · intro c hc
      exact congrArg Real.exp (himp.2.1 c c₀ hc hc₀)
    · intro c hc
      exact Real.exp_lt_exp.mpr (himp.1 c₀ c (by simp [hc, hc₀, Shelf.rank]))
  · push Not at hmid
    let U := Finset.univ.filter (fun c : N.ComplexIdx => sp.shelf c = Shelf.upper)
    let L := Finset.univ.filter (fun c : N.ComplexIdx => sp.shelf c = Shelf.lower)
    by_cases hU : U.Nonempty
    · by_cases hL : L.Nonempty
      · obtain ⟨u₀, hu₀mem, hu₀min⟩ := Finset.exists_min_image U (fun c => complexPairing c.val μ) hU
        obtain ⟨l₀, hl₀mem, hl₀max⟩ := Finset.exists_max_image L (fun c => complexPairing c.val μ) hL
        have hu₀ : sp.shelf u₀ = Shelf.upper := (Finset.mem_filter.mp hu₀mem).2
        have hl₀ : sp.shelf l₀ = Shelf.lower := (Finset.mem_filter.mp hl₀mem).2
        have hlt : complexPairing l₀.val μ < complexPairing u₀.val μ :=
          himp.1 u₀ l₀ (by simp [hu₀, hl₀, Shelf.rank])
        let m : ℝ := (complexPairing l₀.val μ + complexPairing u₀.val μ) / 2
        refine ⟨Real.exp m, Real.exp_pos m, ?_, fun c hc => absurd hc (hmid c), ?_⟩
        · intro c hc
          have hle : complexPairing u₀.val μ ≤ complexPairing c.val μ :=
            hu₀min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
          exact Real.exp_lt_exp.mpr (by dsimp [m]; linarith)
        · intro c hc
          have hle : complexPairing c.val μ ≤ complexPairing l₀.val μ :=
            hl₀max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
          exact Real.exp_lt_exp.mpr (by dsimp [m]; linarith)
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        obtain ⟨u₀, hu₀mem, hu₀min⟩ := Finset.exists_min_image U (fun c => complexPairing c.val μ) hU
        refine ⟨Real.exp (complexPairing u₀.val μ - 1), Real.exp_pos _, ?_,
          fun c hc => absurd hc (hmid c), ?_⟩
        · intro c hc
          have hle : complexPairing u₀.val μ ≤ complexPairing c.val μ :=
            hu₀min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
          exact Real.exp_lt_exp.mpr (by linarith)
        · intro c hc
          have hmem : c ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          rw [hL] at hmem; exact absurd hmem (Finset.notMem_empty c)
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      by_cases hL : L.Nonempty
      · obtain ⟨l₀, hl₀mem, hl₀max⟩ := Finset.exists_max_image L (fun c => complexPairing c.val μ) hL
        refine ⟨Real.exp (complexPairing l₀.val μ + 1), Real.exp_pos _, ?_,
          fun c hc => absurd hc (hmid c), ?_⟩
        · intro c hc
          have hmem : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          rw [hU] at hmem; exact absurd hmem (Finset.notMem_empty c)
        · intro c hc
          have hle : complexPairing c.val μ ≤ complexPairing l₀.val μ :=
            hl₀max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
          exact Real.exp_lt_exp.mpr (by linarith)
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        refine ⟨1, one_pos, ?_, fun c hc => absurd hc (hmid c), ?_⟩
        · intro c hc
          have hmem : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          rw [hU] at hmem; exact absurd hmem (Finset.notMem_empty c)
        · intro c hc
          have hmem : c ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          rw [hL] at hmem; exact absurd hmem (Finset.notMem_empty c)

/-- **Sufficiency of Feinberg's Deficiency One Algorithm** (Feinberg 1995b, Theorem 4.2).
For any regular network, `N.FeinbergDOAAffirmsCapacity` implies `N.HasMultistationarityCapacity`.
(Note: sufficiency does not even require `δ = 1` once a Feinberg confluence vector `g` is given!) -/
theorem feinbergDOA_implies_hasMultistationarityCapacity (N : Network S)
    (hreg : N.RegularNetwork) (hdoa : N.FeinbergDOAAffirmsCapacity) :
    N.HasMultistationarityCapacity := by
  obtain ⟨g, ⟨hg_mem, hg0, α₀, hα₀pos, hα₀eq⟩, sp, μ, hμ0, hsc, himp⟩ := hdoa
  have hg_conf : N.IsConfluenceVector g := (Submodule.mem_inf.mp hg_mem).2
  have hg_ker : g ∈ LinearMap.ker N.complexMap := (Submodule.mem_inf.mp hg_mem).1
  obtain ⟨M, hMpos, hU, hMid, hL⟩ := N.exists_shelf_threshold sp himp
  let θ : N.ComplexIdx → ℝ := fun c => Real.exp (complexPairing c.val μ)
  -- Closed-form bridge flux A(y, y') across a terminal cut pair (y, y')
  let A : N.ComplexIdx → N.ComplexIdx → ℝ := fun y y' =>
    let K := N.cutSum g y y'
    if sp.shelf y = Shelf.middle then 1 + |K| - K / 2
    else if K = 0 then 1
    else (θ y' - M) / (θ y - θ y') * K
  -- Check positivity and lower/upper balance of A on every terminal cut pair (y, y')
  have hA_props : ∀ y y' : N.ComplexIdx,
      N.IsTerminalSLC y.val → N.IsTerminalSLC y'.val → N.linkageGraph.Adj y y' →
      0 < A y y' ∧
      A y y' - A y' y = - N.cutSum g y y' ∧
      θ y * A y y' - θ y' * A y' y = - M * N.cutSum g y y' := by
    intro y y' hyterm hy'term hadj
    have hsl : N.StronglyLinked y.val y'.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N y y').mpr hadj.reachable) hyterm hy'term
    have hcut : N.CutPair y y' := hreg.cutPair hadj hyterm hsl
    have hshelf_eq : sp.shelf y' = sp.shelf y := sp.sameClass_sameShelf y' y hsl.symm
    have hKsym : N.cutSum g y' y = - N.cutSum g y y' := by
      have := N.cutSum_antisymm hg_conf hcut; linarith
    set K := N.cutSum g y y'
    cases hsy : sp.shelf y with
    | middle =>
      have hsy' : sp.shelf y' = Shelf.middle := hshelf_eq.trans hsy
      have hθy : θ y = M := hMid y hsy
      have hθy' : θ y' = M := hMid y' hsy'
      have hAy : A y y' = 1 + |K| - K / 2 := by simp [A, hsy, K]
      have hAy' : A y' y = 1 + |K| + K / 2 := by
        simp only [A, hsy', hKsym, abs_neg, ite_true]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hAy]; linarith [le_abs_self K, abs_nonneg K]
      · rw [hAy, hAy']; ring
      · rw [hAy, hAy', hθy, hθy']; ring
    | upper =>
      have hsy' : sp.shelf y' = Shelf.upper := hshelf_eq.trans hsy
      have hθy : M < θ y := hU y hsy
      have hθy' : M < θ y' := hU y' hsy'
      have hrules := himp.2.2.1 y y' hcut hsy
      by_cases hK0 : K = 0
      · have hK'0 : N.cutSum g y' y = 0 := by rw [hKsym, hK0, neg_zero]
        have hpeq : complexPairing y.val μ = complexPairing y'.val μ := hrules.2.2 hK0
        have hθeq : θ y = θ y' := congrArg Real.exp hpeq
        have hAy : A y y' = 1 := by simp [A, hsy, K, hK0]
        have hAy' : A y' y = 1 := by simp [A, hsy', hK'0]
        refine ⟨by rw [hAy]; exact one_pos, by rw [hAy, hAy', hK0]; ring,
          by rw [hAy, hAy', hK0, hθeq]; ring⟩
      · have hnegK0 : -K ≠ 0 := neg_ne_zero.mpr hK0
        have hAy : A y y' = (θ y' - M) / (θ y - θ y') * K := by simp [A, hsy, K, hK0]
        have hAy' : A y' y = (θ y - M) / (θ y - θ y') * K := by
          have hden : θ y - θ y' ≠ 0 := by
            rcases lt_or_gt_of_ne hK0 with hKn | hKp
            · exact ne_of_lt (sub_neg.mpr (Real.exp_lt_exp.mpr (hrules.2.1 hKn)))
            · exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (hrules.1 hKp)))
          have hden' : θ y' - θ y ≠ 0 := by intro h0; exact hden (by linarith)
          change (if sp.shelf y' = Shelf.middle then _ else if N.cutSum g y' y = 0 then 1
            else (θ y - M) / (θ y' - θ y) * N.cutSum g y' y) = _
          rw [hsy', hKsym, ite_eq_right (by simp), ite_eq_right hnegK0]
          field_simp [hden, hden']
          ring
        have hfrac_pos : 0 < K / (θ y - θ y') := by
          rcases lt_or_gt_of_ne hK0 with hKn | hKp
          · exact div_pos_of_neg_of_neg hKn (sub_neg.mpr (Real.exp_lt_exp.mpr (hrules.2.1 hKn)))
          · exact div_pos hKp (sub_pos.mpr (Real.exp_lt_exp.mpr (hrules.1 hKp)))
        have hden : θ y - θ y' ≠ 0 := by
          intro h0; rw [h0, div_zero] at hfrac_pos; exact lt_irrefl 0 hfrac_pos
        refine ⟨?_, ?_, ?_⟩
        · rw [hAy]
          have : (θ y' - M) / (θ y - θ y') * K = (θ y' - M) * (K / (θ y - θ y')) := by ring
          rw [this]; exact mul_pos (sub_pos.mpr hθy') hfrac_pos
        · rw [hAy, hAy']; field_simp [hden]; ring
        · rw [hAy, hAy']; field_simp [hden]; ring
    | lower =>
      have hsy' : sp.shelf y' = Shelf.lower := hshelf_eq.trans hsy
      have hθy : θ y < M := hL y hsy
      have hθy' : θ y' < M := hL y' hsy'
      have hrules := himp.2.2.2 y y' hcut hsy
      by_cases hK0 : K = 0
      · have hK'0 : N.cutSum g y' y = 0 := by rw [hKsym, hK0, neg_zero]
        have hpeq : complexPairing y.val μ = complexPairing y'.val μ := hrules.2.2 hK0
        have hθeq : θ y = θ y' := congrArg Real.exp hpeq
        have hAy : A y y' = 1 := by simp [A, hsy, K, hK0]
        have hAy' : A y' y = 1 := by simp [A, hsy', hK'0]
        refine ⟨by rw [hAy]; exact one_pos, by rw [hAy, hAy', hK0]; ring,
          by rw [hAy, hAy', hK0, hθeq]; ring⟩
      · have hnegK0 : -K ≠ 0 := neg_ne_zero.mpr hK0
        have hAy : A y y' = (θ y' - M) / (θ y - θ y') * K := by simp [A, hsy, K, hK0]
        have hAy' : A y' y = (θ y - M) / (θ y - θ y') * K := by
          have hden : θ y - θ y' ≠ 0 := by
            rcases lt_or_gt_of_ne hK0 with hKn | hKp
            · exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (hrules.2.1 hKn)))
            · exact ne_of_lt (sub_neg.mpr (Real.exp_lt_exp.mpr (hrules.1 hKp)))
          have hden' : θ y' - θ y ≠ 0 := by intro h0; exact hden (by linarith)
          change (if sp.shelf y' = Shelf.middle then _ else if N.cutSum g y' y = 0 then 1
            else (θ y - M) / (θ y' - θ y) * N.cutSum g y' y) = _
          rw [hsy', hKsym, ite_eq_right (by simp), ite_eq_right hnegK0]
          field_simp [hden, hden']
          ring
        have hfrac_neg : K / (θ y - θ y') < 0 := by
          rcases lt_or_gt_of_ne hK0 with hKn | hKp
          · exact div_neg_of_neg_of_pos hKn (sub_pos.mpr (Real.exp_lt_exp.mpr (hrules.2.1 hKn)))
          · exact div_neg_of_pos_of_neg hKp (sub_neg.mpr (Real.exp_lt_exp.mpr (hrules.1 hKp)))
        have hden : θ y - θ y' ≠ 0 := by
          intro h0; rw [h0, div_zero] at hfrac_neg; exact lt_irrefl 0 hfrac_neg
        refine ⟨?_, ?_, ?_⟩
        · rw [hAy]
          have : (θ y' - M) / (θ y - θ y') * K = (θ y' - M) * (K / (θ y - θ y')) := by ring
          rw [this]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hθy') hfrac_neg
        · rw [hAy, hAy']; field_simp [hden]; ring
        · rw [hAy, hAy']; field_simp [hden]; ring
  -- Multiplicity of directed reactions from y to y'
  let mult : N.ComplexIdx → N.ComplexIdx → ℕ := fun y y' =>
    (Finset.univ.filter (fun r : N.R => N.sourceIdx r = y ∧ N.targetIdx r = y')).card
  -- Construct the global positive flux α
  let α : N.R → ℝ := fun r =>
    if N.IsTerminalSLC (N.sourceIdx r).val ∧ N.sourceIdx r ≠ N.targetIdx r then
      A (N.sourceIdx r) (N.targetIdx r) / (mult (N.sourceIdx r) (N.targetIdx r) : ℝ)
    else α₀ r
  let β : N.R → ℝ := fun r => α r * θ (N.sourceIdx r)
  -- Step 1: α is strictly positive on every reaction
  have hαpos : ∀ r : N.R, 0 < α r := by
    intro r
    simp only [α]
    split_ifs with h
    · obtain ⟨hsrc_term, hne⟩ := h
      have htgt_sl : N.StronglyLinked (N.sourceIdx r).val (N.targetIdx r).val :=
        hsrc_term r (StronglyLinked.refl N (N.sourceIdx r).val)
      have htgt_term : N.IsTerminalSLC (N.targetIdx r).val :=
        (N.isTerminalSLC_congr htgt_sl).mp hsrc_term
      have hadj : N.linkageGraph.Adj (N.sourceIdx r) (N.targetIdx r) :=
        ⟨fun heq => hne (Subtype.ext heq), Or.inl ⟨r, rfl, rfl⟩⟩
      have hApos := (hA_props (N.sourceIdx r) (N.targetIdx r) hsrc_term htgt_term hadj).1
      have hcard_pos : 0 < mult (N.sourceIdx r) (N.targetIdx r) :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl, rfl⟩⟩
      exact div_pos hApos (Nat.cast_pos.mpr hcard_pos)
    · exact hα₀pos r
  -- Step 2: directedFlux α y y' = A y y' on every terminal adjacent pair (y, y')
  have hdir_α : ∀ y y' : N.ComplexIdx,
      N.IsTerminalSLC y.val → N.IsTerminalSLC y'.val → N.linkageGraph.Adj y y' →
      N.directedFlux α y y' = A y y' := by
    intro y y' hyterm hy'term hadj
    have hsl : N.StronglyLinked y.val y'.val :=
      N.stronglyLinked_of_linked_of_terminal hreg.oneTerminalSLCPerLinkageClass
        ((linked_iff_reachable N y y').mpr hadj.reachable) hyterm hy'term
    have hcut : N.CutPair y y' := hreg.cutPair hadj hyterm hsl
    have hex := N.exists_reaction_to_terminal_of_cutPair hcut.symm hy'term
    have hcard_pos : 0 < mult y y' := by
      obtain ⟨r₀, hs, ht⟩ := hex
      exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hs, ht⟩⟩
    have hne : y ≠ y' := hadj.ne
    simp only [directedFlux]
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : N.R => N.sourceIdx r = y ∧ N.targetIdx r = y'),
        α r = A y y' / (mult y y' : ℝ) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      simp only [α, hr.2.1, hr.2.2, hyterm, hne, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hmne : (mult y y' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    change (mult y y' : ℝ) * (A y y' / (mult y y' : ℝ)) = A y y'
    exact mul_div_cancel₀ _ hmne
  have hdir_β : ∀ y y' : N.ComplexIdx,
      N.IsTerminalSLC y.val → N.IsTerminalSLC y'.val → N.linkageGraph.Adj y y' →
      N.directedFlux β y y' = θ y * A y y' := by
    intro y y' hyterm hy'term hadj
    have h1 : N.directedFlux β y y' = θ y * N.directedFlux α y y' := by
      simp only [directedFlux, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      rw [hr.2.1]; ring
    rw [h1, hdir_α y y' hyterm hy'term hadj]
  -- Step 3: On every nonterminal complex p, (∂ α)_p = g_p and (∂ β)_p = M * g_p
  have hnt_bal : ∀ p : N.ComplexIdx, ¬ N.IsTerminalSLC p.val →
      N.incidenceMap α p = g p ∧ N.incidenceMap β p = M * g p := by
    intro p hp
    have hα_agree : ∀ r : N.R, (N.targetIdx r = p ∨ N.sourceIdx r = p) →
        α r = α₀ r ∧ θ (N.sourceIdx r) = M := by
      intro r hinc
      have hsrc_nt : ¬ N.IsTerminalSLC (N.sourceIdx r).val := by
        intro hst
        rcases hinc with ht | hs
        · have hsl : N.StronglyLinked (N.sourceIdx r).val p.val := by
            have := hst r (StronglyLinked.refl N (N.sourceIdx r).val)
            rwa [← ht]
          exact hp ((N.isTerminalSLC_congr hsl).mp hst)
        · exact hp (hs ▸ hst)
      refine ⟨by simp [α, hsrc_nt], hMid (N.sourceIdx r) (sp.nonterminal_middle _ hsrc_nt)⟩
    have hαp : N.incidenceMap α p = g p := by
      rw [← hα₀eq]
      simp only [incidenceMap_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hinc : N.targetIdx r = p ∨ N.sourceIdx r = p
      · rw [(hα_agree r hinc).1]
      · push Not at hinc
        simp [hinc.1, hinc.2]
    have hβp : N.incidenceMap β p = M * g p := by
      rw [← hα₀eq]
      simp only [incidenceMap_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hinc : N.targetIdx r = p ∨ N.sourceIdx r = p
      · obtain ⟨h1, h2⟩ := hα_agree r hinc
        simp only [β, h1, h2]; ring
      · push Not at hinc
        simp [hinc.1, hinc.2]
    exact ⟨hαp, hβp⟩
  -- Step 4: On every terminal complex v, (∂ α)_v = g_v and (∂ β)_v = M * g_v
  have hdα : N.incidenceMap α = g := by
    funext v
    by_cases hv : N.IsTerminalSLC v.val
    · have h1 := N.sum_terminalCore_incidenceMap hreg hv α
      have h2 := N.sum_terminalCore_confluence hreg hv hg_conf
      have hrhs : ∑ w ∈ N.terminalNeighbors v, (N.directedFlux α w v - N.directedFlux α v w) =
          ∑ w ∈ N.terminalNeighbors v, N.cutSum g v w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [terminalNeighbors, Finset.mem_filter] at hw
        have hp := hA_props v w hv hw.2.2 hw.2.1
        rw [hdir_α w v hw.2.2 hv hw.2.1.symm, hdir_α v w hv hw.2.2 hw.2.1]
        linarith [hp.2.1]
      have htot : ∑ p ∈ N.terminalCore v, N.incidenceMap α p = ∑ p ∈ N.terminalCore v, g p := by
        rw [h1, hrhs, h2]
      have hv_mem : v ∈ N.terminalCore v := N.self_mem_terminalCore hreg hv
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem] at htot
      have herase : ∑ p ∈ (N.terminalCore v).erase v, N.incidenceMap α p =
          ∑ p ∈ (N.terminalCore v).erase v, g p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_erase] at hp
        exact (hnt_bal p (N.not_terminal_of_mem_terminalCore_ne hreg hv hp.2 hp.1)).1
      linarith
    · exact (hnt_bal v hv).1
  have hdβ : N.incidenceMap β = M • g := by
    funext v
    by_cases hv : N.IsTerminalSLC v.val
    · have h1 := N.sum_terminalCore_incidenceMap hreg hv β
      have h2 := N.sum_terminalCore_confluence hreg hv hg_conf
      have hrhs : ∑ w ∈ N.terminalNeighbors v, (N.directedFlux β w v - N.directedFlux β v w) =
          M * ∑ w ∈ N.terminalNeighbors v, N.cutSum g v w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [terminalNeighbors, Finset.mem_filter] at hw
        have hp := hA_props v w hv hw.2.2 hw.2.1
        rw [hdir_β w v hw.2.2 hv hw.2.1.symm, hdir_β v w hv hw.2.2 hw.2.1]
        linarith [hp.2.2]
      have htot : ∑ p ∈ N.terminalCore v, N.incidenceMap β p =
          ∑ p ∈ N.terminalCore v, M * g p := by
        rw [h1, hrhs, ← h2, Finset.mul_sum]
      have hv_mem : v ∈ N.terminalCore v := N.self_mem_terminalCore hreg hv
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem] at htot
      have herase : ∑ p ∈ (N.terminalCore v).erase v, N.incidenceMap β p =
          ∑ p ∈ (N.terminalCore v).erase v, M * g p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_erase] at hp
        exact (hnt_bal p (N.not_terminal_of_mem_terminalCore_ne hreg hv hp.2 hp.1)).2
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · simpa [Pi.smul_apply, smul_eq_mul] using (hnt_bal v hv).2
  -- Step 5: Assemble DOACandidate and apply doaFeasible_implies_capacity
  have hlb : ∀ s, ∑ r, α r * N.reactionVector r s = 0 :=
    (N.incidenceMap_mem_deficiencySubspace_iff α).mp (hdα ▸ hg_mem)
  have hub : ∀ s, ∑ r, α r * Real.exp (complexPairing (N.reaction r).source μ) *
      N.reactionVector r s = 0 := by
    have hmem : N.incidenceMap β ∈ N.deficiencySubspace :=
      hdβ ▸ N.deficiencySubspace.smul_mem M hg_mem
    simpa [β, θ, sourceIdx] using (N.incidenceMap_mem_deficiencySubspace_iff β).mp hmem
  exact N.doaFeasible_implies_capacity ⟨⟨μ, α, hμ0, hαpos, hsc, hlb, hub⟩⟩

/-- **Feinberg's Deficiency One Algorithm — Complete Soundness and Necessity**
(Feinberg 1995b, Theorems 4.1 & 4.2).

For every regular deficiency-one mass-action network `N`, the capacity for multiple positive
steady states in a single stoichiometric compatibility class is **equivalent** to
`N.FeinbergDOAAffirmsCapacity`. -/
theorem feinbergDOA_iff_hasMultistationarityCapacity (N : Network S)
    (hreg : N.RegularNetwork) (hδ : N.DeficiencyOne) :
    N.HasMultistationarityCapacity ↔ N.FeinbergDOAAffirmsCapacity :=
  ⟨N.hasMultistationarityCapacity_implies_feinbergDOA hreg hδ,
   N.feinbergDOA_implies_hasMultistationarityCapacity hreg⟩

/-! ## 6. Finite Fourier–Motzkin reduction and decidability -/

section Decidability

open RationalFarkas

/-- Encode the homogeneous stoichiometric sign-pattern feasibility condition
`∃ w ∈ N.stoichSubspace, ∀ s, sign (w s) = τ s` as a rational linear system over `N.R`. -/
def stoichSignSystem (N : Network S) (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R)) (τ : S → SignType) :
    List (Ineq (Fintype.card N.R)) :=
  (enumOfEquiv eS).flatMap fun s =>
    match τ s with
    | .pos => [encodeRow eR (fun r => -(N.reactionCoeffQ r s)) (-1)]
    | .neg => [encodeRow eR (fun r => N.reactionCoeffQ r s) (-1)]
    | .zero =>
      [encodeRow eR (fun r => N.reactionCoeffQ r s) 0,
       encodeRow eR (fun r => -(N.reactionCoeffQ r s)) 0]

/-- Rational feasibility of `stoichSignSystem` is equivalent to real existence of a vector in
`N.stoichSubspace` realizing the sign pattern `τ`. -/
theorem feasible_stoichSignSystem_iff (N : Network S) (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R)) (τ : S → SignType) :
    Feasible (N.stoichSignSystem eS eR τ) ↔
      ∃ w ∈ N.stoichSubspace, ∀ s : S, SignType.sign (w s) = τ s := by
  rw [← feasibleℝ_iff_feasible]
  have hcoeff_cast : ∀ (r : N.R) (s : S),
      (N.reactionCoeffQ r s : ℝ) = N.reactionVector r s := fun r s => by
    simp [reactionCoeffQ, reactionVector_apply]
  constructor
  · rintro ⟨x, hx⟩
    let c : N.R → ℝ := fun r => x (eR r)
    let w : S → ℝ := ∑ r : N.R, c r • N.reactionVector r
    refine ⟨w, N.stoichSubspace.sum_mem (fun r _ =>
      N.stoichSubspace.smul_mem (c r) (N.reactionVector_mem_stoichSubspace r)), ?_⟩
    have hw_eval : ∀ s : S, w s = ∑ r : N.R, (N.reactionCoeffQ r s : ℝ) * x (eR r) := by
      intro s
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, hcoeff_cast]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    intro s
    have hs_mem : s ∈ enumOfEquiv eS := mem_enumOfEquiv eS s
    cases hτ : τ s with
    | pos =>
      have hI : encodeRow eR (fun r => -(N.reactionCoeffQ r s)) (-1) ∈
          N.stoichSignSystem eS eR τ := by
        rw [stoichSignSystem, List.mem_flatMap]
        exact ⟨s, hs_mem, by simp [hτ]⟩
      have hsat := hx _ hI
      rw [Ineq.holdsℝ, lhsℝ_encodeRow] at hsat
      have hneg : -(w s) ≤ (-1 : ℝ) := by
        rw [hw_eval s, ← Finset.sum_neg_distrib]
        have hsum_eq : ∑ r : N.R, ((-(N.reactionCoeffQ r s) : ℚ) : ℝ) * x (eR r) =
            ∑ r : N.R, -((N.reactionCoeffQ r s : ℝ) * x (eR r)) := by
          refine Finset.sum_congr rfl fun r _ => by rw [Rat.cast_neg, neg_mul]
        rw [← hsum_eq]
        simpa [encodeRow] using hsat
      exact sign_pos (by linarith)
    | neg =>
      have hI : encodeRow eR (fun r => N.reactionCoeffQ r s) (-1) ∈
          N.stoichSignSystem eS eR τ := by
        rw [stoichSignSystem, List.mem_flatMap]
        exact ⟨s, hs_mem, by simp [hτ]⟩
      have hsat := hx _ hI
      rw [Ineq.holdsℝ, lhsℝ_encodeRow] at hsat
      have hle : w s ≤ (-1 : ℝ) := by rw [hw_eval s]; simpa [encodeRow] using hsat
      exact sign_neg (by linarith)
    | zero =>
      have hI1 : encodeRow eR (fun r => N.reactionCoeffQ r s) 0 ∈
          N.stoichSignSystem eS eR τ := by
        rw [stoichSignSystem, List.mem_flatMap]
        exact ⟨s, hs_mem, by simp [hτ]⟩
      have hI2 : encodeRow eR (fun r => -(N.reactionCoeffQ r s)) 0 ∈
          N.stoichSignSystem eS eR τ := by
        rw [stoichSignSystem, List.mem_flatMap]
        exact ⟨s, hs_mem, by simp [hτ]⟩
      have h1 := hx _ hI1
      have h2 := hx _ hI2
      rw [Ineq.holdsℝ, lhsℝ_encodeRow] at h1 h2
      have hle1 : w s ≤ 0 := by rw [hw_eval s]; simpa [encodeRow] using h1
      have hle2 : -(w s) ≤ 0 := by
        rw [hw_eval s, ← Finset.sum_neg_distrib]
        have hsum_eq : ∑ r : N.R, ((-(N.reactionCoeffQ r s) : ℚ) : ℝ) * x (eR r) =
            ∑ r : N.R, -((N.reactionCoeffQ r s : ℝ) * x (eR r)) := by
          refine Finset.sum_congr rfl fun r _ => by rw [Rat.cast_neg, neg_mul]
        rw [← hsum_eq]
        simpa [encodeRow] using h2
      have h0 : w s = 0 := by linarith
      rw [h0, sign_zero]; rfl
  · rintro ⟨w, hwmem, hwsign⟩
    -- Express w = ∑ r, c r • reactionVector r
    have hex_c : ∃ c : N.R → ℝ, w = ∑ r : N.R, c r • N.reactionVector r := by
      refine Submodule.span_induction
        (p := fun v _ => ∃ c : N.R → ℝ, v = ∑ r : N.R, c r • N.reactionVector r)
        ?_ ?_ ?_ ?_ hwmem
      · rintro _ ⟨r₀, rfl⟩
        refine ⟨fun r => if r = r₀ then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨cx + cy, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by simp [add_smul]
      · rintro a x _ ⟨cx, rfl⟩
        refine ⟨a • cx, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [smul_smul]
    obtain ⟨c, rfl⟩ := hex_c
    let P := Finset.univ.filter (fun s : S => τ s ≠ 0)
    let C : ℝ := 1 + ∑ s ∈ P, |(∑ r : N.R, c r • N.reactionVector r) s|⁻¹
    have hCpos : 0 < C := by
      have hnn : 0 ≤ ∑ s ∈ P, |(∑ r : N.R, c r • N.reactionVector r) s|⁻¹ :=
        Finset.sum_nonneg fun s _ => inv_nonneg.mpr (abs_nonneg _)
      dsimp [C]; linarith
    have hmargin : ∀ s : S, τ s ≠ 0 →
        1 ≤ C * |(∑ r : N.R, c r • N.reactionVector r) s| := by
      intro s hs
      have hsP : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      have hne0 : (∑ r : N.R, c r • N.reactionVector r) s ≠ 0 := by
        intro h0; exact hs (by rw [← hwsign s, h0, sign_zero])
      have habs : 0 < |(∑ r : N.R, c r • N.reactionVector r) s| := abs_pos.mpr hne0
      have hle : |(∑ r : N.R, c r • N.reactionVector r) s|⁻¹ ≤ C := by
        have h1 := Finset.single_le_sum (f := fun s => |(∑ r : N.R, c r • N.reactionVector r) s|⁻¹)
          (fun q _ => inv_nonneg.mpr (abs_nonneg _)) hsP
        dsimp [C]; linarith
      have hmul := mul_le_mul_of_nonneg_right hle habs.le
      rwa [inv_mul_cancel₀ habs.ne'] at hmul
    refine ⟨fun i => C * c (eR.symm i), ?_⟩
    intro I hI
    rw [stoichSignSystem, List.mem_flatMap] at hI
    obtain ⟨s, _, hIs⟩ := hI
    have heval : ∀ (f : N.R → ℚ), (∑ r : N.R, (f r : ℝ) * (C * c (eR.symm (eR r)))) =
        C * ∑ r : N.R, (f r : ℝ) * c r := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [Equiv.symm_apply_apply]; ring
    have hw_s : ∑ r : N.R, (N.reactionCoeffQ r s : ℝ) * c r =
        (∑ r : N.R, c r • N.reactionVector r) s := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff_cast]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    cases hτ : τ s with
    | pos =>
      simp only [hτ, List.mem_singleton] at hIs
      subst hIs
      rw [Ineq.holdsℝ, lhsℝ_encodeRow, heval]
      have hpos : 0 < (∑ r : N.R, c r • N.reactionVector r) s :=
        sign_eq_one_iff.mp (hwsign s ▸ hτ)
      have hm := hmargin s (by rw [hτ]; decide)
      rw [abs_of_pos hpos] at hm
      have hneg : ∑ r : N.R, ((-(N.reactionCoeffQ r s) : ℚ) : ℝ) * c r =
          -((∑ r : N.R, c r • N.reactionVector r) s) := by
        rw [← hw_s, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by rw [Rat.cast_neg, neg_mul]
      rw [hneg]; simp only [encodeRow, Rat.cast_neg, Rat.cast_one]; linarith
    | neg =>
      simp only [hτ, List.mem_singleton] at hIs
      subst hIs
      rw [Ineq.holdsℝ, lhsℝ_encodeRow, heval, hw_s]
      have hneg : (∑ r : N.R, c r • N.reactionVector r) s < 0 :=
        sign_eq_neg_one_iff.mp (hwsign s ▸ hτ)
      have hm := hmargin s (by rw [hτ]; decide)
      rw [abs_of_neg hneg] at hm
      simp only [encodeRow, Rat.cast_neg, Rat.cast_one]; linarith
    | zero =>
      have h0 : (∑ r : N.R, c r • N.reactionVector r) s = 0 :=
        sign_eq_zero_iff.mp (hwsign s ▸ hτ)
      simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hIs
      rcases hIs with rfl | rfl
      · rw [Ineq.holdsℝ, lhsℝ_encodeRow, heval, hw_s, h0, mul_zero]
        simp [encodeRow]
      · rw [Ineq.holdsℝ, lhsℝ_encodeRow, heval]
        have hneg : ∑ r : N.R, ((-(N.reactionCoeffQ r s) : ℚ) : ℝ) * c r =
            -((∑ r : N.R, c r • N.reactionVector r) s) := by
          rw [← hw_s, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Rat.cast_neg, neg_mul]
        rw [hneg, h0, neg_zero, mul_zero]
        simp [encodeRow]

/-- Rational complex difference `(y₁ − y₂)` as a function `S → ℚ`. -/
def complexDiffQ (y₁ y₂ : Complex S) : S → ℚ :=
  fun s => (y₁ s : ℚ) - (y₂ s : ℚ)

/-- Helper rows for enforcing `⟨y', μ⟩ < ⟨y, μ⟩` with unit margin: `⟨y' − y, μ⟩ ≤ −1`. -/
def strictPairRow (eS : S ≃ Fin (Fintype.card S)) (y' y : Complex S) :
    Ineq (Fintype.card S) :=
  encodeRow eS (complexDiffQ y' y) (-1)

/-- Helper rows for enforcing `⟨y, μ⟩ = ⟨y', μ⟩`: `⟨y − y', μ⟩ ≤ 0` and `⟨y' − y, μ⟩ ≤ 0`. -/
def eqPairRows (eS : S ≃ Fin (Fintype.card S)) (y y' : Complex S) :
    List (Ineq (Fintype.card S)) :=
  [encodeRow eS (complexDiffQ y y') 0, encodeRow eS (complexDiffQ y' y) 0]

/-- Encode `sign μ = τ ∧ sp.imposes g μ` as a finite rational linear inequality system in `μ`. -/
noncomputable def doaShelfSignSystem (N : Network S) (eS : S ≃ Fin (Fintype.card S))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (g : N.ComplexIdx → ℝ) (sp : N.ShelfPartition) (τ : S → SignType) :
    List (Ineq (Fintype.card S)) :=
  let signRows : List (Ineq (Fintype.card S)) :=
    (enumOfEquiv eS).flatMap fun s =>
      match τ s with
      | .pos => [encodeRow eS (fun s' => if s' = s then -1 else 0) (-1)]
      | .neg => [encodeRow eS (fun s' => if s' = s then 1 else 0) (-1)]
      | .zero =>
        [encodeRow eS (fun s' => if s' = s then 1 else 0) 0,
         encodeRow eS (fun s' => if s' = s then -1 else 0) 0]
  let pairs := (enumOfEquiv eC).flatMap fun y => (enumOfEquiv eC).map fun y' => (y, y')
  let shelfRows : List (Ineq (Fintype.card S)) :=
    pairs.flatMap fun (y, y') =>
      (if (sp.shelf y').rank < (sp.shelf y).rank then [strictPairRow eS y'.val y.val] else []) ++
      (if sp.shelf y = Shelf.middle ∧ sp.shelf y' = Shelf.middle then
        eqPairRows eS y.val y'.val else []) ++
      (if N.CutPair y y' ∧ sp.shelf y = Shelf.upper then
        if 0 < N.cutSum g y y' then [strictPairRow eS y'.val y.val]
        else if N.cutSum g y y' < 0 then [strictPairRow eS y.val y'.val]
        else eqPairRows eS y.val y'.val
      else []) ++
      (if N.CutPair y y' ∧ sp.shelf y = Shelf.lower then
        if 0 < N.cutSum g y y' then [strictPairRow eS y.val y'.val]
        else if N.cutSum g y y' < 0 then [strictPairRow eS y'.val y.val]
        else eqPairRows eS y.val y'.val
      else [])
  signRows ++ shelfRows

omit [DecidableEq S] in
private theorem complexPairing_eq_root (y : Complex S) (μ : S → ℝ) :
    CRNT.complexPairing y μ = complexPairing y μ := by
  simp [CRNT.complexPairing, complexPairing, Complex.toRealVector_apply]

omit [DecidableEq S] in
private theorem lhsℝ_complexDiffQ (eS : S ≃ Fin (Fintype.card S))
    (y₁ y₂ : Complex S) (x : Fin (Fintype.card S) → ℝ) (b : ℚ) :
    (encodeRow eS (complexDiffQ y₁ y₂) b).lhsℝ x =
      CRNT.complexPairing y₁ (fun s => x (eS s)) - CRNT.complexPairing y₂ (fun s => x (eS s)) := by
  rw [lhsℝ_encodeRow, complexPairing_eq_root, complexPairing_eq_root]
  simp only [complexDiffQ, complexPairing, Rat.cast_sub, Rat.cast_natCast, sub_mul,
    Finset.sum_sub_distrib]

/-- Rational feasibility of `doaShelfSignSystem` is equivalent to real existence of `μ` with
sign pattern `τ` satisfying `sp.imposes g μ`. -/
theorem feasible_doaShelfSignSystem_iff (N : Network S) (eS : S ≃ Fin (Fintype.card S))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (g : N.ComplexIdx → ℝ) (sp : N.ShelfPartition) (τ : S → SignType) :
    Feasible (N.doaShelfSignSystem eS eC g sp τ) ↔
      ∃ μ : S → ℝ, (∀ s : S, SignType.sign (μ s) = τ s) ∧ sp.imposes g μ := by
  rw [← feasibleℝ_iff_feasible]
  constructor
  · rintro ⟨x, hx⟩
    let μ : S → ℝ := fun s => x (eS s)
    have hpair_mem : ∀ y y' : N.ComplexIdx,
        (y, y') ∈ (enumOfEquiv eC).flatMap (fun y => (enumOfEquiv eC).map (fun y' => (y, y'))) := by
      intro y y'
      rw [List.mem_flatMap]
      exact ⟨y, mem_enumOfEquiv eC y, List.mem_map.mpr ⟨y', mem_enumOfEquiv eC y', rfl⟩⟩
    have hstrict : ∀ {y' y : Complex S}, strictPairRow eS y' y ∈ N.doaShelfSignSystem eS eC g sp τ →
        CRNT.complexPairing y' μ < CRNT.complexPairing y μ := by
      intro y' y hmem
      have hsat := hx _ hmem
      rw [strictPairRow, Ineq.holdsℝ, lhsℝ_complexDiffQ] at hsat
      simp only [encodeRow, Rat.cast_neg, Rat.cast_one] at hsat
      change CRNT.complexPairing y' μ - CRNT.complexPairing y μ ≤ -1 at hsat
      linarith
    have heqpair : ∀ {y y' : Complex S},
        (∀ I ∈ eqPairRows eS y y', I ∈ N.doaShelfSignSystem eS eC g sp τ) →
        CRNT.complexPairing y μ = CRNT.complexPairing y' μ := by
      intro y y' hmem
      have h1 := hx _ (hmem (encodeRow eS (complexDiffQ y y') 0) (by simp [eqPairRows]))
      have h2 := hx _ (hmem (encodeRow eS (complexDiffQ y' y) 0) (by simp [eqPairRows]))
      rw [Ineq.holdsℝ, lhsℝ_complexDiffQ] at h1 h2
      simp only [encodeRow, Rat.cast_zero] at h1 h2
      change CRNT.complexPairing y μ - CRNT.complexPairing y' μ ≤ 0 at h1
      change CRNT.complexPairing y' μ - CRNT.complexPairing y μ ≤ 0 at h2
      linarith
    refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      have hs_mem : s ∈ enumOfEquiv eS := mem_enumOfEquiv eS s
      cases hτ : τ s with
      | pos =>
        have hI : encodeRow eS (fun s' => if s' = s then -1 else 0) (-1) ∈
            N.doaShelfSignSystem eS eC g sp τ := by
          unfold doaShelfSignSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hsat := hx _ hI
        rw [Ineq.holdsℝ, lhsℝ_encodeRow] at hsat
        have hev : (∑ s' : S, ((if s' = s then (-1 : ℚ) else 0) : ℚ) * x (eS s')) = - μ s := by
          rw [Finset.sum_eq_single s]
          · simp [μ]
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        have hle : - μ s ≤ -1 := by
          rw [← hev]
          simpa [encodeRow] using hsat
        exact sign_pos (by linarith)
      | neg =>
        have hI : encodeRow eS (fun s' => if s' = s then 1 else 0) (-1) ∈
            N.doaShelfSignSystem eS eC g sp τ := by
          unfold doaShelfSignSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hsat := hx _ hI
        rw [Ineq.holdsℝ, lhsℝ_encodeRow] at hsat
        have hev : (∑ s' : S, ((if s' = s then (1 : ℚ) else 0) : ℚ) * x (eS s')) = μ s := by
          rw [Finset.sum_eq_single s]
          · simp [μ]
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        have hle : μ s ≤ -1 := by
          rw [← hev]
          simpa [encodeRow] using hsat
        exact sign_neg (by linarith)
      | zero =>
        have hI1 : encodeRow eS (fun s' => if s' = s then 1 else 0) 0 ∈
            N.doaShelfSignSystem eS eC g sp τ := by
          unfold doaShelfSignSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have hI2 : encodeRow eS (fun s' => if s' = s then -1 else 0) 0 ∈
            N.doaShelfSignSystem eS eC g sp τ := by
          unfold doaShelfSignSystem; rw [List.mem_append]; left
          rw [List.mem_flatMap]; exact ⟨s, hs_mem, by simp [hτ]⟩
        have h1 := hx _ hI1
        have h2 := hx _ hI2
        rw [Ineq.holdsℝ, lhsℝ_encodeRow] at h1 h2
        have hev1 : (∑ s' : S, ((if s' = s then (1 : ℚ) else 0) : ℚ) * x (eS s')) = μ s := by
          rw [Finset.sum_eq_single s]
          · simp [μ]
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        have hev2 : (∑ s' : S, ((if s' = s then (-1 : ℚ) else 0) : ℚ) * x (eS s')) = - μ s := by
          rw [Finset.sum_eq_single s]
          · simp [μ]
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        have hle1 : μ s ≤ 0 := by rw [← hev1]; simpa [encodeRow] using h1
        have hle2 : - μ s ≤ 0 := by rw [← hev2]; simpa [encodeRow] using h2
        have h0 : μ s = 0 := by linarith
        rw [h0, sign_zero]; rfl
    · intro y y' hr
      apply hstrict
      unfold doaShelfSignSystem; rw [List.mem_append]; right
      rw [List.mem_flatMap]
      exact ⟨(y, y'), hpair_mem y y', by simp [hr]⟩
    · intro y y' hy hy'
      apply heqpair
      intro I hI
      unfold doaShelfSignSystem; rw [List.mem_append]; right
      rw [List.mem_flatMap]
      exact ⟨(y, y'), hpair_mem y y', by simp [hy, hy', hI]⟩
    · intro y y' hcut hyU
      refine ⟨?_, ?_, ?_⟩
      · intro hK
        apply hstrict
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyU, hK]⟩
      · intro hK
        apply hstrict
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyU, hK, not_lt.mpr hK.le]⟩
      · intro hK
        apply heqpair
        intro I hI
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyU, hK, hI]⟩
    · intro y y' hcut hyL
      refine ⟨?_, ?_, ?_⟩
      · intro hK
        apply hstrict
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyL, hK]⟩
      · intro hK
        apply hstrict
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyL, hK, not_lt.mpr hK.le]⟩
      · intro hK
        apply heqpair
        intro I hI
        unfold doaShelfSignSystem; rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨(y, y'), hpair_mem y y', by simp [hcut, hyL, hK, hI]⟩
  · rintro ⟨μ, hμsign, himp⟩
    -- Find a positive scaling factor C so every strict inequality in the system achieves margin ≥ 1
    let strictRows := (N.doaShelfSignSystem eS eC g sp τ).filter (fun I => I.bound = -1)
    let x₀ : Fin (Fintype.card S) → ℝ := fun i => μ (eS.symm i)
    have hx₀_neg : ∀ I ∈ strictRows, I.lhsℝ x₀ < 0 := by
      intro I hI
      rw [List.mem_filter] at hI
      obtain ⟨hImem, hIb⟩ := hI
      simp only [decide_eq_true_eq] at hIb
      have hpair_x₀ : ∀ y₁ y₂ : Complex S,
          (encodeRow eS (complexDiffQ y₁ y₂) (-1)).lhsℝ x₀ =
            CRNT.complexPairing y₁ μ - CRNT.complexPairing y₂ μ := by
        intro y₁ y₂
        rw [lhsℝ_complexDiffQ]
        have hμeq : (fun s => x₀ (eS s)) = μ := by funext s; simp [x₀]
        rw [hμeq]
      unfold doaShelfSignSystem at hImem
      rw [List.mem_append] at hImem
      rcases hImem with hsign | hshelf
      · rw [List.mem_flatMap] at hsign
        obtain ⟨s, _, hIs⟩ := hsign
        cases hτ : τ s with
        | pos =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs
          rw [lhsℝ_encodeRow, Finset.sum_eq_single s]
          · simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_one_mul, x₀, Equiv.symm_apply_apply]
            have hpos : 0 < μ s := sign_eq_one_iff.mp (hμsign s ▸ hτ)
            linarith
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        | neg =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs
          rw [lhsℝ_encodeRow, Finset.sum_eq_single s]
          · simp only [ite_true, Rat.cast_one, one_mul, x₀, Equiv.symm_apply_apply]
            exact sign_eq_neg_one_iff.mp (hμsign s ▸ hτ)
          · intro s' _ hs'; simp [hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        | zero =>
          simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hIs
          rcases hIs with rfl | rfl <;> simp [encodeRow] at hIb
      · rw [List.mem_flatMap] at hshelf
        obtain ⟨⟨y, y'⟩, _, hIy⟩ := hshelf
        simp only [List.mem_append] at hIy
        rcases hIy with ((h1 | h2) | h3) | h4
        · split_ifs at h1 with hr
          · simp only [List.mem_singleton] at h1; subst h1
            rw [strictPairRow, hpair_x₀]; linarith [himp.1 y y' hr]
          · simp at h1
        · split_ifs at h2 with hm
          · simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> simp [encodeRow] at hIb
          · simp at h2
        · split_ifs at h3 with hcu hKp hKn
          · simp only [List.mem_singleton] at h3; subst h3
            rw [strictPairRow, hpair_x₀]; linarith [(himp.2.2.1 y y' hcu.1 hcu.2).1 hKp]
          · simp only [List.mem_singleton] at h3; subst h3
            rw [strictPairRow, hpair_x₀]; linarith [(himp.2.2.1 y y' hcu.1 hcu.2).2.1 hKn]
          · simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl <;> simp [encodeRow] at hIb
          · simp at h3
        · split_ifs at h4 with hcl hKp hKn
          · simp only [List.mem_singleton] at h4; subst h4
            rw [strictPairRow, hpair_x₀]; linarith [(himp.2.2.2 y y' hcl.1 hcl.2).1 hKp]
          · simp only [List.mem_singleton] at h4; subst h4
            rw [strictPairRow, hpair_x₀]; linarith [(himp.2.2.2 y y' hcl.1 hcl.2).2.1 hKn]
          · simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h4
            rcases h4 with rfl | rfl <;> simp [encodeRow] at hIb
          · simp at h4
    have hx₀_zero : ∀ I ∈ N.doaShelfSignSystem eS eC g sp τ, I.bound ≠ -1 →
        I.bound = 0 ∧ I.lhsℝ x₀ = 0 := by
      intro I hImem hne
      have hpair_x₀ : ∀ y₁ y₂ : Complex S,
          (encodeRow eS (complexDiffQ y₁ y₂) 0).lhsℝ x₀ =
            CRNT.complexPairing y₁ μ - CRNT.complexPairing y₂ μ := by
        intro y₁ y₂
        rw [lhsℝ_complexDiffQ]
        have hμeq : (fun s => x₀ (eS s)) = μ := by funext s; simp [x₀]
        rw [hμeq]
      unfold doaShelfSignSystem at hImem
      rw [List.mem_append] at hImem
      rcases hImem with hsign | hshelf
      · rw [List.mem_flatMap] at hsign
        obtain ⟨s, _, hIs⟩ := hsign
        cases hτ : τ s with
        | pos =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs; exact absurd rfl hne
        | neg =>
          simp only [hτ, List.mem_singleton] at hIs; subst hIs; exact absurd rfl hne
        | zero =>
          have hμ0 : μ s = 0 := sign_eq_zero_iff.mp (hμsign s ▸ hτ)
          simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hIs
          rcases hIs with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [lhsℝ_encodeRow, Finset.sum_eq_single s]
            · simp [x₀, hμ0]
            · intro s' _ hs'; simp [hs']
            · intro h; exact absurd (Finset.mem_univ s) h
          · refine ⟨rfl, ?_⟩
            rw [lhsℝ_encodeRow, Finset.sum_eq_single s]
            · simp [x₀, hμ0]
            · intro s' _ hs'; simp [hs']
            · intro h; exact absurd (Finset.mem_univ s) h
      · rw [List.mem_flatMap] at hshelf
        obtain ⟨⟨y, y'⟩, _, hIy⟩ := hshelf
        simp only [List.mem_append] at hIy
        rcases hIy with ((h1 | h2) | h3) | h4
        · split_ifs at h1 with hr
          · simp only [List.mem_singleton] at h1; subst h1; exact absurd rfl hne
          · simp at h1
        · split_ifs at h2 with hm
          · have heq := himp.2.1 y y' hm.1 hm.2
            simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
          · simp at h2
        · split_ifs at h3 with hcu hKp hKn
          · simp only [List.mem_singleton] at h3; subst h3; exact absurd rfl hne
          · simp only [List.mem_singleton] at h3; subst h3; exact absurd rfl hne
          · have hK0 : N.cutSum g y y' = 0 := le_antisymm (not_lt.mp hKp) (not_lt.mp hKn)
            have heq := (himp.2.2.1 y y' hcu.1 hcu.2).2.2 hK0
            simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
          · simp at h3
        · split_ifs at h4 with hcl hKp hKn
          · simp only [List.mem_singleton] at h4; subst h4; exact absurd rfl hne
          · simp only [List.mem_singleton] at h4; subst h4; exact absurd rfl hne
          · have hK0 : N.cutSum g y y' = 0 := le_antisymm (not_lt.mp hKp) (not_lt.mp hKn)
            have heq := (himp.2.2.2 y y' hcl.1 hcl.2).2.2 hK0
            simp only [eqPairRows, List.mem_cons, List.not_mem_nil, or_false] at h4
            rcases h4 with rfl | rfl
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
            · exact ⟨rfl, by rw [hpair_x₀, heq, sub_self]⟩
          · simp at h4
    -- Choose scaling constant C = 1 + ∑_{I ∈ strictRows} (-I.lhsℝ x₀)⁻¹
    let C : ℝ := 1 + (strictRows.map (fun I => (- I.lhsℝ x₀)⁻¹)).sum
    have hsum_nn : ∀ l : List (Ineq (Fintype.card S)),
        (∀ I ∈ l, I.lhsℝ x₀ < 0) → 0 ≤ (l.map (fun I => (- I.lhsℝ x₀)⁻¹)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha : 0 ≤ (- a.lhsℝ x₀)⁻¹ := inv_nonneg.mpr (by linarith [hl a List.mem_cons_self])
        exact add_nonneg ha (ih fun b hb => hl b (List.mem_cons_of_mem a hb))
    have hmem_le : ∀ (l : List (Ineq (Fintype.card S))) (I : Ineq (Fintype.card S)),
        (∀ J ∈ l, J.lhsℝ x₀ < 0) → I ∈ l →
        (- I.lhsℝ x₀)⁻¹ ≤ (l.map (fun J => (- J.lhsℝ x₀)⁻¹)).sum := by
      intro l I hl hI
      induction l with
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
      have hneg := hx₀_neg I hIstrict
      have hpos : 0 < - I.lhsℝ x₀ := by linarith
      have hle : (- I.lhsℝ x₀)⁻¹ ≤ C := by
        dsimp [C]; linarith [hmem_le strictRows I hx₀_neg hIstrict]
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      rw [hb]; simp only [Rat.cast_neg, Rat.cast_one]; linarith
    · obtain ⟨hb0, hlhs0⟩ := hx₀_zero I hImem hb
      rw [hb0, hlhs0, mul_zero, Rat.cast_zero]

/-- **Finite Fourier–Motzkin equivalence for Feinberg's DOA.**
Given a Feinberg confluence vector `g₀` of a regular deficiency-one network `N`,
`N.FeinbergDOAAffirmsCapacity` holds iff some choice of direction `ε ∈ {1, −1}` (with `ε = 1`
forced when `¬ N.WeaklyReversible`), shelf partition `sp : N.ShelfPartition`, and nonzero sign
pattern `τ : S → SignType` makes both rational linear systems `stoichSignSystem` and
`doaShelfSignSystem` feasible. -/
theorem feinbergDOA_iff_finite_farkas (N : Network S)
    (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (hδ : N.DeficiencyOne)
    {g₀ : N.ComplexIdx → ℝ} (hg₀ : N.IsFeinbergConfluenceVector g₀) :
    N.FeinbergDOAAffirmsCapacity ↔
      ∃ (flip : Bool), (flip = false ∨ N.WeaklyReversible) ∧
        ∃ (sp : N.ShelfPartition) (τ : S → SignType), τ ≠ 0 ∧
          Feasible (N.stoichSignSystem eS eR τ) ∧
          Feasible (N.doaShelfSignSystem eS eC (if flip then -g₀ else g₀) sp τ) := by
  constructor
  · rintro ⟨g, hg, sp, μ, hμ0, hsc, himp⟩
    -- Relate g to ±g₀ using δ = 1
    have hrank : Module.finrank ℝ N.deficiencySubspace = 1 :=
      (N.deficiencyOne_iff_deficiency_eq_one).mp hδ
    have hg₀_sub : (⟨g₀, hg₀.1⟩ : N.deficiencySubspace) ≠ 0 := fun h =>
      hg₀.2.1 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank hg₀_sub ⟨g, hg.1⟩
    have hce : c • g₀ = g := congrArg Subtype.val hc
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul] at hce; exact hg.2.1 hce.symm
    obtain ⟨σ, hσmem, hσ0, hsign⟩ := (N.signCompatibleWithStoich_iff μ hμ0).mp hsc
    let τ : S → SignType := fun s => SignType.sign (μ s)
    have hτ0 : τ ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hμ0
      have hs0 : SignType.sign (μ s) = 0 := congrFun h0 s
      exact hs (sign_eq_zero_iff.mp hs0)
    have hstoich : Feasible (N.stoichSignSystem eS eR τ) :=
      (N.feasible_stoichSignSystem_iff eS eR τ).mpr ⟨σ, hσmem, hsign⟩
    rcases lt_or_gt_of_ne hc0 with hcn | hcp
    · -- c < 0: possible only when weakly reversible
      have hwr : N.WeaklyReversible := by
        by_contra hnwr
        obtain ⟨c', hc'pos, hc'eq⟩ :=
          N.feinbergConfluence_unique_up_to_pos_scale_of_not_wr hδ hnwr hg₀ hg
        have hdiff : (c' - c) • g₀ = 0 := by rw [sub_smul, hc'eq, hce, sub_self]
        have hne : c' - c ≠ 0 := by linarith
        exact hg₀.2.1 ((smul_eq_zero.mp hdiff).resolve_left hne)
      have himp_neg : sp.imposes (-g₀) μ := by
        have hrel : g = (-c) • (-g₀) := by rw [← hce, smul_neg, neg_smul, neg_neg]
        rw [hrel] at himp
        exact (sp.imposes_smul_pos (neg_pos.mpr hcn)).mp himp
      refine ⟨true, Or.inr hwr, sp, τ, hτ0, hstoich, ?_⟩
      exact (N.feasible_doaShelfSignSystem_iff eS eC (-g₀) sp τ).mpr ⟨μ, fun _ => rfl, himp_neg⟩
    · -- c > 0
      have himp_pos : sp.imposes g₀ μ := by
        rw [← hce] at himp
        exact (sp.imposes_smul_pos hcp).mp himp
      refine ⟨false, Or.inl rfl, sp, τ, hτ0, hstoich, ?_⟩
      exact (N.feasible_doaShelfSignSystem_iff eS eC g₀ sp τ).mpr ⟨μ, fun _ => rfl, himp_pos⟩
  · rintro ⟨flip, hflip, sp, τ, hτ0, hstoich, hdoa⟩
    obtain ⟨σ, hσmem, hσsign⟩ := (N.feasible_stoichSignSystem_iff eS eR τ).mp hstoich
    obtain ⟨μ, hμsign, himp⟩ :=
      (N.feasible_doaShelfSignSystem_iff eS eC (if flip then -g₀ else g₀) sp τ).mp hdoa
    have hμ0 : μ ≠ 0 := by
      intro h0; apply hτ0; funext s; rw [← hμsign s, h0, Pi.zero_apply, sign_zero]; rfl
    have hsc : N.SignCompatibleWithStoich μ :=
      ⟨σ, hσmem, sameSign_of_sign_eq (fun s => (hσsign s).trans (hμsign s).symm)⟩
    cases flip with
    | false =>
      exact ⟨g₀, hg₀, sp, μ, hμ0, hsc, himp⟩
    | true =>
      have hwr : N.WeaklyReversible := hflip.resolve_left (by simp)
      have hneg_fein : N.IsFeinbergConfluenceVector (-g₀) :=
        N.feinbergConfluence_of_wr hwr (N.deficiencySubspace.neg_mem hg₀.1)
          (neg_ne_zero.mpr hg₀.2.1)
      exact ⟨-g₀, hneg_fein, sp, μ, hμ0, hsc, himp⟩

/-- Every finite network has finitely many shelf partitions, so existential quantification over
`N.ShelfPartition` is decidable when the body is decidable. -/
noncomputable instance fintypeShelfPartition (N : Network S) : Fintype N.ShelfPartition := by
  haveI : Fintype Shelf :=
    { elems := {Shelf.lower, Shelf.middle, Shelf.upper}
      complete := fun x => by cases x <;> simp }
  let embed : N.ShelfPartition ↪ (N.ComplexIdx → Shelf) :=
    ⟨fun sp => sp.shelf, fun sp₁ sp₂ h => by
      cases sp₁; cases sp₂; congr⟩
  exact Fintype.ofInjective embed embed.injective

/-- **Decidability of Feinberg's Deficiency One Algorithm** via Fourier–Motzkin elimination over
the finite space of confluence orientations, shelf partitions, and stoichiometric sign patterns. -/
noncomputable def decidableHasMultistationarityCapacity_of_regular_deficiencyOne (N : Network S)
    (eS : S ≃ Fin (Fintype.card S))
    (eR : N.R ≃ Fin (Fintype.card N.R))
    (eC : N.ComplexIdx ≃ Fin (Fintype.card N.ComplexIdx))
    (hreg : N.RegularNetwork) (hδ : N.DeficiencyOne) :
    Decidable N.HasMultistationarityCapacity := by
  have hgen := N.exists_feinbergConfluenceVector_of_consistent_deficiencyOne hreg.isConsistent hδ
  let g₀ := Classical.choose hgen
  have hg₀ : N.IsFeinbergConfluenceVector g₀ := Classical.choose_spec hgen
  haveI : Fintype SignType :=
    { elems := {SignType.neg, SignType.zero, SignType.pos}
      complete := fun x => by cases x <;> simp }
  refine decidable_of_iff _
    ((N.feinbergDOA_iff_hasMultistationarityCapacity hreg hδ).trans
      (N.feinbergDOA_iff_finite_farkas eS eR eC hδ hg₀)).symm

end Decidability

/-! ## 7. Concrete verified example: the Schlögl network `0 ⇄ A`, `2A ⇄ 3A` -/

namespace SchloglDOAExample

/-- Single species `A`. -/
inductive Species | A deriving DecidableEq, Repr

instance : Fintype Species where
  elems := {Species.A}
  complete := fun s => by cases s; simp

/-- Complexes `0, A, 2A, 3A`. -/
def c0 : Complex Species := fun _ => 0
def c1 : Complex Species := fun _ => 1
def c2 : Complex Species := fun _ => 2
def c3 : Complex Species := fun _ => 3

/-- Four reactions: `0 → A`, `A → 0`, `2A → 3A`, `3A → 2A`. -/
inductive Rxn | r01 | r10 | r23 | r32 deriving DecidableEq, Repr

instance : Fintype Rxn where
  elems := {Rxn.r01, Rxn.r10, Rxn.r23, Rxn.r32}
  complete := fun r => by cases r <;> simp

def reaction : Rxn → Reaction Species
  | .r01 => { source := c0, target := c1 }
  | .r10 => { source := c1, target := c0 }
  | .r23 => { source := c2, target := c3 }
  | .r32 => { source := c3, target := c2 }

/-- The Schlögl network `0 ⇄ A`, `2A ⇄ 3A`. -/
abbrev N : Network Species :=
  { R := Rxn, decEqR := inferInstance, fintypeR := inferInstance, reaction := reaction }

lemma c0_mem : c0 ∈ N.complexes := N.source_mem_complexes Rxn.r01
lemma c1_mem : c1 ∈ N.complexes := N.target_mem_complexes Rxn.r01
lemma c2_mem : c2 ∈ N.complexes := N.source_mem_complexes Rxn.r23
lemma c3_mem : c3 ∈ N.complexes := N.target_mem_complexes Rxn.r23

def idx0 : N.ComplexIdx := ⟨c0, c0_mem⟩
def idx1 : N.ComplexIdx := ⟨c1, c1_mem⟩
def idx2 : N.ComplexIdx := ⟨c2, c2_mem⟩
def idx3 : N.ComplexIdx := ⟨c3, c3_mem⟩

lemma complex_cases (c : N.ComplexIdx) : c = idx0 ∨ c = idx1 ∨ c = idx2 ∨ c = idx3 := by
  have hc := c.property
  simp only [Network.complexes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases r with
    | r01 => left; exact Subtype.ext hr.symm
    | r10 => right; left; exact Subtype.ext hr.symm
    | r23 => right; right; left; exact Subtype.ext hr.symm
    | r32 => right; right; right; exact Subtype.ext hr.symm
  · cases r with
    | r01 => right; left; exact Subtype.ext hr.symm
    | r10 => left; exact Subtype.ext hr.symm
    | r23 => right; right; right; exact Subtype.ext hr.symm
    | r32 => right; right; left; exact Subtype.ext hr.symm

lemma idx_ne :
    idx0 ≠ idx1 ∧ idx0 ≠ idx2 ∧ idx0 ≠ idx3 ∧ idx1 ≠ idx2 ∧ idx1 ≠ idx3 ∧ idx2 ≠ idx3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hA := congrFun (congrArg Subtype.val h) Species.A <;>
    simp [idx0, idx1, idx2, idx3, c0, c1, c2, c3] at hA

/-- The Schlögl network is weakly reversible. -/
theorem weaklyReversible : N.WeaklyReversible := by
  intro r
  cases r with
  | r01 => exact N.reaches_of_reaction Rxn.r10
  | r10 => exact N.reaches_of_reaction Rxn.r01
  | r23 => exact N.reaches_of_reaction Rxn.r32
  | r32 => exact N.reaches_of_reaction Rxn.r23

/-- Every complex is in a terminal strong linkage class. -/
theorem all_terminal (c : N.ComplexIdx) : N.IsTerminalSLC c.val := by
  intro r hsl
  refine ⟨hsl.1.trans (N.reaches_of_reaction r), (weaklyReversible r).trans hsl.2⟩

/-- Adjacency characterization in the Schlögl linkage graph. -/
theorem adj_iff (a b : N.ComplexIdx) :
    N.linkageGraph.Adj a b ↔
      (a = idx0 ∧ b = idx1) ∨ (a = idx1 ∧ b = idx0) ∨
      (a = idx2 ∧ b = idx3) ∨ (a = idx3 ∧ b = idx2) := by
  constructor
  · rintro ⟨hne, ⟨r, hs, ht⟩ | ⟨r, hs, ht⟩⟩
    · cases r with
      | r01 => left; exact ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩
      | r10 => right; left; exact ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩
      | r23 => right; right; left; exact ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩
      | r32 => right; right; right; exact ⟨Subtype.ext hs.symm, Subtype.ext ht.symm⟩
    · cases r with
      | r01 => right; left; exact ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩
      | r10 => left; exact ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩
      | r23 => right; right; right; exact ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩
      | r32 => right; right; left; exact ⟨Subtype.ext ht.symm, Subtype.ext hs.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun h => idx_ne.1 (Subtype.ext h), Or.inl ⟨Rxn.r01, rfl, rfl⟩⟩
    · exact ⟨fun h => idx_ne.1 (Subtype.ext h.symm), Or.inl ⟨Rxn.r10, rfl, rfl⟩⟩
    · exact ⟨fun h => idx_ne.2.2.2.2.2 (Subtype.ext h), Or.inl ⟨Rxn.r23, rfl, rfl⟩⟩
    · exact ⟨fun h => idx_ne.2.2.2.2.2 (Subtype.ext h.symm), Or.inl ⟨Rxn.r32, rfl, rfl⟩⟩

/-- Every edge of the Schlögl network is a cut pair. -/
theorem cutPair_of_adj {a b : N.ComplexIdx} (hadj : N.linkageGraph.Adj a b) :
    N.CutPair a b := by
  refine ⟨hadj, ?_⟩
  intro hreach
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hno_step : ∀ u v : N.ComplexIdx,
      (N.linkageGraph.deleteEdges {s(a, b)}).Adj u v → u ≠ a := by
    intro u v huv hu
    rw [hu] at huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    have h1 := (adj_iff a b).mp hadj
    have h2 := (adj_iff a v).mp huv.1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals
      first
      | exact idx_ne.1 h3
      | exact idx_ne.1 h3.symm
      | exact idx_ne.2.1 h3
      | exact idx_ne.2.1 h3.symm
      | exact idx_ne.2.2.1 h3
      | exact idx_ne.2.2.1 h3.symm
      | exact idx_ne.2.2.2.1 h3
      | exact idx_ne.2.2.2.1 h3.symm
      | exact idx_ne.2.2.2.2.1 h3
      | exact idx_ne.2.2.2.2.1 h3.symm
      | exact idx_ne.2.2.2.2.2 h3
      | exact idx_ne.2.2.2.2.2 h3.symm
      | exact huv.2 (by subst h4; simp)
  have hstay : ∀ {u v : N.ComplexIdx},
      Relation.ReflTransGen (N.linkageGraph.deleteEdges {s(a, b)}).Adj u v → u = a → v = a := by
    intro u v hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih =>
      intro hu
      exact absurd (ih hu) (hno_step _ _ hstep)
  exact hadj.ne (hstay hreach rfl).symm

/-- The Schlögl network is regular (`RegularNetwork`). -/
theorem regular : N.RegularNetwork := by
  refine ⟨?_, ?_, fun y y' hadj _ _ => cutPair_of_adj hadj⟩
  · -- Consistent: unit flux α ≡ 1
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    funext s
    cases s
    have h4 : (Finset.univ : Finset Rxn) = {Rxn.r01, Rxn.r10, Rxn.r23, Rxn.r32} := rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, h4,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, reactionVector_apply, reaction,
      c0, c1, c2, c3, Pi.zero_apply]
    norm_num
  · -- One terminal SLC per linkage class (weakly reversible ⇒ linked ↔ strongly linked)
    intro θ
    obtain ⟨c, rfl⟩ := Quotient.exists_rep θ
    refine ⟨Quotient.mk N.stronglyLinkedSetoid c, ⟨rfl, all_terminal c⟩, ?_⟩
    intro σ ⟨hlink, _⟩
    obtain ⟨d, rfl⟩ := Quotient.exists_rep σ
    have hld : N.Linked d.val c.val := Quotient.exact hlink
    have hreach : N.linkageGraph.Reachable d c := (linked_iff_reachable N d c).mp hld
    have hsl_of_adj : ∀ u v : N.ComplexIdx, N.linkageGraph.Adj u v → N.StronglyLinked u.val v.val := by
      intro u v hadj
      rcases hadj.2 with ⟨r, hs, ht⟩ | ⟨r, hs, ht⟩
      · exact ⟨hs ▸ ht ▸ N.reaches_of_reaction r, hs ▸ ht ▸ weaklyReversible r⟩
      · exact ⟨hs ▸ ht ▸ weaklyReversible r, hs ▸ ht ▸ N.reaches_of_reaction r⟩
    have hsl_of_rtg : ∀ {u v : N.ComplexIdx},
        Relation.ReflTransGen N.linkageGraph.Adj u v → N.StronglyLinked u.val v.val := by
      intro u v hr
      induction hr with
      | refl => exact StronglyLinked.refl N _
      | tail _ hstep ih => exact ih.trans (hsl_of_adj _ _ hstep)
    exact Quotient.sound (hsl_of_rtg ((N.linkageGraph.reachable_iff_reflTransGen d c).mp hreach))

/-- Feinberg confluence vector `g`: `+1` at `0` and `3A`, `−1` at `A` and `2A`. -/
def g : N.ComplexIdx → ℝ := fun c =>
  if c = idx0 ∨ c = idx3 then 1 else -1

/-- Positive flux `α₀` realizing `∂ α₀ = g`: `r01 = 1, r10 = 2, r23 = 2, r32 = 1`. -/
def α₀ : Rxn → ℝ
  | .r01 => 1
  | .r10 => 2
  | .r23 => 2
  | .r32 => 1

lemma α₀_pos (r : Rxn) : 0 < α₀ r := by cases r <;> norm_num [α₀]

lemma g_idx0 : g idx0 = 1 := by simp [g]
lemma g_idx1 : g idx1 = -1 := by simp [g, idx_ne.1.symm, idx_ne.2.2.2.2.1]
lemma g_idx2 : g idx2 = -1 := by simp [g, idx_ne.2.1.symm, idx_ne.2.2.2.2.2]
lemma g_idx3 : g idx3 = 1 := by simp [g]

lemma incidenceMap_α₀ : N.incidenceMap α₀ = g := by
  funext c
  have h4 : (Finset.univ : Finset Rxn) = {Rxn.r01, Rxn.r10, Rxn.r23, Rxn.r32} := rfl
  rw [incidenceMap_apply, h4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, α₀]
  have hs01 : N.sourceIdx Rxn.r01 = idx0 := rfl
  have ht01 : N.targetIdx Rxn.r01 = idx1 := rfl
  have hs10 : N.sourceIdx Rxn.r10 = idx1 := rfl
  have ht10 : N.targetIdx Rxn.r10 = idx0 := rfl
  have hs23 : N.sourceIdx Rxn.r23 = idx2 := rfl
  have ht23 : N.targetIdx Rxn.r23 = idx3 := rfl
  have hs32 : N.sourceIdx Rxn.r32 = idx3 := rfl
  have ht32 : N.targetIdx Rxn.r32 = idx2 := rfl
  rw [hs01, ht01, hs10, ht10, hs23, ht23, hs32, ht32]
  rcases complex_cases c with rfl | rfl | rfl | rfl
  · rw [g_idx0]
    simp only [ite_true, idx_ne.1.symm, idx_ne.2.1.symm, idx_ne.2.2.1.symm, ite_false]
    norm_num
  · rw [g_idx1]
    simp only [ite_true, idx_ne.1, idx_ne.2.2.2.1.symm, idx_ne.2.2.2.2.1.symm, ite_false]
    norm_num
  · rw [g_idx2]
    simp only [ite_true, idx_ne.2.1, idx_ne.2.2.2.1, idx_ne.2.2.2.2.2.symm, ite_false]
    norm_num
  · rw [g_idx3]
    simp only [ite_true, idx_ne.2.2.1, idx_ne.2.2.2.2.1, idx_ne.2.2.2.2.2, ite_false]
    norm_num

/-- `g` is a Feinberg confluence vector for the Schlögl network. -/
theorem isFeinbergConfluenceVector_g : N.IsFeinbergConfluenceVector g := by
  refine ⟨?_, ?_, α₀, α₀_pos, incidenceMap_α₀⟩
  · rw [← incidenceMap_α₀, N.incidenceMap_mem_deficiencySubspace_iff]
    intro s; cases s
    have h4 : (Finset.univ : Finset Rxn) = {Rxn.r01, Rxn.r10, Rxn.r23, Rxn.r32} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, α₀, reactionVector_apply, reaction, c0, c1, c2, c3]
    norm_num
  · intro h0
    have := congrFun h0 idx0
    rw [g_idx0, Pi.zero_apply] at this
    norm_num at this

/-- Shelf partition placing `{0, A}` on the lower shelf and `{2A, 3A}` on the upper shelf. -/
def sp : N.ShelfPartition where
  shelf c := if c = idx0 ∨ c = idx1 then Shelf.lower else Shelf.upper
  nonterminal_middle c hc := absurd (all_terminal c) hc
  sameClass_sameShelf c d hsl := by
    have hreach : N.linkageGraph.Reachable c d := (linked_iff_reachable N c d).mp hsl.linked
    have hpres : ∀ {u v : N.ComplexIdx},
        Relation.ReflTransGen N.linkageGraph.Adj u v →
        (u = idx0 ∨ u = idx1 ↔ v = idx0 ∨ v = idx1) := by
      intro u v hr
      induction hr with
      | refl => exact Iff.rfl
      | tail _ hstep ih =>
        rw [ih]
        rcases (adj_iff _ _).mp hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [idx_ne.2.1.symm, idx_ne.2.2.1.symm, idx_ne.2.2.2.1.symm, idx_ne.2.2.2.2.1.symm]
    have hiff := hpres ((N.linkageGraph.reachable_iff_reflTransGen c d).mp hreach)
    simp only [hiff]

lemma sp_idx0 : sp.shelf idx0 = Shelf.lower := by simp [sp]
lemma sp_idx1 : sp.shelf idx1 = Shelf.lower := by simp [sp]
lemma sp_idx2 : sp.shelf idx2 = Shelf.upper := by simp [sp, idx_ne.2.1.symm, idx_ne.2.2.2.1.symm]
lemma sp_idx3 : sp.shelf idx3 = Shelf.upper := by simp [sp, idx_ne.2.2.1.symm, idx_ne.2.2.2.2.1.symm]

lemma cutComponent_singleton {a b : N.ComplexIdx} (hadj : N.linkageGraph.Adj a b) :
    N.cutComponent a b = {a} := by
  ext v
  rw [mem_cutComponent, Finset.mem_singleton]
  constructor
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have hno_step : ∀ u w : N.ComplexIdx,
        (N.linkageGraph.deleteEdges {s(a, b)}).Adj u w → u ≠ a := by
      intro u w huw hu
      rw [hu] at huw
      rw [SimpleGraph.deleteEdges_adj] at huw
      have h1 := (adj_iff a b).mp hadj
      have h2 := (adj_iff a w).mp huw.1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      all_goals
        first
        | exact idx_ne.1 h3
        | exact idx_ne.1 h3.symm
        | exact idx_ne.2.1 h3
        | exact idx_ne.2.1 h3.symm
        | exact idx_ne.2.2.1 h3
        | exact idx_ne.2.2.1 h3.symm
        | exact idx_ne.2.2.2.1 h3
        | exact idx_ne.2.2.2.1 h3.symm
        | exact idx_ne.2.2.2.2.1 h3
        | exact idx_ne.2.2.2.2.1 h3.symm
        | exact idx_ne.2.2.2.2.2 h3
        | exact idx_ne.2.2.2.2.2 h3.symm
        | exact huw.2 (by subst h4; simp)
    have hstay : ∀ {u w : N.ComplexIdx},
        Relation.ReflTransGen (N.linkageGraph.deleteEdges {s(a, b)}).Adj u w → u = a → w = a := by
      intro u w h; induction h with
      | refl => exact id
      | tail _ hs ih => intro hu; exact absurd (ih hu) (hno_step _ _ hs)
    exact hstay hr rfl
  · rintro rfl; exact SimpleGraph.Reachable.refl _

/-- Feinberg's Deficiency One Algorithm affirms capacity for the Schlögl network with `μ = 1`. -/
theorem feinbergDOAAffirmsCapacity : N.FeinbergDOAAffirmsCapacity := by
  let μ : Species → ℝ := fun _ => 1
  have hμ0 : μ ≠ 0 := fun h => by have := congrFun h Species.A; simp [μ] at this
  have hsc : N.SignCompatibleWithStoich μ := by
    refine ⟨N.reactionVector Rxn.r01, N.reactionVector_mem_stoichSubspace Rxn.r01, fun s => ?_⟩
    cases s
    simp [reactionVector_apply, reaction, c0, c1, μ]
  have hpair : ∀ c : N.ComplexIdx, CRNT.complexPairing c.val μ = (c.val Species.A : ℝ) := by
    intro c
    have h1 : (Finset.univ : Finset Species) = {Species.A} := rfl
    simp [CRNT.complexPairing, Complex.toRealVector_apply, μ, h1]
  refine ⟨g, isFeinbergConfluenceVector_g, sp, μ, hμ0, hsc, ?_, ?_, ?_, ?_⟩
  · intro y y' hrank
    rw [hpair y', hpair y]
    rcases complex_cases y with rfl | rfl | rfl | rfl <;>
      rcases complex_cases y' with rfl | rfl | rfl | rfl <;>
      (simp only [sp_idx0, sp_idx1, sp_idx2, sp_idx3, Shelf.rank] at hrank; try omega) <;>
      (simp only [idx0, idx1, idx2, idx3, c0, c1, c2, c3]; norm_num)
  · intro y y' hy _
    rcases complex_cases y with rfl | rfl | rfl | rfl
    · rw [sp_idx0] at hy; exact absurd hy (by decide)
    · rw [sp_idx1] at hy; exact absurd hy (by decide)
    · rw [sp_idx2] at hy; exact absurd hy (by decide)
    · rw [sp_idx3] at hy; exact absurd hy (by decide)
  · intro y y' hcut hyU
    have hcs : N.cutSum g y y' = g y := by
      rw [cutSum, cutComponent_singleton hcut.1, Finset.sum_singleton]
    rw [hcs, hpair y', hpair y]
    rcases (adj_iff y y').mp hcut.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sp_idx0] at hyU; exact absurd hyU (by decide)
    · rw [sp_idx1] at hyU; exact absurd hyU (by decide)
    · rw [g_idx2]; exact ⟨by norm_num, fun _ => by simp [idx2, idx3, c2, c3]; norm_num, by norm_num⟩
    · rw [g_idx3]; exact ⟨fun _ => by simp [idx2, idx3, c2, c3]; norm_num, by norm_num, by norm_num⟩
  · intro y y' hcut hyL
    have hcs : N.cutSum g y y' = g y := by
      rw [cutSum, cutComponent_singleton hcut.1, Finset.sum_singleton]
    rw [hcs, hpair y', hpair y]
    rcases (adj_iff y y').mp hcut.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [g_idx0]; exact ⟨fun _ => by simp [idx0, idx1, c0, c1], by norm_num, by norm_num⟩
    · rw [g_idx1]; exact ⟨by norm_num, fun _ => by simp [idx0, idx1, c0, c1], by norm_num⟩
    · rw [sp_idx2] at hyL; exact absurd hyL (by decide)
    · rw [sp_idx3] at hyL; exact absurd hyL (by decide)

/-- **Certified multistationarity capacity of the Schlögl network** directly from Feinberg's
Deficiency One Algorithm (`feinbergDOA_implies_hasMultistationarityCapacity`). -/
theorem hasMultistationarityCapacity : N.HasMultistationarityCapacity :=
  N.feinbergDOA_implies_hasMultistationarityCapacity regular feinbergDOAAffirmsCapacity

end SchloglDOAExample

end Network
end CRNT
