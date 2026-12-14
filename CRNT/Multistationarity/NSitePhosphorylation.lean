import CRNT.Core
import CRNT.Open.Augmentation
import CRNT.Multistationarity.TwoReactionNondegenerate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# General-$n$ sequential distributive $n$-site phosphorylation: $2n - 1$ positive steady states

This module proves in full generality (for **every** $n \ge 1$) that the sequential distributive
$n$-site phosphorylation/dephosphorylation chemical reaction network with kinase $E$ and
phosphatase $F$,
```text
S_i + E  ⇌  ES_i  →  S_{i+1} + E        (i = 0, …, n - 1)
S_{i+1} + F  ⇌  FS_{i+1}  →  S_i + F    (i = 0, …, n - 1)
```
admits positive mass-action rate constants and **$2n - 1$ pairwise distinct positive steady
states** lying in a **single stoichiometric compatibility class** (matching the Wang–Sontag upper
bound $2n - 1$).

## Proof architecture

For $n = 1$, $2n - 1 = 1$ and the steady state $E = F = S_0 = S_1 = ES_0 = FS_1 = 1$ with unit
rates suffices.

For $n \ge 2$, we formalize the explicit dyadic-power parameterization (building on the
Wang–Sontag / Conradi–Shiu / Feliu–Wiuf reduction and the dyadic-power construction lineage in
`left-to-solve-biology` PRs #106, #255, #514, #571) with base $q = 2^{16}$ and $w = 2^{-8}$:
* $g(i) = 4(n-1)i - 2i(i-1)$, $G_i = q^{g(i)}$, $T_i = q^{g(i)-2i-1}$,
  $P_i = q^{g(\min(i, n-1))}$, $A_i = G_i - T_{i-1}$, $\hat B_i = G_i - T_i$;
* $M = q^{4n-1}$, $\varepsilon = q^{-2n}$, $r = 1 - \varepsilon$,
  $E_{\mathrm{tot}} = r M$, $F_{\mathrm{tot}} = M$, $S_{\mathrm{tot}} = (1 + r) M$;
* $(a_i, b_i, c_i) = (2 A_i \hat B_i / P_i, \hat B_i, \hat B_i)$ and
  $(d_i, e_i, f_i) = (2 A_i \hat B_i / P_{i+1}, A_i, A_i)$.

1. **Exact 1D reduction.** For any $u \in (0, r)$ solving
   `U(u) = (r - u)(1 - u) P(u) G(u) - M u (1 + u) H(u)^2 = 0`, explicit positive expressions in $u$
   define a positive mass-action steady state with conservation totals
   $(E_{\mathrm{tot}}, F_{\mathrm{tot}}, S_{\mathrm{tot}})$ and enzyme ratio $E / F = u$.
2. **Stoichiometric compatibility.** Any two concentrations with the same
   $(E_{\mathrm{tot}}, F_{\mathrm{tot}}, S_{\mathrm{tot}})$ differ by an explicit linear
   combination of the reaction vectors, so all $2n - 1$ steady states lie in the same
   stoichiometric compatibility class.
3. **Geometric tail bounds and IVT.** On $2n - 2$ ordinary brackets
   $[\frac{1}{2} q^c, 2 q^c]$ ($c = -4(n-1-i) \pm 1$, $i = 0, \dots, n-2$) and the final bracket
   $[1 - 2w, 1 - w/2]$, a single dominant monomial beats the geometric tail of all other terms
   (normalized tail $\le 8/q$), forcing opposite signs of `U` at the two endpoints. Applying the
   intermediate value theorem on each of the $2n - 1$ pairwise disjoint brackets yields $2n - 1$
   distinct positive steady states.

Nothing here is an axiom or a `sorry`.
-/

open Finset

namespace CRNT
namespace Network
namespace NSitePhosphorylation

/-! ## Section 1: The $n$-site sequential distributive phosphorylation network -/

/-- Species of the $n$-site sequential distributive phosphorylation network:
kinase `E`, phosphatase `F`, substrate phosphoforms `S 0, …, S n`,
kinase–substrate intermediates `X 0, …, X (n-1)`, and phosphatase–substrate intermediates
`Y 0, …, Y (n-1)`. -/
inductive NSiteSpecies (n : ℕ) where
  | E : NSiteSpecies n
  | F : NSiteSpecies n
  | S : Fin (n + 1) → NSiteSpecies n
  | X : Fin n → NSiteSpecies n
  | Y : Fin n → NSiteSpecies n
  deriving DecidableEq

private def speciesEquiv (n : ℕ) :
    NSiteSpecies n ≃ Unit ⊕ Unit ⊕ Fin (n + 1) ⊕ Fin n ⊕ Fin n where
  toFun
    | .E => Sum.inl ()
    | .F => Sum.inr (Sum.inl ())
    | .S k => Sum.inr (Sum.inr (Sum.inl k))
    | .X i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .Y i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl () => .E
    | Sum.inr (Sum.inl ()) => .F
    | Sum.inr (Sum.inr (Sum.inl k)) => .S k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .X i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .Y i
  left_inv := by rintro (_ | _ | k | i | i) <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩ | k | i | i) <;> rfl

instance (n : ℕ) : Fintype (NSiteSpecies n) :=
  Fintype.ofEquiv _ (speciesEquiv n).symm

/-- Pair complex `s₁ + s₂` (for `s₁ ≠ s₂`). -/
private def pairComplex {n : ℕ} (s₁ s₂ : NSiteSpecies n) : Complex (NSiteSpecies n) :=
  fun s => (if s = s₁ then 1 else 0) + (if s = s₂ then 1 else 0)

/-- The six reaction types at step `i : Fin n`:
* `0`: `E + S_i → X_i` (rate `a_i`)
* `1`: `X_i → E + S_i` (rate `b_i`)
* `2`: `X_i → E + S_{i+1}` (rate `c_i`)
* `3`: `F + S_{i+1} → Y_i` (rate `d_i`)
* `4`: `Y_i → F + S_{i+1}` (rate `e_i`)
* `5`: `Y_i → F + S_i` (rate `f_i`). -/
def nsiteReaction (n : ℕ) (r : Fin n × Fin 6) : Reaction (NSiteSpecies n) :=
  let i := r.1
  let s_lo : NSiteSpecies n := .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let s_hi : NSiteSpecies n := .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  match r.2 with
  | 0 => { source := pairComplex .E s_lo, target := singletonComplex (.X i) }
  | 1 => { source := singletonComplex (.X i), target := pairComplex .E s_lo }
  | 2 => { source := singletonComplex (.X i), target := pairComplex .E s_hi }
  | 3 => { source := pairComplex .F s_hi, target := singletonComplex (.Y i) }
  | 4 => { source := singletonComplex (.Y i), target := pairComplex .F s_hi }
  | 5 => { source := singletonComplex (.Y i), target := pairComplex .F s_lo }

/-- The sequential distributive $n$-site phosphorylation/dephosphorylation network. -/
def nsiteNetwork (n : ℕ) : Network (NSiteSpecies n) where
  R := Fin n × Fin 6
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := nsiteReaction n

/-! ## Section 2: Mass-action vector field and steady-state sufficiency -/

private theorem massActionMonomial_pair {n : ℕ} {s₁ s₂ : NSiteSpecies n} (hne : s₁ ≠ s₂)
    (x : Concentration (NSiteSpecies n)) :
    (pairComplex s₁ s₂).massActionMonomial x = x s₁ * x s₂ := by
  unfold Complex.massActionMonomial pairComplex
  rw [← mul_prod_erase univ _ (mem_univ s₁)]
  have hs₂ : s₂ ∈ univ.erase s₁ := mem_erase.mpr ⟨hne.symm, mem_univ s₂⟩
  rw [← mul_prod_erase (univ.erase s₁) _ hs₂]
  have h1 : x s₁ ^ ((if s₁ = s₁ then 1 else 0) + (if s₁ = s₂ then 1 else 0)) = x s₁ := by
    simp [hne]
  have h2 : x s₂ ^ ((if s₂ = s₁ then 1 else 0) + (if s₂ = s₂ then 1 else 0)) = x s₂ := by
    simp [hne.symm]
  have hrest : ∏ s ∈ (univ.erase s₁).erase s₂,
      x s ^ ((if s = s₁ then 1 else 0) + (if s = s₂ then 1 else 0)) = 1 := by
    refine prod_eq_one fun s hs => ?_
    have hns₂ : s ≠ s₂ := (mem_erase.mp hs).1
    have hns₁ : s ≠ s₁ := (mem_erase.mp (mem_erase.mp hs).2).1
    simp [hns₁, hns₂]
  rw [h1, h2, hrest, mul_one]

private theorem massActionMonomial_singleton {n : ℕ} (s₀ : NSiteSpecies n)
    (x : Concentration (NSiteSpecies n)) :
    (singletonComplex s₀).massActionMonomial x = x s₀ := by
  unfold Complex.massActionMonomial singletonComplex
  rw [← mul_prod_erase univ _ (mem_univ s₀)]
  have h1 : x s₀ ^ (Pi.single (M := fun _ => ℕ) s₀ 1 s₀) = x s₀ := by simp
  have hrest : ∏ s ∈ univ.erase s₀, x s ^ (Pi.single (M := fun _ => ℕ) s₀ 1 s) = 1 := by
    refine prod_eq_one fun s hs => ?_
    have hne : s ≠ s₀ := (mem_erase.mp hs).1
    simp [Pi.single_apply, hne]
  rw [h1, hrest, mul_one]

/-- If at every step `i : Fin n` the kinase complex equation, phosphatase complex equation,
and catalytic current equation vanish, then `x` is a mass-action steady state of `nsiteNetwork n`. -/
theorem nsite_isSteadyState_of_step_eqs {n : ℕ}
    (κ : (nsiteNetwork n).RateConstants) (x : Concentration (NSiteSpecies n))
    (hX : ∀ i : Fin n,
      κ.k (i, 0) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
        (κ.k (i, 1) + κ.k (i, 2)) * x (.X i))
    (hY : ∀ i : Fin n,
      κ.k (i, 3) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
        (κ.k (i, 4) + κ.k (i, 5)) * x (.Y i))
    (hI : ∀ i : Fin n, κ.k (i, 2) * x (.X i) = κ.k (i, 5) * x (.Y i)) :
    (nsiteNetwork n).IsMassActionSteadyState κ x := by
  intro s
  rw [massActionVectorField_apply]
  change (∑ r : Fin n × Fin 6, _) = 0
  rw [Fintype.sum_prod_type]
  -- Evaluate the 6-term inner sum at each step `i : Fin n` and show it is `0` for every species `s`!
  refine sum_eq_zero fun i _ => ?_
  rw [Fin.sum_univ_six]
  have hE_ne : ∀ k : Fin (n + 1), (NSiteSpecies.E : NSiteSpecies n) ≠ .S k := by intro k h; cases h
  have hF_ne : ∀ k : Fin (n + 1), (NSiteSpecies.F : NSiteSpecies n) ≠ .S k := by intro k h; cases h
  have hr0 : (nsiteNetwork n).massActionRate κ (i, 0) x =
      κ.k (i, 0) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_pair (hE_ne _)]
  have hr1 : (nsiteNetwork n).massActionRate κ (i, 1) x = κ.k (i, 1) * x (.X i) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_singleton]
  have hr2 : (nsiteNetwork n).massActionRate κ (i, 2) x = κ.k (i, 2) * x (.X i) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_singleton]
  have hr3 : (nsiteNetwork n).massActionRate κ (i, 3) x =
      κ.k (i, 3) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_pair (hF_ne _)]
  have hr4 : (nsiteNetwork n).massActionRate κ (i, 4) x = κ.k (i, 4) * x (.Y i) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_singleton]
  have hr5 : (nsiteNetwork n).massActionRate κ (i, 5) x = κ.k (i, 5) * x (.Y i) := by
    simp only [massActionRate, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_singleton]
  rw [hr0, hr1, hr2, hr3, hr4, hr5]
  have hXi := hX i
  have hYi := hY i
  have hIi := hI i
  cases s with
  | E =>
    simp only [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    norm_num; linarith
  | F =>
    simp only [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    norm_num; linarith
  | X j =>
    simp only [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    by_cases hji : j = i
    · subst hji; norm_num; linarith
    · simp [hji]
  | Y j =>
    simp only [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    by_cases hji : j = i
    · subst hji; norm_num; linarith
    · simp [hji]
  | S k =>
    simp only [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have hne_lo_hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    by_cases hlo : k = ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    · subst hlo
      have hne : (NSiteSpecies.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : NSiteSpecies n) ≠
          .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := fun h => hne_lo_hi (NSiteSpecies.S.inj h)
      simp [hne]; linarith
    · by_cases hhi : k = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      · subst hhi
        have hne : (NSiteSpecies.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : NSiteSpecies n) ≠
            .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := fun h => hne_lo_hi (NSiteSpecies.S.inj h).symm
        simp [hne]; linarith
      · have hne1 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          fun h => hlo (NSiteSpecies.S.inj h)
        have hne2 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ :=
          fun h => hhi (NSiteSpecies.S.inj h)
        simp [hne1, hne2]

/-! ## Section 3: Stoichiometric compatibility from the three conservation totals -/

/-- Total kinase concentration `E + ∑ X_i`. -/
def totalE {n : ℕ} (x : NSiteSpecies n → ℝ) : ℝ :=
  x .E + ∑ i : Fin n, x (.X i)

/-- Total phosphatase concentration `F + ∑ Y_i`. -/
def totalF {n : ℕ} (x : NSiteSpecies n → ℝ) : ℝ :=
  x .F + ∑ i : Fin n, x (.Y i)

/-- Total substrate concentration `∑ S_k + ∑ X_i + ∑ Y_i`. -/
def totalS {n : ℕ} (x : NSiteSpecies n → ℝ) : ℝ :=
  (∑ k : Fin (n + 1), x (.S k)) + (∑ i : Fin n, x (.X i)) + (∑ i : Fin n, x (.Y i))

/-- Any two concentration vectors with the same `(totalE, totalF, totalS)` differ by an element
of `(nsiteNetwork n).stoichSubspace` (i.e., lie in the same stoichiometric compatibility class). -/
theorem sub_mem_stoichSubspace_of_same_totals {n : ℕ} {x y : NSiteSpecies n → ℝ}
    (hE : totalE x = totalE y) (hF : totalF x = totalF y) (hS : totalS x = totalS y) :
    x - y ∈ (nsiteNetwork n).stoichSubspace := by
  set z : NSiteSpecies n → ℝ := x - y
  have hzE : z .E + ∑ i : Fin n, z (.X i) = 0 := by
    simp only [z, Pi.sub_apply, sum_sub_distrib]
    unfold totalE at hE; linarith
  have hzF : z .F + ∑ i : Fin n, z (.Y i) = 0 := by
    simp only [z, Pi.sub_apply, sum_sub_distrib]
    unfold totalF at hF; linarith
  have hzS : (∑ k : Fin (n + 1), z (.S k)) + (∑ i : Fin n, z (.X i)) +
      (∑ i : Fin n, z (.Y i)) = 0 := by
    simp only [z, Pi.sub_apply, sum_sub_distrib]
    unfold totalS at hS; linarith
  -- Build the explicit linear combination in `stoichSubspace`!
  -- Reaction vector `(i, 0)` is `e(X i) - e(E) - e(S i)`.
  -- Reaction vector `(i, 3)` is `e(Y i) - e(F) - e(S (i+1))`.
  -- Sum `(i, 0) + (i, 2)` is `e(S (i+1)) - e(S i)`.
  let vX : Fin n → NSiteSpecies n → ℝ := fun i => (nsiteNetwork n).reactionVector (i, 0)
  let vY : Fin n → NSiteSpecies n → ℝ := fun i => (nsiteNetwork n).reactionVector (i, 3)
  let vS : Fin n → NSiteSpecies n → ℝ := fun i =>
    (nsiteNetwork n).reactionVector (i, 0) + (nsiteNetwork n).reactionVector (i, 2)
  have hvX_mem : ∀ i, vX i ∈ (nsiteNetwork n).stoichSubspace := fun i =>
    Submodule.subset_span ⟨(i, 0), rfl⟩
  have hvY_mem : ∀ i, vY i ∈ (nsiteNetwork n).stoichSubspace := fun i =>
    Submodule.subset_span ⟨(i, 3), rfl⟩
  have hvS_mem : ∀ i, vS i ∈ (nsiteNetwork n).stoichSubspace := fun i =>
    Submodule.add_mem _ (Submodule.subset_span ⟨(i, 0), rfl⟩) (Submodule.subset_span ⟨(i, 2), rfl⟩)
  -- Coefficients for the telescoping `vS` sum: `α i = ∑_{k > i} z'(S k)`
  let zS : Fin (n + 1) → ℝ := fun k =>
    z (.S k) +
      (if h : k.1 < n then z (.X ⟨k.1, h⟩) else 0) +
      (if h : 0 < k.1 then z (.Y ⟨k.1 - 1, by omega⟩) else 0)
  let α : Fin n → ℝ := fun i =>
    ∑ k ∈ univ.filter (fun k : Fin (n + 1) => i.1 < k.1), zS k
  have hcomb_mem :
      ((∑ i : Fin n, z (.X i) • vX i) + (∑ i : Fin n, z (.Y i) • vY i) +
        (∑ i : Fin n, α i • vS i)) ∈ (nsiteNetwork n).stoichSubspace := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvX_mem i)
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvY_mem i)
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvS_mem i)
  -- Show `z` equals this explicit linear combination coordinatewise!
  have hsum_zS : ∑ k : Fin (n + 1), zS k = 0 := by
    simp only [zS, sum_add_distrib]
    have hXsum : (∑ k : Fin (n + 1), if h : k.1 < n then z (.X ⟨k.1, h⟩) else 0) =
        ∑ i : Fin n, z (.X i) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last n : Fin (n + 1)).1 < n) := by simp
      simp only [hlast, dite_false, add_zero]
      refine sum_congr rfl fun i _ => ?_
      simp [i.2]
    have hYsum : (∑ k : Fin (n + 1), if h : 0 < k.1 then z (.Y ⟨k.1 - 1, by omega⟩) else 0) =
        ∑ i : Fin n, z (.Y i) := by
      rw [Fin.sum_univ_succ (f := fun k : Fin (n + 1) =>
        if h : 0 < k.1 then z (.Y ⟨k.1 - 1, by omega⟩) else 0)]
      have h0 : ¬ (0 < (0 : Fin (n + 1)).1) := by simp
      rw [dif_neg h0, zero_add]
      refine sum_congr rfl fun i _ => ?_
      have hpos_i : 0 < i.succ.1 := Nat.succ_pos i.1
      rw [dif_pos hpos_i]
      congr 2
    rw [hXsum, hYsum]; exact hzS
  suffices hzeq : z = (∑ i : Fin n, z (.X i) • vX i) + (∑ i : Fin n, z (.Y i) • vY i) +
      (∑ i : Fin n, α i • vS i) by
    rw [hzeq]; exact hcomb_mem
  ext s
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases s with
  | E =>
    have h1 : ∀ i : Fin n, vX i .E = -1 := fun i => by
      simp [vX, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h2 : ∀ i : Fin n, vY i .E = 0 := fun i => by
      simp [vY, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h3 : ∀ i : Fin n, vS i .E = 0 := fun i => by
      simp [vS, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    simp [h1, h2, h3]; linarith
  | F =>
    have h1 : ∀ i : Fin n, vX i .F = 0 := fun i => by
      simp [vX, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h2 : ∀ i : Fin n, vY i .F = -1 := fun i => by
      simp [vY, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h3 : ∀ i : Fin n, vS i .F = 0 := fun i => by
      simp [vS, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    simp [h1, h2, h3]; linarith
  | X j =>
    have h1 : ∀ i : Fin n, vX i (.X j) = if j = i then 1 else 0 := fun i => by
      simp only [vX, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
      by_cases h : j = i <;> simp [h]
    have h2 : ∀ i : Fin n, vY i (.X j) = 0 := fun i => by
      simp [vY, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h3 : ∀ i : Fin n, vS i (.X j) = 0 := fun i => by
      simp only [vS, Pi.add_apply, reactionVector_apply, nsiteNetwork, nsiteReaction,
        pairComplex, singletonComplex]
      by_cases h : j = i <;> simp [h]
    simp [h1, h2, h3]
  | Y j =>
    have h1 : ∀ i : Fin n, vX i (.Y j) = 0 := fun i => by
      simp [vX, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    have h2 : ∀ i : Fin n, vY i (.Y j) = if j = i then 1 else 0 := fun i => by
      simp only [vY, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
      by_cases h : j = i <;> simp [h]
    have h3 : ∀ i : Fin n, vS i (.Y j) = 0 := fun i => by
      simp [vS, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
    simp [h1, h2, h3]
  | S k =>
    have h1 : ∀ i : Fin n, vX i (.S k) = if k.1 = i.1 then -1 else 0 := fun i => by
      simp only [vX, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
      by_cases h : k.1 = i.1
      · have hk : k = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := Fin.ext h
        simp [hk, h]
      · have hk : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
          intro heq; exact h (congr_arg Fin.val (NSiteSpecies.S.inj heq))
        simp [hk, h]
    have h2 : ∀ i : Fin n, vY i (.S k) = if k.1 = i.1 + 1 then -1 else 0 := fun i => by
      simp only [vY, reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex]
      by_cases h : k.1 = i.1 + 1
      · have hk : k = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := Fin.ext h
        simp [hk, h]
      · have hk : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
          intro heq; exact h (congr_arg Fin.val (NSiteSpecies.S.inj heq))
        simp [hk, h]
    have h3 : ∀ i : Fin n, vS i (.S k) =
        (if k.1 = i.1 + 1 then (1 : ℝ) else 0) - (if k.1 = i.1 then 1 else 0) := fun i => by
      simp only [vS, Pi.add_apply, reactionVector_apply, nsiteNetwork, nsiteReaction,
        pairComplex, singletonComplex]
      have hne_lo_hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠
          ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      by_cases hlo : k.1 = i.1
      · have hk : k = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := Fin.ext hlo
        have hne : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
          rw [hk]; intro heq; exact hne_lo_hi (NSiteSpecies.S.inj heq)
        have hhi : k.1 ≠ i.1 + 1 := by omega
        simp [hk, hne, hlo, hhi]
      · by_cases hhi : k.1 = i.1 + 1
        · have hk : k = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := Fin.ext hhi
          have hne : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            rw [hk]; intro heq; exact hne_lo_hi (NSiteSpecies.S.inj heq).symm
          simp [hk, hne, hlo, hhi]
        · have hne1 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            intro heq; exact hlo (congr_arg Fin.val (NSiteSpecies.S.inj heq))
          have hne2 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
            intro heq; exact hhi (congr_arg Fin.val (NSiteSpecies.S.inj heq))
          simp [hne1, hne2, hlo, hhi]
    -- Evaluate each sum at `k`
    have hsum1 : (∑ i : Fin n, z (.X i) * vX i (.S k)) =
        -(if h : k.1 < n then z (.X ⟨k.1, h⟩) else 0) := by
      simp only [h1]
      by_cases hk : k.1 < n
      · rw [sum_eq_single (⟨k.1, hk⟩ : Fin n)]
        · simp [hk]
        · intro i _ hi
          have : k.1 ≠ i.1 := fun heq => hi (Fin.ext heq.symm)
          simp [this]
        · simp
      · simp only [hk, dite_false, neg_zero]
        refine sum_eq_zero fun i _ => ?_
        have : k.1 ≠ i.1 := by omega
        simp [this]
    have hsum2 : (∑ i : Fin n, z (.Y i) * vY i (.S k)) =
        -(if h : 0 < k.1 then z (.Y ⟨k.1 - 1, by omega⟩) else 0) := by
      simp only [h2]
      by_cases hk : 0 < k.1
      · rw [sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin n)]
        · have hkeq : k.1 = k.1 - 1 + 1 := by omega
          rw [dif_pos hk]; dsimp only; rw [if_pos hkeq]; ring
        · intro i _ hi
          have : k.1 ≠ i.1 + 1 := fun heq => hi (Fin.ext (by dsimp; omega))
          simp [this]
        · simp
      · simp only [hk, dite_false, neg_zero]
        refine sum_eq_zero fun i _ => ?_
        have : k.1 ≠ i.1 + 1 := by omega
        simp [this]
    have hsum3 : (∑ i : Fin n, α i * vS i (.S k)) = zS k := by
      simp only [h3, mul_sub, sum_sub_distrib]
      have hpos_part : (∑ i : Fin n, α i * if k.1 = i.1 + 1 then (1 : ℝ) else 0) =
          if h : 0 < k.1 then α ⟨k.1 - 1, by omega⟩ else 0 := by
        by_cases hk : 0 < k.1
        · rw [sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin n)]
          · have hkeq : k.1 = k.1 - 1 + 1 := by omega
            rw [dif_pos hk]; dsimp only; rw [if_pos hkeq, mul_one]
          · intro i _ hi
            have : k.1 ≠ i.1 + 1 := fun heq => hi (Fin.ext (by dsimp; omega))
            simp [this]
          · simp
        · simp only [hk, dite_false]
          refine sum_eq_zero fun i _ => ?_
          have : k.1 ≠ i.1 + 1 := by omega
          simp [this]
      have hneg_part : (∑ i : Fin n, α i * if k.1 = i.1 then (1 : ℝ) else 0) =
          if h : k.1 < n then α ⟨k.1, h⟩ else 0 := by
        by_cases hk : k.1 < n
        · rw [sum_eq_single (⟨k.1, hk⟩ : Fin n)]
          · simp [hk]
          · intro i _ hi
            have : k.1 ≠ i.1 := fun heq => hi (Fin.ext heq.symm)
            simp [this]
          · simp
        · simp only [hk, dite_false]
          refine sum_eq_zero fun i _ => ?_
          have : k.1 ≠ i.1 := by omega
          simp [this]
      rw [hpos_part, hneg_part]
      by_cases hk0 : 0 < k.1
      · by_cases hkn : k.1 < n
        · simp only [hk0, hkn, dite_true, α]
          have hfilt : univ.filter (fun j : Fin (n + 1) => k.1 - 1 < j.1) =
              insert k (univ.filter (fun j : Fin (n + 1) => k.1 < j.1)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · intro h; by_cases hj : j = k
              · exact Or.inl hj
              · right; have : j.1 ≠ k.1 := fun heq => hj (Fin.ext heq); omega
            · rintro (rfl | h) <;> omega
          have hnotmem : k ∉ univ.filter (fun j : Fin (n + 1) => k.1 < j.1) := by simp
          rw [hfilt, sum_insert hnotmem]; ring
        · -- `k.1 = n`
          simp only [hk0, hkn, dite_true, dite_false, sub_zero, α]
          have hfilt : univ.filter (fun j : Fin (n + 1) => k.1 - 1 < j.1) = {k} := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro h; apply Fin.ext; omega
            · rintro rfl; omega
          rw [hfilt, sum_singleton]
      · -- `k.1 = 0`
        by_cases hkn : k.1 < n
        · simp only [hk0, hkn, dite_false, dite_true, zero_sub, α]
          have hfilt : insert k (univ.filter (fun j : Fin (n + 1) => k.1 < j.1)) = univ := by
            ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, iff_true]
            by_cases hj : j = k
            · exact Or.inl hj
            · right; have : j.1 ≠ k.1 := fun h => hj (Fin.ext h); omega
          have hnotmem : k ∉ univ.filter (fun j : Fin (n + 1) => k.1 < j.1) := by simp
          have htot := hsum_zS
          rw [← hfilt, sum_insert hnotmem] at htot
          linarith
        · -- `n = 0`, `k = 0`
          simp only [hk0, hkn, dite_false, sub_self]
          have htot := hsum_zS
          have hk0_eq : k.1 = 0 := by omega
          have hn0 : n = 0 := by omega
          have huniv : (univ : Finset (Fin (n + 1))) = {k} := by
            ext j; simp only [mem_univ, mem_singleton, true_iff]
            apply Fin.ext; have := j.2; omega
          rw [huniv, sum_singleton] at htot
          linarith
    rw [hsum1, hsum2, hsum3]
    simp only [zS]; ring

/-! ## Section 4: Geometric tail bound lemma -/

/-- Sum of `ρ^h` for `1 ≤ h ≤ m` is at most `ρ / (1 - ρ)` when `0 ≤ ρ < 1`. -/
private theorem sum_geom_tail_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑ h ∈ Icc 1 m, ρ ^ h) ≤ ρ / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ h1m]
  have htel : (∑ h ∈ Icc 1 m, ρ ^ h) * (1 - ρ) = ρ - ρ ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hsub : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : k + 1 ∉ Icc 1 k := by simp
      rw [hsub, sum_insert hnm, add_mul, ih, pow_succ]
      ring
  rw [htel]
  linarith [pow_nonneg hρ0 (m + 1)]

/-- **Universal dominant-monomial tail bound:** for any exponent sequence `a : ℕ → ℤ`, index
`b < N`, shift `c : ℤ`, and `u ∈ [(1/2) q^c, 2 q^c]`, if stepping away from `b` on either side
decreases the exponent by at least `1`, then the normalized polynomial sum
`(∑_{l < N} q^{a l} u^l) / (q^{a b} u^b)` lies in `[1, 1 + 8 / q]`. -/
private theorem dominant_term_bounds {q : ℝ} (hq : 4 ≤ q) {N b : ℕ} (hb : b < N)
    {a : ℕ → ℤ} {c : ℤ} {u : ℝ}
    (hlo : (1 / 2 : ℝ) * q ^ c ≤ u) (hhi : u ≤ 2 * q ^ c)
    (hleft : ∀ l, l < b → 1 ≤ a (l + 1) - a l + c)
    (hright : ∀ l, b ≤ l → l + 1 < N → a (l + 1) - a l + c ≤ -1) :
    let Z : ℕ → ℝ := fun l => q ^ (a l) * u ^ l
    1 ≤ (∑ l ∈ range N, Z l) / Z b ∧ (∑ l ∈ range N, Z l) / Z b ≤ 1 + 8 / q := by
  intro Z
  have hqpos : 0 < q := by linarith
  have hupos : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) (zpow_pos hqpos c)) hlo
  have hZpos : ∀ l, 0 < Z l := fun l => mul_pos (zpow_pos hqpos (a l)) (pow_pos hupos l)
  set ρ : ℝ := 2 / q with hρ_def
  have hρpos : 0 < ρ := by positivity
  have hρlt1 : ρ < 1 := by rw [hρ_def, div_lt_one hqpos]; linarith
  have hρhalf : (1 / 2 : ℝ) ≤ 1 - ρ := by
    rw [hρ_def]
    have h2q : 2 / q ≤ 1 / 2 := by rw [div_le_iff₀ hqpos]; linarith
    linarith
  -- Left step bound: `Z l ≤ ρ * Z (l + 1)` for `l < b`
  have hstepL : ∀ l, l < b → Z l ≤ ρ * Z (l + 1) := by
    intro l hl
    have hgap : (1 : ℤ) ≤ a (l + 1) - a l + c := hleft l hl
    have hqpow : q ^ (1 : ℤ) ≤ q ^ (a (l + 1) - a l + c) :=
      zpow_le_zpow_right₀ (by linarith) hgap
    have hqpow' : q * q ^ (a l) ≤ q ^ (a (l + 1)) * q ^ c := by
      have : q ^ (a (l + 1) - a l + c) = q ^ (a (l + 1)) * q ^ c / q ^ (a l) := by
        rw [zpow_add₀ hqpos.ne', zpow_sub₀ hqpos.ne']; ring
      rw [this, zpow_one, le_div_iff₀ (zpow_pos hqpos (a l))] at hqpow
      exact hqpow
    have h1 : q * Z l ≤ 2 * Z (l + 1) := by
      simp only [Z, pow_succ]
      calc q * (q ^ (a l) * u ^ l)
          = (q * q ^ (a l)) * u ^ l := by ring
        _ ≤ (q ^ (a (l + 1)) * q ^ c) * u ^ l :=
            mul_le_mul_of_nonneg_right hqpow' (pow_nonneg hupos.le l)
        _ ≤ 2 * (q ^ (a (l + 1)) * (u ^ l * u)) := by
            have hq2u : q ^ c ≤ 2 * u := by linarith
            calc (q ^ (a (l + 1)) * q ^ c) * u ^ l
                ≤ (q ^ (a (l + 1)) * (2 * u)) * u ^ l := by
                  gcongr
              _ = 2 * (q ^ (a (l + 1)) * (u ^ l * u)) := by ring
    rw [hρ_def, div_mul_eq_mul_div, le_div_iff₀ hqpos]
    linarith
  -- Right step bound: `Z (l + 1) ≤ ρ * Z l` for `b ≤ l`, `l + 1 < N`
  have hstepR : ∀ l, b ≤ l → l + 1 < N → Z (l + 1) ≤ ρ * Z l := by
    intro l hbl hlN
    have hgap : a (l + 1) - a l + c ≤ -1 := hright l hbl hlN
    have hqpow : q ^ (a (l + 1) - a l + c) ≤ q ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) hgap
    have hqpow' : q * (q ^ (a (l + 1)) * q ^ c) ≤ q ^ (a l) := by
      have : q ^ (a (l + 1) - a l + c) = q ^ (a (l + 1)) * q ^ c / q ^ (a l) := by
        rw [zpow_add₀ hqpos.ne', zpow_sub₀ hqpos.ne']; ring
      rw [this, zpow_neg_one, div_le_iff₀ (zpow_pos hqpos (a l))] at hqpow
      have hmul_q := mul_le_mul_of_nonneg_left hqpow hqpos.le
      have hcancel : q * (q⁻¹ * q ^ (a l)) = q ^ (a l) := by
        rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
      linarith
    have h1 : q * Z (l + 1) ≤ 2 * Z l := by
      simp only [Z, pow_succ]
      calc q * (q ^ (a (l + 1)) * (u ^ l * u))
          ≤ q * (q ^ (a (l + 1)) * (u ^ l * (2 * q ^ c))) := by gcongr
        _ = 2 * (q * (q ^ (a (l + 1)) * q ^ c)) * u ^ l := by ring
        _ ≤ 2 * (q ^ (a l) * u ^ l) := by nlinarith [pow_pos hupos l]
    rw [hρ_def, div_mul_eq_mul_div, le_div_iff₀ hqpos]
    linarith
  -- Iterate left bound: `Z (b - h) ≤ ρ ^ h * Z b` for `h ≤ b`
  have hleft_pow : ∀ h, h ≤ b → Z (b - h) ≤ ρ ^ h * Z b := by
    intro h
    induction h with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : b - (k + 1) < b := by omega
      have hsucc : b - (k + 1) + 1 = b - k := by omega
      have h1 := hstepL (b - (k + 1)) hlt
      rw [hsucc] at h1
      calc Z (b - (k + 1)) ≤ ρ * Z (b - k) := h1
        _ ≤ ρ * (ρ ^ k * Z b) := mul_le_mul_of_nonneg_left (ih (by omega)) hρpos.le
        _ = ρ ^ (k + 1) * Z b := by rw [pow_succ]; ring
  -- Iterate right bound: `Z (b + h) ≤ ρ ^ h * Z b` for `b + h < N`
  have hright_pow : ∀ h, b + h < N → Z (b + h) ≤ ρ ^ h * Z b := by
    intro h
    induction h with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstepR (b + k) (by omega) (by omega)
      calc Z (b + (k + 1)) = Z (b + k + 1) := by ring_nf
        _ ≤ ρ * Z (b + k) := h1
        _ ≤ ρ * (ρ ^ k * Z b) := mul_le_mul_of_nonneg_left (ih (by omega)) hρpos.le
        _ = ρ ^ (k + 1) * Z b := by rw [pow_succ]; ring
  -- Lower bound: `Z b ≤ ∑ l ∈ range N, Z l`
  have hlower : 1 ≤ (∑ l ∈ range N, Z l) / Z b := by
    rw [one_le_div (hZpos b)]
    exact single_le_sum (fun l _ => (hZpos l).le) (mem_range.mpr hb)
  -- Upper bound: split `range N` into `{b}`, left `< b`, and right `> b`
  have hupper : (∑ l ∈ range N, Z l) / Z b ≤ 1 + 8 / q := by
    rw [div_le_iff₀ (hZpos b)]
    have hsplit : ∑ l ∈ range N, Z l =
        Z b + (∑ l ∈ range b, Z l) + (∑ l ∈ Ioo b N, Z l) := by
      have h1 : range N = insert b (range b ∪ Ioo b N) := by
        ext l; simp only [mem_range, mem_insert, mem_union, mem_Ioo]; omega
      have hnm : b ∉ range b ∪ Ioo b N := by simp
      have hdisj : Disjoint (range b) (Ioo b N) := by
        rw [Finset.disjoint_left]; intro l hl1 hl2
        simp only [mem_range] at hl1; simp only [mem_Ioo] at hl2; omega
      rw [h1, sum_insert hnm, sum_union hdisj]; ring
    rw [hsplit]
    -- Bound left sum
    have hLsum : ∑ l ∈ range b, Z l ≤ (ρ / (1 - ρ)) * Z b := by
      have hbij : ∑ l ∈ range b, Z l = ∑ h ∈ Icc 1 b, Z (b - h) := by
        refine sum_bij (fun l _ => b - l) (fun l hl => ?_) (fun l₁ hl₁ l₂ hl₂ h => ?_)
          (fun h hh => ?_) (fun l hl => ?_)
        · simp only [mem_range] at hl; simp only [mem_Icc]; omega
        · simp only [mem_range] at hl₁ hl₂; omega
        · simp only [mem_Icc] at hh
          exact ⟨b - h, mem_range.mpr (by omega), by omega⟩
        · simp only [mem_range] at hl; congr 1; omega
      rw [hbij]
      calc ∑ h ∈ Icc 1 b, Z (b - h)
          ≤ ∑ h ∈ Icc 1 b, ρ ^ h * Z b :=
            sum_le_sum fun h hh => hleft_pow h (mem_Icc.mp hh).2
        _ = (∑ h ∈ Icc 1 b, ρ ^ h) * Z b := (sum_mul _ _ _).symm
        _ ≤ (ρ / (1 - ρ)) * Z b :=
            mul_le_mul_of_nonneg_right (sum_geom_tail_le hρpos.le hρlt1 b) (hZpos b).le
    -- Bound right sum
    have hRsum : ∑ l ∈ Ioo b N, Z l ≤ (ρ / (1 - ρ)) * Z b := by
      have hbij : ∑ l ∈ Ioo b N, Z l = ∑ h ∈ Icc 1 (N - 1 - b), Z (b + h) := by
        refine sum_bij (fun l _ => l - b) (fun l hl => ?_) (fun l₁ hl₁ l₂ hl₂ h => ?_)
          (fun h hh => ?_) (fun l hl => ?_)
        · simp only [mem_Ioo] at hl; simp only [mem_Icc]; omega
        · simp only [mem_Ioo] at hl₁ hl₂; omega
        · simp only [mem_Icc] at hh
          exact ⟨b + h, mem_Ioo.mpr (by omega), by omega⟩
        · simp only [mem_Ioo] at hl; congr 1; omega
      rw [hbij]
      calc ∑ h ∈ Icc 1 (N - 1 - b), Z (b + h)
          ≤ ∑ h ∈ Icc 1 (N - 1 - b), ρ ^ h * Z b :=
            sum_le_sum fun h hh => hright_pow h (by have := (mem_Icc.mp hh).2; omega)
        _ = (∑ h ∈ Icc 1 (N - 1 - b), ρ ^ h) * Z b := (sum_mul _ _ _).symm
        _ ≤ (ρ / (1 - ρ)) * Z b :=
            mul_le_mul_of_nonneg_right (sum_geom_tail_le hρpos.le hρlt1 _) (hZpos b).le
    have htail : 2 * (ρ / (1 - ρ)) ≤ 8 / q := by
      have h1 : ρ / (1 - ρ) ≤ ρ / (1 / 2) :=
        div_le_div_of_nonneg_left hρpos.le (by norm_num) hρhalf
      have h2 : ρ / (1 / 2) = 4 / q := by rw [hρ_def]; ring
      have h3 : 2 * (4 / q) = 8 / q := by ring
      linarith
    nlinarith [hZpos b]
  exact ⟨hlower, hupper⟩

/-- Weighted geometric tail: `∑_{h=1}^m h ρ^h ≤ ρ / (1 - ρ)^2` when `0 ≤ ρ < 1`. -/
private theorem sum_geom_weighted_tail_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑ h ∈ Icc 1 m, (h : ℝ) * ρ ^ h) ≤ ρ / (1 - ρ) ^ 2 := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ (pow_pos h1m 2)]
  have htel : (∑ h ∈ Icc 1 m, (h : ℝ) * ρ ^ h) * (1 - ρ) ^ 2 =
      ρ - ((m : ℝ) + 1) * ρ ^ (m + 1) + (m : ℝ) * ρ ^ (m + 2) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hsub : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : k + 1 ∉ Icc 1 k := by simp
      rw [hsub, sum_insert hnm, add_mul, ih]
      push_cast
      rw [pow_succ ρ (k + 1), pow_succ ρ (k + 2)]
      ring
  rw [htel]
  have hrem : 0 ≤ ρ ^ (m + 1) * ((m : ℝ) * (1 - ρ) + 1) :=
    mul_nonneg (pow_nonneg hρ0 (m + 1)) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have heq : ρ - ((m : ℝ) + 1) * ρ ^ (m + 1) + (m : ℝ) * ρ ^ (m + 2) =
      ρ - ρ ^ (m + 1) * ((m : ℝ) * (1 - ρ) + 1) := by
    rw [pow_succ ρ (m + 1)]; ring
  linarith

/-- **Dominant-monomial elasticity bound:** under the same hypotheses as `dominant_term_bounds`,
the logarithmic derivative `dZ / Z = (∑ l * Z l) / (∑ Z l)` satisfies `|dZ / Z - b| ≤ 16 / q`. -/
private theorem dominant_term_deriv_bounds {q : ℝ} (hq : 4 ≤ q) {N b : ℕ} (hb : b < N)
    {a : ℕ → ℤ} {c : ℤ} {u : ℝ}
    (hlo : (1 / 2 : ℝ) * q ^ c ≤ u) (hhi : u ≤ 2 * q ^ c)
    (hleft : ∀ l, l < b → 1 ≤ a (l + 1) - a l + c)
    (hright : ∀ l, b ≤ l → l + 1 < N → a (l + 1) - a l + c ≤ -1) :
    let Z : ℕ → ℝ := fun l => q ^ (a l) * u ^ l
    |(∑ l ∈ range N, (l : ℝ) * Z l) / (∑ l ∈ range N, Z l) - (b : ℝ)| ≤ 16 / q := by
  intro Z
  have hqpos : 0 < q := by linarith
  have hupos : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) (zpow_pos hqpos c)) hlo
  have hZpos : ∀ l, 0 < Z l := fun l => mul_pos (zpow_pos hqpos (a l)) (pow_pos hupos l)
  have hSpos : 0 < ∑ l ∈ range N, Z l := sum_pos (fun l _ => hZpos l) ⟨b, mem_range.mpr hb⟩
  have hZb_le_S : Z b ≤ ∑ l ∈ range N, Z l :=
    single_le_sum (fun l _ => (hZpos l).le) (mem_range.mpr hb)
  set ρ : ℝ := 2 / q with hρ_def
  have hρpos : 0 < ρ := by positivity
  have hρlt1 : ρ < 1 := by rw [hρ_def, div_lt_one hqpos]; linarith
  have hρhalf : (1 / 2 : ℝ) ≤ 1 - ρ := by
    rw [hρ_def]
    have h2q : 2 / q ≤ 1 / 2 := by rw [div_le_iff₀ hqpos]; linarith
    linarith
  -- Reuse the same step bounds as `dominant_term_bounds`
  have hstepL : ∀ l, l < b → Z l ≤ ρ * Z (l + 1) := by
    intro l hl
    have hqpow : q ^ (1 : ℤ) ≤ q ^ (a (l + 1) - a l + c) :=
      zpow_le_zpow_right₀ (by linarith) (hleft l hl)
    have hqpow' : q * q ^ (a l) ≤ q ^ (a (l + 1)) * q ^ c := by
      have : q ^ (a (l + 1) - a l + c) = q ^ (a (l + 1)) * q ^ c / q ^ (a l) := by
        rw [zpow_add₀ hqpos.ne', zpow_sub₀ hqpos.ne']; ring
      rw [this, zpow_one, le_div_iff₀ (zpow_pos hqpos (a l))] at hqpow; exact hqpow
    have h1 : q * Z l ≤ 2 * Z (l + 1) := by
      simp only [Z, pow_succ]
      calc q * (q ^ (a l) * u ^ l) = (q * q ^ (a l)) * u ^ l := by ring
        _ ≤ (q ^ (a (l + 1)) * q ^ c) * u ^ l :=
            mul_le_mul_of_nonneg_right hqpow' (pow_nonneg hupos.le l)
        _ ≤ 2 * (q ^ (a (l + 1)) * (u ^ l * u)) := by
            have hq2u : q ^ c ≤ 2 * u := by linarith
            calc (q ^ (a (l + 1)) * q ^ c) * u ^ l
                ≤ (q ^ (a (l + 1)) * (2 * u)) * u ^ l := by gcongr
              _ = 2 * (q ^ (a (l + 1)) * (u ^ l * u)) := by ring
    rw [hρ_def, div_mul_eq_mul_div, le_div_iff₀ hqpos]; linarith
  have hstepR : ∀ l, b ≤ l → l + 1 < N → Z (l + 1) ≤ ρ * Z l := by
    intro l hbl hlN
    have hqpow : q ^ (a (l + 1) - a l + c) ≤ q ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (hright l hbl hlN)
    have hqpow' : q * (q ^ (a (l + 1)) * q ^ c) ≤ q ^ (a l) := by
      have : q ^ (a (l + 1) - a l + c) = q ^ (a (l + 1)) * q ^ c / q ^ (a l) := by
        rw [zpow_add₀ hqpos.ne', zpow_sub₀ hqpos.ne']; ring
      rw [this, zpow_neg_one, div_le_iff₀ (zpow_pos hqpos (a l))] at hqpow
      have hmul_q := mul_le_mul_of_nonneg_left hqpow hqpos.le
      have hcancel : q * (q⁻¹ * q ^ (a l)) = q ^ (a l) := by
        rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
      linarith
    have h1 : q * Z (l + 1) ≤ 2 * Z l := by
      simp only [Z, pow_succ]
      calc q * (q ^ (a (l + 1)) * (u ^ l * u))
          ≤ q * (q ^ (a (l + 1)) * (u ^ l * (2 * q ^ c))) := by gcongr
        _ = 2 * (q * (q ^ (a (l + 1)) * q ^ c)) * u ^ l := by ring
        _ ≤ 2 * (q ^ (a l) * u ^ l) := by nlinarith [pow_pos hupos l]
    rw [hρ_def, div_mul_eq_mul_div, le_div_iff₀ hqpos]; linarith
  have hleft_pow : ∀ h, h ≤ b → Z (b - h) ≤ ρ ^ h * Z b := by
    intro h; induction h with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstepL (b - (k + 1)) (by omega)
      rw [show b - (k + 1) + 1 = b - k by omega] at h1
      calc Z (b - (k + 1)) ≤ ρ * Z (b - k) := h1
        _ ≤ ρ * (ρ ^ k * Z b) := mul_le_mul_of_nonneg_left (ih (by omega)) hρpos.le
        _ = ρ ^ (k + 1) * Z b := by rw [pow_succ]; ring
  have hright_pow : ∀ h, b + h < N → Z (b + h) ≤ ρ ^ h * Z b := by
    intro h; induction h with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstepR (b + k) (by omega) (by omega)
      calc Z (b + (k + 1)) = Z (b + k + 1) := by ring_nf
        _ ≤ ρ * Z (b + k) := h1
        _ ≤ ρ * (ρ ^ k * Z b) := mul_le_mul_of_nonneg_left (ih (by omega)) hρpos.le
        _ = ρ ^ (k + 1) * Z b := by rw [pow_succ]; ring
  -- Rewrite numerator `∑ (l - b) Z l` and bound its absolute value by `(16 / q) * Z b`
  have hnum_eq : (∑ l ∈ range N, (l : ℝ) * Z l) / (∑ l ∈ range N, Z l) - (b : ℝ) =
      (∑ l ∈ range N, ((l : ℝ) - b) * Z l) / (∑ l ∈ range N, Z l) := by
    rw [sub_eq_iff_eq_add, div_add' _ _ _ hSpos.ne', mul_sum]
    congr 1; rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [hnum_eq, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
  have habs_le : |∑ l ∈ range N, ((l : ℝ) - b) * Z l| ≤
      (∑ l ∈ range b, ((b - l : ℕ) : ℝ) * Z l) + (∑ l ∈ Ioo b N, ((l - b : ℕ) : ℝ) * Z l) := by
    calc |∑ l ∈ range N, ((l : ℝ) - b) * Z l|
        ≤ ∑ l ∈ range N, |((l : ℝ) - b) * Z l| := abs_sum_le_sum_abs _ _
      _ = |((b : ℝ) - b) * Z b| + (∑ l ∈ range b, |((l : ℝ) - b) * Z l|) +
          (∑ l ∈ Ioo b N, |((l : ℝ) - b) * Z l|) := by
            have h1 : range N = insert b (range b ∪ Ioo b N) := by
              ext l; simp only [mem_range, mem_insert, mem_union, mem_Ioo]; omega
            have hnm : b ∉ range b ∪ Ioo b N := by simp
            have hdisj : Disjoint (range b) (Ioo b N) := by
              rw [Finset.disjoint_left]; intro l hl1 hl2
              simp only [mem_range] at hl1; simp only [mem_Ioo] at hl2; omega
            rw [h1, sum_insert hnm, sum_union hdisj]; ring
      _ = (∑ l ∈ range b, ((b - l : ℕ) : ℝ) * Z l) + (∑ l ∈ Ioo b N, ((l - b : ℕ) : ℝ) * Z l) := by
            simp only [sub_self, zero_mul, abs_zero, zero_add]
            congr 1
            · refine sum_congr rfl fun l hl => ?_
              have hlt : l < b := mem_range.mp hl
              rw [abs_mul, abs_of_pos (hZpos l), abs_of_neg (by
                have : (l : ℝ) < b := Nat.cast_lt.mpr hlt; linarith), Nat.cast_sub hlt.le]
              ring
            · refine sum_congr rfl fun l hl => ?_
              have hgt : b < l := (mem_Ioo.mp hl).1
              rw [abs_mul, abs_of_pos (hZpos l), abs_of_pos (by
                have : (b : ℝ) < l := Nat.cast_lt.mpr hgt; linarith), Nat.cast_sub hgt.le]
  have hLsum : ∑ l ∈ range b, ((b - l : ℕ) : ℝ) * Z l ≤ (ρ / (1 - ρ) ^ 2) * Z b := by
    have hbij : ∑ l ∈ range b, ((b - l : ℕ) : ℝ) * Z l =
        ∑ h ∈ Icc 1 b, (h : ℝ) * Z (b - h) := by
      refine sum_bij (fun l _ => b - l) (fun l hl => ?_) (fun l₁ hl₁ l₂ hl₂ h => ?_)
        (fun h hh => ?_) (fun l hl => ?_)
      · simp only [mem_range] at hl; simp only [mem_Icc]; omega
      · simp only [mem_range] at hl₁ hl₂; omega
      · simp only [mem_Icc] at hh; exact ⟨b - h, mem_range.mpr (by omega), by omega⟩
      · simp only [mem_range] at hl; congr 1; congr 1; omega
    rw [hbij]
    calc ∑ h ∈ Icc 1 b, (h : ℝ) * Z (b - h)
        ≤ ∑ h ∈ Icc 1 b, (h : ℝ) * (ρ ^ h * Z b) :=
          sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hleft_pow h (mem_Icc.mp hh).2) (Nat.cast_nonneg h)
      _ = (∑ h ∈ Icc 1 b, (h : ℝ) * ρ ^ h) * Z b := by
          rw [sum_mul]; exact sum_congr rfl fun h _ => by ring
      _ ≤ (ρ / (1 - ρ) ^ 2) * Z b :=
          mul_le_mul_of_nonneg_right (sum_geom_weighted_tail_le hρpos.le hρlt1 b) (hZpos b).le
  have hRsum : ∑ l ∈ Ioo b N, ((l - b : ℕ) : ℝ) * Z l ≤ (ρ / (1 - ρ) ^ 2) * Z b := by
    have hbij : ∑ l ∈ Ioo b N, ((l - b : ℕ) : ℝ) * Z l =
        ∑ h ∈ Icc 1 (N - 1 - b), (h : ℝ) * Z (b + h) := by
      refine sum_bij (fun l _ => l - b) (fun l hl => ?_) (fun l₁ hl₁ l₂ hl₂ h => ?_)
        (fun h hh => ?_) (fun l hl => ?_)
      · simp only [mem_Ioo] at hl; simp only [mem_Icc]; omega
      · simp only [mem_Ioo] at hl₁ hl₂; omega
      · simp only [mem_Icc] at hh; exact ⟨b + h, mem_Ioo.mpr (by omega), by omega⟩
      · simp only [mem_Ioo] at hl; congr 1; congr 1; omega
    rw [hbij]
    calc ∑ h ∈ Icc 1 (N - 1 - b), (h : ℝ) * Z (b + h)
        ≤ ∑ h ∈ Icc 1 (N - 1 - b), (h : ℝ) * (ρ ^ h * Z b) :=
          sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
            (hright_pow h (by have := (mem_Icc.mp hh).2; omega)) (Nat.cast_nonneg h)
      _ = (∑ h ∈ Icc 1 (N - 1 - b), (h : ℝ) * ρ ^ h) * Z b := by
          rw [sum_mul]; exact sum_congr rfl fun h _ => by ring
      _ ≤ (ρ / (1 - ρ) ^ 2) * Z b :=
          mul_le_mul_of_nonneg_right (sum_geom_weighted_tail_le hρpos.le hρlt1 _) (hZpos b).le
  have htail : 2 * (ρ / (1 - ρ) ^ 2) ≤ 16 / q := by
    have hsq : (1 / 4 : ℝ) ≤ (1 - ρ) ^ 2 := by nlinarith
    have h1 : ρ / (1 - ρ) ^ 2 ≤ ρ / (1 / 4) :=
      div_le_div_of_nonneg_left hρpos.le (by norm_num) hsq
    have h2 : ρ / (1 / 4) = 8 / q := by rw [hρ_def]; ring
    have h3 : 2 * (8 / q) = 16 / q := by ring
    linarith
  have hbound : (16 / q) * Z b ≤ (16 / q) * ∑ l ∈ range N, Z l :=
    mul_le_mul_of_nonneg_left hZb_le_S (by positivity)
  nlinarith [hZpos b]

/-! ## Section 5: Explicit dyadic-power parameterization for $n \ge 2$ -/

section Dyadic

/-- Base `q = 2^16 = 65536`. -/
private def qBase : ℝ := 65536

/-- `w = q^{-1/2} = 2^{-8} = 1/256`. -/
private noncomputable def wBase : ℝ := 1 / 256

private theorem qBase_pos : (0 : ℝ) < qBase := by norm_num [qBase]
private theorem qBase_ge_four : (4 : ℝ) ≤ qBase := by norm_num [qBase]
private theorem wBase_sq : wBase ^ 2 = qBase⁻¹ := by norm_num [wBase, qBase]

/-- Integer exponent `g(i) = 4(n - 1)i - 2i(i - 1)`. -/
private def gExp (n i : ℕ) : ℤ :=
  4 * ((n : ℤ) - 1) * i - 2 * i * ((i : ℤ) - 1)

/-- Integer exponent `g_T(i) = g(i) - 2i - 1`. -/
private def gTExp (n i : ℕ) : ℤ :=
  gExp n i - 2 * i - 1

/-- Integer exponent `g_P(k) = g(min(k, n - 1))`. -/
private def gPExp (n k : ℕ) : ℤ :=
  if k < n then gExp n k else gExp n (n - 1)

private theorem gExp_diff (n l : ℕ) :
    gExp n (l + 1) - gExp n l = 4 * ((n : ℤ) - (l + 1)) := by
  simp only [gExp, Nat.cast_add, Nat.cast_one]; ring

private theorem gTExp_diff (n l : ℕ) :
    gTExp n (l + 1) - gTExp n l = 4 * ((n : ℤ) - (l + 1)) - 2 := by
  simp only [gTExp, gExp, Nat.cast_add, Nat.cast_one]; ring

private theorem gPExp_diff (n l : ℕ) (hl : l < n) :
    gPExp n (l + 1) - gPExp n l = if l + 1 < n then 4 * ((n : ℤ) - (l + 1)) else 0 := by
  simp only [gPExp, hl, ite_true]
  split_ifs with hlt
  · exact gExp_diff n l
  · have heq : l = n - 1 := by omega
    rw [heq, sub_self]

private noncomputable def coeffG (n i : ℕ) : ℝ := qBase ^ gExp n i
private noncomputable def coeffT (n i : ℕ) : ℝ := qBase ^ gTExp n i
private noncomputable def coeffP (n k : ℕ) : ℝ := qBase ^ gPExp n k

private noncomputable def coeffA (n i : ℕ) : ℝ :=
  coeffG n i - if 0 < i then coeffT n (i - 1) else 0

private noncomputable def coeffBhat (n i : ℕ) : ℝ :=
  coeffG n i - if i + 1 < n then coeffT n i else 0

private theorem coeffG_pos (n i : ℕ) : 0 < coeffG n i := zpow_pos qBase_pos _
private theorem coeffT_pos (n i : ℕ) : 0 < coeffT n i := zpow_pos qBase_pos _
private theorem coeffP_pos (n k : ℕ) : 0 < coeffP n k := zpow_pos qBase_pos _

private theorem coeffA_pos {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i < n) : 0 < coeffA n i := by
  unfold coeffA
  split_ifs with h0
  · unfold coeffG coeffT
    apply sub_pos.mpr
    refine zpow_lt_zpow_right₀ (by norm_num [qBase]) ?_
    have hsub : gExp n i - gTExp n (i - 1) = 4 * (n : ℤ) - 2 * i - 1 := by
      have : i = (i - 1) + 1 := by omega
      have hd := gExp_diff n (i - 1)
      have hcast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      simp only [gTExp]
      rw [show gExp n i = gExp n ((i - 1) + 1) by rw [← this]]
      linarith
    omega
  · simpa using coeffG_pos n i

private theorem coeffBhat_pos {n : ℕ} {i : ℕ} : 0 < coeffBhat n i := by
  unfold coeffBhat
  split_ifs with hlt
  · unfold coeffG coeffT
    apply sub_pos.mpr
    refine zpow_lt_zpow_right₀ (by norm_num [qBase]) ?_
    simp only [gTExp]; omega
  · simpa using coeffG_pos n i

/-- Total phosphatase `M = q^{4n - 1}`. -/
private noncomputable def Mtot (n : ℕ) : ℝ := qBase ^ (4 * (n : ℤ) - 1)

/-- Enzyme-total defect `ε = q^{-2n}`. -/
private noncomputable def epsVal (n : ℕ) : ℝ := qBase ^ (-(2 * (n : ℤ)))

/-- Ratio `r = 1 - ε`. -/
private noncomputable def rVal (n : ℕ) : ℝ := 1 - epsVal n

private theorem Mtot_pos (n : ℕ) : 0 < Mtot n := zpow_pos qBase_pos _
private theorem epsVal_pos (n : ℕ) : 0 < epsVal n := zpow_pos qBase_pos _

private theorem epsVal_le {n : ℕ} (hn : 2 ≤ n) : epsVal n ≤ qBase ^ (-4 : ℤ) := by
  unfold epsVal
  exact zpow_le_zpow_right₀ (by norm_num [qBase]) (by omega)

/-- The six positive rate constants at each step `i : Fin n`. -/
private noncomputable def dyadicRates {n : ℕ} (hn : 2 ≤ n) :
    (nsiteNetwork n).RateConstants where
  k r :=
    let i := r.1.1
    match r.2 with
    | 0 => 2 * coeffA n i * coeffBhat n i / coeffP n i
    | 1 => coeffBhat n i
    | 2 => coeffBhat n i
    | 3 => 2 * coeffA n i * coeffBhat n i / coeffP n (i + 1)
    | 4 => coeffA n i
    | 5 => coeffA n i
  positive r := by
    rcases r with ⟨i, j⟩
    have hA := coeffA_pos hn i.2
    have hB := coeffBhat_pos (n := n) (i := i.1)
    have hP0 := coeffP_pos n i.1
    have hP1 := coeffP_pos n (i.1 + 1)
    fin_cases j <;> dsimp <;> positivity

/-- Polynomials `G(u)`, `T(u)`, `P(u)`, `A(u)`, `Bhat(u)`, `D(u)`, `H(u)`, `U(u)`. -/
private noncomputable def polyG (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, coeffG n i * u ^ i

private noncomputable def polyT (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range (n - 1), coeffT n i * u ^ i

private noncomputable def polyP (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), coeffP n k * u ^ k

private noncomputable def polyA (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, coeffA n i * u ^ i

private noncomputable def polyBhat (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, coeffBhat n i * u ^ i

private noncomputable def polyH (n : ℕ) (u : ℝ) : ℝ :=
  epsVal n * polyG n u + (rVal n - u) * polyT n u

private noncomputable def polyU (n : ℕ) (u : ℝ) : ℝ :=
  (rVal n - u) * (1 - u) * polyP n u * polyG n u -
    Mtot n * u * (1 + u) * polyH n u ^ 2

private theorem polyA_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    polyA n u = polyG n u - u * polyT n u := by
  unfold polyA polyG polyT coeffA
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  rw [mul_sum]
  have h1 : (∑ i ∈ range n, (if 0 < i then coeffT n (i - 1) else 0) * u ^ i) =
      ∑ i ∈ Ico 1 n, coeffT n (i - 1) * u ^ i := by
    have hrange : range n = insert 0 (Ico 1 n) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, sum_insert (by simp)]
    simp only [lt_self_iff_false, ite_false, zero_mul, zero_add]
    refine sum_congr rfl fun i hi => ?_
    have : 0 < i := (mem_Ico.mp hi).1
    simp [this]
  rw [h1]
  refine sum_bij (fun i _ => i - 1) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
    (fun j hj => ?_) (fun i hi => ?_)
  · simp only [mem_Ico] at hi; simp only [mem_range]; omega
  · simp only [mem_Ico] at hi₁ hi₂; omega
  · simp only [mem_range] at hj
    exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · simp only [mem_Ico] at hi
    rw [show u ^ i = u ^ (i - 1) * u by rw [← pow_succ, show i - 1 + 1 = i by omega]]
    ring

private theorem polyBhat_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    polyBhat n u = polyG n u - polyT n u := by
  unfold polyBhat polyG polyT coeffBhat
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  have hsplit : range n = insert (n - 1) (range (n - 1)) := by
    ext x; simp only [mem_range, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have hlast : ¬ (n - 1 + 1 < n) := by omega
  simp only [hlast, ite_false, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have : i + 1 < n := by simp only [mem_range] at hi; omega
  simp [this]

private theorem polyP_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    polyP n u = polyG n u + coeffG n (n - 1) * u ^ n := by
  unfold polyP polyG coeffP coeffG
  rw [sum_range_succ]
  have hlast : gPExp n n = gExp n (n - 1) := by simp [gPExp]
  rw [hlast]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  simp [gPExp, hlt]

private theorem polyG_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) : 0 < polyG n u := by
  unfold polyG
  exact sum_pos (fun i _ => mul_pos (coeffG_pos n i) (pow_pos hu i)) ⟨0, mem_range.mpr (by omega)⟩

private theorem polyT_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) : 0 < polyT n u := by
  unfold polyT
  exact sum_pos (fun i _ => mul_pos (coeffT_pos n i) (pow_pos hu i)) ⟨0, mem_range.mpr (by omega)⟩

private theorem polyH_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 < u) (hur : u < rVal n) :
    0 < polyH n u := by
  unfold polyH
  exact add_pos (mul_pos (epsVal_pos n) (polyG_pos hn hu0))
    (mul_pos (sub_pos.mpr hur) (polyT_pos hn hu0))

/-- Reconstructed positive steady state from a root `u ∈ (0, rVal n)` of `polyU n u = 0`. -/
private noncomputable def stateOfU (n : ℕ) (u : ℝ) : Concentration (NSiteSpecies n) :=
  let s := (rVal n - u) / (u * polyH n u)
  let F := Mtot n * polyH n u / ((1 - u) * polyG n u)
  let E := u * F
  fun
    | .E => E
    | .F => F
    | .S k => s * coeffP n k.1 * u ^ k.1
    | .X i => E * s * coeffA n i.1 * u ^ i.1
    | .Y i => F * s * coeffBhat n i.1 * u ^ (i.1 + 1)

private theorem stateOfU_positive {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hur : u < rVal n) : (stateOfU n u).Positive := by
  have h1mu : 0 < 1 - u := by
    have : rVal n < 1 := by unfold rVal; linarith [epsVal_pos n]
    linarith
  have hG := polyG_pos hn hu0
  have hH := polyH_pos hn hu0 hur
  have hM := Mtot_pos n
  have hs : 0 < (rVal n - u) / (u * polyH n u) := div_pos (sub_pos.mpr hur) (mul_pos hu0 hH)
  have hF : 0 < Mtot n * polyH n u / ((1 - u) * polyG n u) :=
    div_pos (mul_pos hM hH) (mul_pos h1mu hG)
  have hE : 0 < u * (Mtot n * polyH n u / ((1 - u) * polyG n u)) := mul_pos hu0 hF
  intro sp
  cases sp with
  | E => exact hE
  | F => exact hF
  | S k => exact mul_pos (mul_pos hs (coeffP_pos n k.1)) (pow_pos hu0 k.1)
  | X i => exact mul_pos (mul_pos (mul_pos hE hs) (coeffA_pos hn i.2)) (pow_pos hu0 i.1)
  | Y i => exact mul_pos (mul_pos (mul_pos hF hs) coeffBhat_pos) (pow_pos hu0 (i.1 + 1))

private theorem stateOfU_isSteadyState {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hur : u < rVal n) :
    (nsiteNetwork n).IsMassActionSteadyState (dyadicRates hn) (stateOfU n u) := by
  apply nsite_isSteadyState_of_step_eqs
  · intro i
    simp only [dyadicRates, stateOfU]
    have hP : coeffP n i.1 ≠ 0 := (coeffP_pos n i.1).ne'
    field_simp; ring
  · intro i
    simp only [dyadicRates, stateOfU]
    have hP : coeffP n (i.1 + 1) ≠ 0 := (coeffP_pos n (i.1 + 1)).ne'
    field_simp; ring
  · intro i
    simp only [dyadicRates, stateOfU]
    rw [pow_succ]; ring

private theorem stateOfU_totals {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hur : u < rVal n) (hroot : polyU n u = 0) :
    totalE (stateOfU n u) = rVal n * Mtot n ∧
    totalF (stateOfU n u) = Mtot n ∧
    totalS (stateOfU n u) = (1 + rVal n) * Mtot n := by
  have h1mu : 0 < 1 - u := by
    have : rVal n < 1 := by unfold rVal; linarith [epsVal_pos n]
    linarith
  have hG := polyG_pos hn hu0
  have hH := polyH_pos hn hu0 hur
  have hM := Mtot_pos n
  have hA := polyA_eq hn u
  have hB := polyBhat_eq hn u
  -- Evaluate the three sums in terms of `polyA`, `polyBhat`, `polyP`
  have hsumX : (∑ i : Fin n, stateOfU n u (.X i)) =
      stateOfU n u .E * ((rVal n - u) / (u * polyH n u)) * polyA n u := by
    simp only [stateOfU, polyA]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (u * (Mtot n * polyH n u / ((1 - u) * polyG n u))) *
        ((rVal n - u) / (u * polyH n u)) * coeffA n i * u ^ i)]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hsumY : (∑ i : Fin n, stateOfU n u (.Y i)) =
      stateOfU n u .F * ((rVal n - u) / (u * polyH n u)) * (u * polyBhat n u) := by
    simp only [stateOfU, polyBhat]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (Mtot n * polyH n u / ((1 - u) * polyG n u)) *
        ((rVal n - u) / (u * polyH n u)) * coeffBhat n i * u ^ (i + 1))]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hsumS : (∑ k : Fin (n + 1), stateOfU n u (.S k)) =
      ((rVal n - u) / (u * polyH n u)) * polyP n u := by
    simp only [stateOfU, polyP]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((rVal n - u) / (u * polyH n u)) * coeffP n k * u ^ k)]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => by ring
  -- Algebraic identities for `1 + s A` and `1 + s u Bhat`
  have hH_def : polyH n u = (1 - rVal n) * polyG n u + (rVal n - u) * polyT n u := by
    unfold polyH rVal; ring
  have hE_tot : totalE (stateOfU n u) = rVal n * Mtot n := by
    unfold totalE
    rw [hsumX]
    simp only [stateOfU]
    have hu_ne : u ≠ 0 := hu0.ne'
    have hH_ne : polyH n u ≠ 0 := hH.ne'
    have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
    have hG_ne : polyG n u ≠ 0 := hG.ne'
    rw [hA]
    field_simp
    rw [hH_def]; ring
  have hF_tot : totalF (stateOfU n u) = Mtot n := by
    unfold totalF
    rw [hsumY]
    simp only [stateOfU]
    have hu_ne : u ≠ 0 := hu0.ne'
    have hH_ne : polyH n u ≠ 0 := hH.ne'
    have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
    have hG_ne : polyG n u ≠ 0 := hG.ne'
    rw [hB]
    field_simp
    rw [hH_def]; ring
  have hS_tot : totalS (stateOfU n u) = (1 + rVal n) * Mtot n := by
    unfold totalS
    have h1 : (∑ i : Fin n, stateOfU n u (.X i)) = rVal n * Mtot n - stateOfU n u .E := by
      unfold totalE at hE_tot; linarith
    have h2 : (∑ i : Fin n, stateOfU n u (.Y i)) = Mtot n - stateOfU n u .F := by
      unfold totalF at hF_tot; linarith
    rw [hsumS, h1, h2]
    -- Need `s * P(u) - E - F = 0`, which is equivalent to `polyU n u = 0`!
    have hdiff : ((rVal n - u) / (u * polyH n u)) * polyP n u -
        stateOfU n u .E - stateOfU n u .F = 0 := by
      simp only [stateOfU]
      have hu_ne : u ≠ 0 := hu0.ne'
      have hH_ne : polyH n u ≠ 0 := hH.ne'
      have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
      have hG_ne : polyG n u ≠ 0 := hG.ne'
      have hU : (rVal n - u) * (1 - u) * polyP n u * polyG n u =
          Mtot n * u * (1 + u) * polyH n u ^ 2 := by
        unfold polyU at hroot; linarith
      field_simp
      linarith
    linarith
  exact ⟨hE_tot, hF_tot, hS_tot⟩

private theorem stateOfU_ratio {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hur : u < rVal n) :
    stateOfU n u .E / stateOfU n u .F = u := by
  have hF := (stateOfU_positive hn hu0 hur) .F
  simp only [stateOfU]
  exact mul_div_cancel_right₀ u hF.ne'

/-! ## Section 6: Sign changes of `polyU` on all $2n - 1$ disjoint brackets -/

private theorem polyU_continuous (n : ℕ) : Continuous (polyU n) := by
  unfold polyU polyP polyH polyG polyT
  fun_prop

private theorem ord_small_ineq {u r X Y W θ : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 1000) (hr1 : 999 / 1000 ≤ r) (hr2 : r ≤ 1)
    (hX1 : 1 ≤ X) (hX2 : X ≤ 1001 / 1000) (hY1 : 1 ≤ Y)
    (hW1 : 1 ≤ W) (hW2 : W ≤ 1001 / 1000) (hθ1 : 0 < θ) :
    (1 / 2 : ℝ) * (r - u) * (1 - u) * W * X < (1 + u) * ((r - u) * Y + θ * X) ^ 2 := by
  have hru1 : (99 / 100 : ℝ) ≤ r - u := by linarith
  have hru2 : r - u ≤ 1 := by linarith
  have h1u : 1 - u ≤ 1 := by linarith
  have hWX : W * X ≤ (11 / 10 : ℝ) := by nlinarith
  have h1 : (r - u) * (1 - u) ≤ 1 := by nlinarith
  have hprod : ((r - u) * (1 - u)) * (W * X) ≤ 1 * (11 / 10 : ℝ) :=
    mul_le_mul h1 hWX (by nlinarith) (by norm_num)
  have hLHS : (1 / 2 : ℝ) * (r - u) * (1 - u) * W * X ≤ (6 / 10 : ℝ) := by linarith
  have hbase : (99 / 100 : ℝ) ≤ (r - u) * Y + θ * X := by nlinarith
  have hsq : (9 / 10 : ℝ) ≤ ((r - u) * Y + θ * X) ^ 2 := by nlinarith
  have hRHS : (9 / 10 : ℝ) ≤ (1 + u) * ((r - u) * Y + θ * X) ^ 2 := by nlinarith
  linarith

private theorem ord_large_ineq {u r X Y W θ : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 1000) (hr1 : 999 / 1000 ≤ r) (hr2 : r ≤ 1)
    (hX1 : 1 ≤ X) (hX2 : X ≤ 1001 / 1000) (hY1 : 1 ≤ Y) (hY2 : Y ≤ 1001 / 1000)
    (hW1 : 1 ≤ W) (hθ1 : 0 < θ) (hθ2 : θ ≤ 1 / 1000) :
    (1 + u) * ((r - u) * Y + θ * X) ^ 2 < 2 * (r - u) * (1 - u) * W * X := by
  have hru1 : (99 / 100 : ℝ) ≤ r - u := by linarith
  have hru2 : r - u ≤ 1 := by linarith
  have h1u1 : (99 / 100 : ℝ) ≤ 1 - u := by linarith
  have hbase : (r - u) * Y + θ * X ≤ (105 / 100 : ℝ) := by nlinarith
  have hbase0 : 0 ≤ (r - u) * Y + θ * X := by nlinarith
  have hsq : ((r - u) * Y + θ * X) ^ 2 ≤ (111 / 100 : ℝ) := by nlinarith
  have hLHS : (1 + u) * ((r - u) * Y + θ * X) ^ 2 ≤ (12 / 10 : ℝ) := by nlinarith
  have hWX : (1 : ℝ) ≤ W * X := by nlinarith
  have h1 : (98 / 100 : ℝ) ≤ (r - u) * (1 - u) := by nlinarith
  have hprod : (98 / 100 : ℝ) * 1 ≤ ((r - u) * (1 - u)) * (W * X) :=
    mul_le_mul h1 hWX (by norm_num) (by nlinarith)
  have hRHS : (18 / 10 : ℝ) ≤ 2 * (r - u) * (1 - u) * W * X := by linarith
  linarith

private theorem fin_lo_ineq {w r X Y T : ℝ}
    (hw : 0 < w) (hu : (254 / 256 : ℝ) ≤ 1 - 2 * w)
    (hru : (199 / 100 : ℝ) * w ≤ r - (1 - 2 * w))
    (hX1 : 1 ≤ X) (hX2 : X ≤ 1001 / 1000) (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 1000) :
    w ^ 2 * (1 - 2 * w) * (1 + (1 - 2 * w)) * (X + T) ^ 2 <
      (r - (1 - 2 * w)) * (1 - (1 - 2 * w)) * (X + (1 - 2 * w)) * X := by
  set u := 1 - 2 * w
  have hu2 : u ≤ 1 := by linarith
  have hbase : X + T ≤ (105 / 100 : ℝ) := by linarith
  have hsq : (X + T) ^ 2 ≤ (111 / 100 : ℝ) := by nlinarith
  have hu1u : u * (1 + u) ≤ 2 := by nlinarith
  have hLHS : w ^ 2 * u * (1 + u) * (X + T) ^ 2 ≤ (25 / 10 : ℝ) * w ^ 2 := by
    have h1 : u * (1 + u) * (X + T) ^ 2 ≤ (25 / 10 : ℝ) := by nlinarith
    nlinarith [sq_nonneg w]
  have hXu : (19 / 10 : ℝ) ≤ X + u := by linarith
  have hprod : (39 / 10 : ℝ) * w ^ 2 ≤ (r - u) * (1 - u) := by
    have h1u : 1 - u = 2 * w := by ring
    rw [h1u]; nlinarith
  have hRHS : (7 : ℝ) * w ^ 2 ≤ (r - u) * (1 - u) * (X + u) * X := by
    have hXX : (19 / 10 : ℝ) ≤ (X + u) * X := by nlinarith
    nlinarith [sq_nonneg w]
  nlinarith [pow_pos hw 2]

private theorem fin_hi_ineq {w r X Y T : ℝ}
    (hw : 0 < w) (hu1 : (511 / 512 : ℝ) ≤ 1 - w / 2) (hu2 : 1 - w / 2 ≤ 1)
    (hru0 : 0 ≤ r - (1 - w / 2)) (hru1 : r - (1 - w / 2) ≤ w / 2)
    (hX1 : 1 ≤ X) (hX2 : X ≤ 1001 / 1000) (hT0 : 0 ≤ T) :
    (r - (1 - w / 2)) * (1 - (1 - w / 2)) * (X + (1 - w / 2)) * X <
      w ^ 2 * (1 - w / 2) * (1 + (1 - w / 2)) * (X + T) ^ 2 := by
  set u := 1 - w / 2
  have hprod : (r - u) * (1 - u) ≤ w ^ 2 / 4 := by
    have h1u : 1 - u = w / 2 := by ring
    rw [h1u]; nlinarith
  have hXu : X + u ≤ (21 / 10 : ℝ) := by linarith
  have hXX : (X + u) * X ≤ (22 / 10 : ℝ) := by nlinarith
  have hLHS : (r - u) * (1 - u) * (X + u) * X ≤ (6 / 10 : ℝ) * w ^ 2 := by
    have h0 : 0 ≤ (r - u) * (1 - u) := mul_nonneg hru0 (by linarith)
    nlinarith [sq_nonneg w]
  have hsq : (1 : ℝ) ≤ (X + T) ^ 2 := by nlinarith
  have hu1u : (18 / 10 : ℝ) ≤ u * (1 + u) := by nlinarith
  have hRHS : (18 / 10 : ℝ) * w ^ 2 ≤ w ^ 2 * u * (1 + u) * (X + T) ^ 2 := by
    have h1 : (18 / 10 : ℝ) ≤ u * (1 + u) * (X + T) ^ 2 := by nlinarith
    nlinarith [sq_nonneg w]
  nlinarith [pow_pos hw 2]

/-- Ordinary bracket sign changes: for `i < n - 1` and `k ∈ {-1, 1}`, let
`c = -4(n - 1 - i) + k`. Then `polyU n` has a root in `(q^c / 2, 2 * q^c)`. -/
private theorem ordinary_bracket_root {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi : i < n - 1) (k_pos : Bool) :
    let k : ℤ := if k_pos then 1 else -1
    let c : ℤ := -4 * ((n : ℤ) - 1 - i) + k
    ∃ u ∈ Set.Ioo ((1 / 2 : ℝ) * qBase ^ c) (2 * qBase ^ c),
      0 < u ∧ u < rVal n ∧ polyU n u = 0 := by
  intro k c
  let j : ℕ := if k_pos then i + 1 else i
  have hj : j < n := by simp only [j]; split_ifs <;> omega
  have hhi_lt_r : 2 * qBase ^ c < rVal n := by
    have hc_le : c ≤ -3 := by simp only [c, k]; split_ifs <;> omega
    have h1 : qBase ^ c ≤ qBase ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num [qBase]) hc_le
    have h2 : epsVal n ≤ qBase ^ (-4 : ℤ) := epsVal_le hn
    unfold rVal
    have hq3 : (qBase ^ (-3 : ℤ) : ℝ) = 1 / 65536 ^ 3 := by norm_num [qBase]
    have hq4 : (qBase ^ (-4 : ℤ) : ℝ) = 1 / 65536 ^ 4 := by norm_num [qBase]
    linarith
  -- Helper: evaluate the sign of `polyU n (y * qBase ^ c)` for `y ∈ {1/2, 2}`
  have heval : ∀ (y : ℝ), (1 / 2 : ℝ) ≤ y → y ≤ 2 →
      let u := y * qBase ^ c
      ∃ (X Y W θ : ℝ),
        1 ≤ X ∧ X ≤ 1 + 8 / qBase ∧
        1 ≤ Y ∧ Y ≤ 1 + 8 / qBase ∧
        1 ≤ W ∧ W ≤ 1 + 8 / qBase ∧
        0 < θ ∧ θ ≤ 2 / qBase ^ 2 ∧
        (0 < polyU n u ↔
          (1 + u) * ((rVal n - u) * Y + θ * X) ^ 2 < y ^ k * (rVal n - u) * (1 - u) * W * X) ∧
        (polyU n u < 0 ↔
          y ^ k * (rVal n - u) * (1 - u) * W * X < (1 + u) * ((rVal n - u) * Y + θ * X) ^ 2) := by
    intro y hy1 hy2 u
    have hlo : (1 / 2 : ℝ) * qBase ^ c ≤ u := mul_le_mul_of_nonneg_right hy1 (zpow_pos qBase_pos c).le
    have hhi : u ≤ 2 * qBase ^ c := mul_le_mul_of_nonneg_right hy2 (zpow_pos qBase_pos c).le
    have hypos : 0 < y := by linarith
    have hupos : 0 < u := mul_pos hypos (zpow_pos qBase_pos c)
    -- Apply `dominant_term_bounds` to `G`, `T`, and `P`!
    have hG_bnd := dominant_term_bounds qBase_ge_four hj (a := gExp n) hlo hhi
      (fun l hl => by
        rw [gExp_diff]
        simp only [j, c, k] at hl ⊢; split_ifs at hl ⊢ <;> omega)
      (fun l hjl _ => by
        rw [gExp_diff]
        simp only [j, c, k] at hjl ⊢; split_ifs at hjl ⊢ <;> omega)
    have hT_bnd := dominant_term_bounds qBase_ge_four hi (a := gTExp n) hlo hhi
      (fun l hl => by
        rw [gTExp_diff]
        simp only [c, k]; split_ifs <;> omega)
      (fun l hil _ => by
        rw [gTExp_diff]
        simp only [c, k]; split_ifs <;> omega)
    have hP_bnd := dominant_term_bounds qBase_ge_four (Nat.lt_succ_of_lt hj) (a := gPExp n) hlo hhi
      (fun l hl => by
        have hln : l < n := by omega
        rw [gPExp_diff n l hln]
        have hl1 : l + 1 < n := by omega
        simp only [hl1, ite_true]
        simp only [j, c, k] at hl ⊢; split_ifs at hl ⊢ <;> omega)
      (fun l hjl hlN => by
        have hln : l < n := by omega
        rw [gPExp_diff n l hln]
        split_ifs with hlt
        · simp only [j, c, k] at hjl ⊢; split_ifs at hjl ⊢ <;> omega
        · simp only [c, k]; split_ifs <;> omega)
    -- Normalize `G`, `T`, `P` by their dominant terms `Gstar`, `Tstar`
    let Gstar : ℝ := coeffG n j * u ^ j
    let Tstar : ℝ := coeffT n i * u ^ i
    have hGstar_pos : 0 < Gstar := mul_pos (coeffG_pos n j) (pow_pos hupos j)
    have hTstar_pos : 0 < Tstar := mul_pos (coeffT_pos n i) (pow_pos hupos i)
    let X : ℝ := polyG n u / Gstar
    let Y : ℝ := polyT n u / Tstar
    let W : ℝ := polyP n u / Gstar
    let θ : ℝ := epsVal n * Gstar / Tstar
    have hPstar_eq : qBase ^ gPExp n j * u ^ j = Gstar := by
      simp only [Gstar, coeffG, gPExp, hj, ite_true]
    have hG_eq : polyG n u = X * Gstar := (div_mul_cancel₀ _ hGstar_pos.ne').symm
    have hT_eq : polyT n u = Y * Tstar := (div_mul_cancel₀ _ hTstar_pos.ne').symm
    have hP_eq : polyP n u = W * Gstar := (div_mul_cancel₀ _ hGstar_pos.ne').symm
    -- Exact exponent identity relating `Gstar / Tstar`, `Mtot`, `u`, and `y ^ k`!
    let b_exp : ℤ := gExp n j - gTExp n i + ((j : ℤ) - i) * c
    have hratio : Gstar / Tstar = qBase ^ b_exp * y ^ ((j : ℤ) - i) := by
      simp only [Gstar, Tstar, coeffG, coeffT, b_exp, u]
      have hpow_ji : (y * qBase ^ c) ^ j / (y * qBase ^ c) ^ i =
          qBase ^ (((j : ℤ) - i) * c) * y ^ ((j : ℤ) - i) := by
        simp only [j]
        split_ifs
        · rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero i hupos.ne')]
          have : ((i + 1 : ℕ) : ℤ) - i = 1 := by omega
          rw [this, one_mul, zpow_one]; ring
        · rw [div_self (pow_ne_zero i hupos.ne')]
          have : (i : ℤ) - i = 0 := sub_self _
          rw [this, zero_mul, zpow_zero, zpow_zero, mul_one]
      rw [mul_div_mul_comm, hpow_ji, zpow_add₀ qBase_pos.ne', zpow_sub₀ qBase_pos.ne']
      ring
    have hexp_zero : 2 * b_exp - (4 * (n : ℤ) - 1) - c = 0 := by
      simp only [b_exp, gExp, gTExp, j, c, k]
      split_ifs <;> push_cast <;> ring
    have hexp_k : 2 * ((j : ℤ) - i) - 1 = k := by
      simp only [j, k]; split_ifs <;> omega
    have hexp_θ : b_exp - 2 * (n : ℤ) ≤ -2 := by
      have hb_val : b_exp = if k_pos then 2 * (i : ℤ) + 2 else 2 * (i : ℤ) + 1 := by
        simp only [b_exp, gExp, gTExp, j, c, k]
        split_ifs <;> push_cast <;> ring
      rw [hb_val]; split_ifs <;> omega
    -- Bound `θ = epsVal n * (Gstar / Tstar)`
    have hθ_pos : 0 < θ := div_pos (mul_pos (epsVal_pos n) hGstar_pos) hTstar_pos
    have hθ_le : θ ≤ 2 / qBase ^ 2 := by
      have h1 : θ = qBase ^ (b_exp - 2 * (n : ℤ)) * y ^ ((j : ℤ) - i) := by
        simp only [θ, epsVal]
        rw [mul_div_assoc, hratio, ← mul_assoc, ← zpow_add₀ qBase_pos.ne']
        congr 2; ring
      rw [h1]
      have hq_le : qBase ^ (b_exp - 2 * (n : ℤ)) ≤ qBase ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num [qBase]) hexp_θ
      have hy_le : y ^ ((j : ℤ) - i) ≤ 2 := by
        simp only [j]; split_ifs
        · have : ((i + 1 : ℕ) : ℤ) - i = 1 := by omega
          rw [this, zpow_one]; exact hy2
        · rw [sub_self, zpow_zero]; norm_num
      have hq2 : qBase ^ (-2 : ℤ) = 1 / qBase ^ 2 := by
        rw [zpow_neg, one_div]; norm_cast
      calc qBase ^ (b_exp - 2 * (n : ℤ)) * y ^ ((j : ℤ) - i)
          ≤ qBase ^ (-2 : ℤ) * 2 :=
            mul_le_mul hq_le hy_le (zpow_pos hypos _).le (zpow_pos qBase_pos _).le
        _ = 2 / qBase ^ 2 := by rw [hq2]; ring
    -- Key cancellation: `Gstar^2 / (Mtot n * u * Tstar^2) = y ^ k`!
    have hcancel : Gstar ^ 2 = y ^ k * (Mtot n * u * Tstar ^ 2) := by
      have h1 : (Gstar / Tstar) ^ 2 / (Mtot n * u) = y ^ k := by
        rw [hratio, mul_pow]
        simp only [Mtot, u]
        rw [← zpow_natCast (qBase ^ b_exp), ← zpow_mul,
          ← zpow_natCast (y ^ ((j : ℤ) - i)), ← zpow_mul]
        have hq_part : qBase ^ (b_exp * 2) / (qBase ^ (4 * (n : ℤ) - 1) * qBase ^ c) = 1 := by
          rw [← zpow_add₀ qBase_pos.ne', ← zpow_sub₀ qBase_pos.ne']
          have : b_exp * 2 - (4 * (n : ℤ) - 1 + c) = 0 := by linarith
          rw [this, zpow_zero]
        have hy_part : y ^ (((j : ℤ) - i) * 2) / y = y ^ k := by
          rw [div_eq_mul_inv, ← zpow_sub_one₀ hypos.ne']
          congr 1; linarith
        calc qBase ^ (b_exp * 2) * y ^ (((j : ℤ) - i) * 2) /
              (qBase ^ (4 * (n : ℤ) - 1) * (y * qBase ^ c))
            = (qBase ^ (b_exp * 2) / (qBase ^ (4 * (n : ℤ) - 1) * qBase ^ c)) *
              (y ^ (((j : ℤ) - i) * 2) / y) := by ring
          _ = 1 * y ^ k := by rw [hq_part, hy_part]
          _ = y ^ k := one_mul _
      have hT2_pos : 0 < Tstar ^ 2 := pow_pos hTstar_pos 2
      have hM_pos : 0 < Mtot n := Mtot_pos n
      rw [div_pow, div_div] at h1
      rw [← h1]
      field_simp [hTstar_pos.ne', hM_pos.ne', hupos.ne']
    -- Rewrite `polyU n u` as `(Mtot n * u * Tstar^2) * (y^k * (r - u)(1 - u) W X - (1 + u)((r - u)Y + θ X)^2)`!
    have hU_factor : polyU n u = (Mtot n * u * Tstar ^ 2) *
        (y ^ k * (rVal n - u) * (1 - u) * W * X -
          (1 + u) * ((rVal n - u) * Y + θ * X) ^ 2) := by
      have hH_eq : polyH n u = ((rVal n - u) * Y + θ * X) * Tstar := by
        unfold polyH
        rw [hG_eq, hT_eq]
        simp only [θ]
        field_simp [hTstar_pos.ne']; ring
      unfold polyU
      rw [hP_eq, hG_eq, hH_eq]
      have hLHS : (rVal n - u) * (1 - u) * (W * Gstar) * (X * Gstar) =
          (rVal n - u) * (1 - u) * W * X * Gstar ^ 2 := by ring
      rw [hLHS, hcancel]; ring
    have hfac_pos : 0 < Mtot n * u * Tstar ^ 2 :=
      mul_pos (mul_pos (Mtot_pos n) hupos) (pow_pos hTstar_pos 2)
    have hP_bnd' : 1 ≤ W ∧ W ≤ 1 + 8 / qBase := by
      simpa only [W, polyP, coeffP, hPstar_eq] using hP_bnd
    refine ⟨X, Y, W, θ, hG_bnd.1, hG_bnd.2, hT_bnd.1, hT_bnd.2,
      hP_bnd'.1, hP_bnd'.2, hθ_pos, hθ_le, ?_, ?_⟩
    · rw [hU_factor, mul_pos_iff_of_pos_left hfac_pos, sub_pos]
    · rw [hU_factor]; constructor <;> intro h <;> nlinarith
  -- Now compare the two endpoints `y = 1/2` and `y = 2`!
  have hsmall_u : ∀ (y : ℝ), y ≤ 2 → y * qBase ^ c ≤ 1 / 1000 := by
    intro y hy
    have hc_le : c ≤ -3 := by simp only [c, k]; split_ifs <;> omega
    have h1 : qBase ^ c ≤ qBase ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num [qBase]) hc_le
    have hq3 : (qBase ^ (-3 : ℤ) : ℝ) ≤ 1 / 2000 := by norm_num [qBase]
    have : y * qBase ^ c ≤ 2 * qBase ^ (-3 : ℤ) :=
      mul_le_mul hy h1 (zpow_pos qBase_pos c).le (by norm_num)
    linarith
  have hr_ge : (999 / 1000 : ℝ) ≤ rVal n := by
    unfold rVal
    have h2 := epsVal_le hn
    have hq4 : (qBase ^ (-4 : ℤ) : ℝ) ≤ 1 / 1000 := by norm_num [qBase]
    linarith
  have hr_le : rVal n ≤ 1 := by unfold rVal; linarith [epsVal_pos n]
  obtain ⟨X₁, Y₁, W₁, θ₁, hX₁1, hX₁2, hY₁1, hY₁2, hW₁1, hW₁2, hθ₁1, hθ₁2, hpos₁, hneg₁⟩ :=
    heval (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨X₂, Y₂, W₂, θ₂, hX₂1, hX₂2, hY₂1, hY₂2, hW₂1, hW₂2, hθ₂1, hθ₂2, hpos₂, hneg₂⟩ :=
    heval 2 (by norm_num) (by norm_num)
  have hu₁_pos : 0 < (1 / 2 : ℝ) * qBase ^ c := mul_pos (by norm_num) (zpow_pos qBase_pos c)
  have hu₁_lt : (1 / 2 : ℝ) * qBase ^ c < 2 * qBase ^ c :=
    mul_lt_mul_of_pos_right (by norm_num) (zpow_pos qBase_pos c)
  have hu₁_small : (1 / 2 : ℝ) * qBase ^ c ≤ 1 / 1000 := hsmall_u (1 / 2) (by norm_num)
  have hu₂_small : (2 : ℝ) * qBase ^ c ≤ 1 / 1000 := hsmall_u 2 (by norm_num)
  have h8q : (1 : ℝ) + 8 / qBase ≤ 1001 / 1000 := by norm_num [qBase]
  have h2q2 : (2 : ℝ) / qBase ^ 2 ≤ 1 / 1000 := by norm_num [qBase]
  replace hX₁2 : X₁ ≤ 1001 / 1000 := hX₁2.trans h8q
  replace hY₁2 : Y₁ ≤ 1001 / 1000 := hY₁2.trans h8q
  replace hW₁2 : W₁ ≤ 1001 / 1000 := hW₁2.trans h8q
  replace hX₂2 : X₂ ≤ 1001 / 1000 := hX₂2.trans h8q
  replace hY₂2 : Y₂ ≤ 1001 / 1000 := hY₂2.trans h8q
  replace hW₂2 : W₂ ≤ 1001 / 1000 := hW₂2.trans h8q
  replace hθ₁2 : θ₁ ≤ 1 / 1000 := hθ₁2.trans h2q2
  replace hθ₂2 : θ₂ ≤ 1 / 1000 := hθ₂2.trans h2q2
  cases k_pos with
  | true =>
    have hU₁ : polyU n ((1 / 2 : ℝ) * qBase ^ c) < 0 := by
      rw [hneg₁, show ((1 / 2 : ℝ) ^ k) = 1 / 2 by simp [k]]
      exact ord_small_ineq hu₁_pos hu₁_small hr_ge hr_le hX₁1 hX₁2 hY₁1 hW₁1 hW₁2 hθ₁1
    have hU₂ : 0 < polyU n (2 * qBase ^ c) := by
      rw [hpos₂, show ((2 : ℝ) ^ k) = 2 by simp [k]]
      exact ord_large_ineq (hu₁_pos.trans hu₁_lt) hu₂_small hr_ge hr_le hX₂1 hX₂2 hY₂1 hY₂2 hW₂1 hθ₂1 hθ₂2
    obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo hu₁_lt.le (polyU_continuous n).continuousOn
      ⟨hU₁, hU₂⟩
    exact ⟨u, hu, hu₁_pos.trans hu.1, hu.2.trans hhi_lt_r, hzu⟩
  | false =>
    have hU₁ : 0 < polyU n ((1 / 2 : ℝ) * qBase ^ c) := by
      rw [hpos₁, show ((1 / 2 : ℝ) ^ k) = 2 by simp [k]]
      exact ord_large_ineq hu₁_pos hu₁_small hr_ge hr_le hX₁1 hX₁2 hY₁1 hY₁2 hW₁1 hθ₁1 hθ₁2
    have hU₂ : polyU n (2 * qBase ^ c) < 0 := by
      rw [hneg₂, show ((2 : ℝ) ^ k) = 1 / 2 by simp [k]]
      exact ord_small_ineq (hu₁_pos.trans hu₁_lt) hu₂_small hr_ge hr_le hX₂1 hX₂2 hY₂1 hW₂1 hW₂2 hθ₂1
    obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo' hu₁_lt.le (polyU_continuous n).continuousOn
      ⟨hU₂, hU₁⟩
    exact ⟨u, hu, hu₁_pos.trans hu.1, hu.2.trans hhi_lt_r, hzu⟩

/-- Final bracket sign change: `polyU n` has a root in `(1 - 2 * wBase, 1 - wBase / 2)`. -/
private theorem final_bracket_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ u ∈ Set.Ioo (1 - 2 * wBase) (1 - wBase / 2),
      0 < u ∧ u < rVal n ∧ polyU n u = 0 := by
  have heps_le : epsVal n ≤ 1 / 1000000 := by
    have := epsVal_le hn
    have hq4 : (qBase ^ (-4 : ℤ) : ℝ) ≤ 1 / 1000000 := by norm_num [qBase]
    linarith
  have hhi_lt_r : 1 - wBase / 2 < rVal n := by
    unfold rVal wBase; linarith
  -- Evaluate `polyU n (1 - wBase * y)` for `y ∈ {1/2, 2}`
  have heval : ∀ (y : ℝ), (1 / 2 : ℝ) ≤ y → y ≤ 2 →
      let u := 1 - wBase * y
      ∃ (X Y : ℝ),
        1 ≤ X ∧ X ≤ 1 + 8 / qBase ∧
        1 ≤ Y ∧ Y ≤ 1 + 8 / qBase ∧
        (0 < polyU n u ↔
          wBase ^ 2 * u * (1 + u) * (X + ((rVal n - u) / (qBase * u)) * Y) ^ 2 <
            (rVal n - u) * (1 - u) * (X + u) * X) ∧
        (polyU n u < 0 ↔
          (rVal n - u) * (1 - u) * (X + u) * X <
            wBase ^ 2 * u * (1 + u) * (X + ((rVal n - u) / (qBase * u)) * Y) ^ 2) := by
    intro y hy1 hy2 u
    have hu_lo : (1 / 2 : ℝ) * qBase ^ (0 : ℤ) ≤ u := by
      simp only [zpow_zero, mul_one, u, wBase]; linarith
    have hu_hi : u ≤ 2 * qBase ^ (0 : ℤ) := by
      simp only [zpow_zero, mul_one, u, wBase]; linarith
    have hupos : 0 < u := by simp only [u, wBase]; linarith
    -- Dominant term bounds for `G` at `b = n - 1` and `T` at `b = n - 2`, with `c = 0`!
    have hG_bnd := dominant_term_bounds qBase_ge_four (by omega : n - 1 < n) (a := gExp n)
      hu_lo hu_hi
      (fun l hl => by rw [gExp_diff]; omega)
      (fun l hbl hlN => by omega)
    have hT_bnd := dominant_term_bounds qBase_ge_four (by omega : n - 2 < n - 1) (a := gTExp n)
      hu_lo hu_hi
      (fun l hl => by rw [gTExp_diff]; omega)
      (fun l hbl hlN => by omega)
    let Gstar : ℝ := coeffG n (n - 1) * u ^ (n - 1)
    let Tstar : ℝ := coeffT n (n - 2) * u ^ (n - 2)
    have hGstar_pos : 0 < Gstar := mul_pos (coeffG_pos n (n - 1)) (pow_pos hupos (n - 1))
    have hTstar_pos : 0 < Tstar := mul_pos (coeffT_pos n (n - 2)) (pow_pos hupos (n - 2))
    let X : ℝ := polyG n u / Gstar
    let Y : ℝ := polyT n u / Tstar
    have hG_eq : polyG n u = X * Gstar := (div_mul_cancel₀ _ hGstar_pos.ne').symm
    have hT_eq : polyT n u = Y * Tstar := (div_mul_cancel₀ _ hTstar_pos.ne').symm
    have hP_eq : polyP n u = (X + u) * Gstar := by
      rw [polyP_eq hn, hG_eq]
      simp only [Gstar]
      rw [show u ^ n = u ^ (n - 1) * u by rw [← pow_succ, show n - 1 + 1 = n by omega]]
      ring
    -- Exact ratio `Tstar / (epsVal n * Gstar) = 1 / (qBase * u)`!
    have hT_over_C : Tstar / (epsVal n * Gstar) = 1 / (qBase * u) := by
      simp only [Tstar, Gstar, coeffT, coeffG, epsVal]
      have hexp : gTExp n (n - 2) - (-(2 * (n : ℤ)) + gExp n (n - 1)) = -1 := by
        have h1 : gExp n (n - 1) - gExp n (n - 2) = 4 := by
          have hd := gExp_diff n (n - 2)
          have hsub : (n - 2) + 1 = n - 1 := by omega
          have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
          rw [hsub] at hd; linarith
        have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        simp only [gTExp]; linarith
      have hpow_u : u ^ (n - 2) / u ^ (n - 1) = u⁻¹ := by
        have hsub : n - 1 = (n - 2) + 1 := by omega
        rw [hsub, pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ hupos.ne'), one_div]
      calc qBase ^ gTExp n (n - 2) * u ^ (n - 2) /
            (qBase ^ (-(2 * (n : ℤ))) * (qBase ^ gExp n (n - 1) * u ^ (n - 1)))
          = (qBase ^ gTExp n (n - 2) / (qBase ^ (-(2 * (n : ℤ))) * qBase ^ gExp n (n - 1))) *
            (u ^ (n - 2) / u ^ (n - 1)) := by ring
        _ = qBase ^ (-1 : ℤ) * u⁻¹ := by
            rw [← zpow_add₀ qBase_pos.ne', ← zpow_sub₀ qBase_pos.ne', hexp, hpow_u]
        _ = 1 / (qBase * u) := by rw [zpow_neg_one]; field_simp
    -- Exact identity `Mtot n * epsVal n ^ 2 = wBase ^ 2`!
    have hMeps : Mtot n * epsVal n ^ 2 = wBase ^ 2 := by
      simp only [Mtot, epsVal]
      rw [← zpow_natCast (qBase ^ (-(2 * (n : ℤ)))), ← zpow_mul, ← zpow_add₀ qBase_pos.ne']
      have : 4 * (n : ℤ) - 1 + -(2 * (n : ℤ)) * ((2 : ℕ) : ℤ) = -1 := by push_cast; ring
      rw [this, zpow_neg_one, wBase_sq]
    have hH_eq : polyH n u = (X + ((rVal n - u) / (qBase * u)) * Y) * (epsVal n * Gstar) := by
      unfold polyH
      rw [hG_eq, hT_eq]
      have hT_mul : Tstar = (1 / (qBase * u)) * (epsVal n * Gstar) := by
        rw [← hT_over_C, div_mul_cancel₀ _ (mul_pos (epsVal_pos n) hGstar_pos).ne']
      rw [hT_mul]; ring
    have hU_factor : polyU n u = Gstar ^ 2 *
        ((rVal n - u) * (1 - u) * (X + u) * X -
          wBase ^ 2 * u * (1 + u) * (X + ((rVal n - u) / (qBase * u)) * Y) ^ 2) := by
      unfold polyU
      rw [hP_eq, hG_eq, hH_eq]
      have hsq : Mtot n * u * (1 + u) *
          ((X + (rVal n - u) / (qBase * u) * Y) * (epsVal n * Gstar)) ^ 2 =
          Gstar ^ 2 * ((Mtot n * epsVal n ^ 2) * u * (1 + u) *
            (X + (rVal n - u) / (qBase * u) * Y) ^ 2) := by ring
      rw [hsq, hMeps]; ring
    have hG2_pos : 0 < Gstar ^ 2 := pow_pos hGstar_pos 2
    refine ⟨X, Y, hG_bnd.1, hG_bnd.2, hT_bnd.1, hT_bnd.2, ?_, ?_⟩
    · rw [hU_factor, mul_pos_iff_of_pos_left hG2_pos, sub_pos]
    · rw [hU_factor]; constructor <;> intro h <;> nlinarith
  have h8q : (8 : ℝ) / qBase ≤ 1 / 1000 := by norm_num [qBase]
  -- At `y = 2` (`u = 1 - 2 * wBase`): `polyU > 0`
  obtain ⟨X₂, Y₂, hX₂1, hX₂2, hY₂1, hY₂2, hpos₂, _⟩ := heval 2 (by norm_num) (by norm_num)
  -- At `y = 1/2` (`u = 1 - wBase / 2`): `polyU < 0`
  obtain ⟨X₁, Y₁, hX₁1, hX₁2, hY₁1, hY₁2, _, hneg₁⟩ := heval (1 / 2) (by norm_num) (by norm_num)
  replace hX₂2 : X₂ ≤ 1 + 1 / 1000 := hX₂2.trans (by linarith)
  replace hY₂2 : Y₂ ≤ 1 + 1 / 1000 := hY₂2.trans (by linarith)
  replace hX₁2 : X₁ ≤ 1 + 1 / 1000 := hX₁2.trans (by linarith)
  replace hY₁2 : Y₁ ≤ 1 + 1 / 1000 := hY₁2.trans (by linarith)
  have hU_lo : 0 < polyU n (1 - 2 * wBase) := by
    have hEq : (1 : ℝ) - 2 * wBase = 1 - wBase * 2 := by ring
    rw [hEq, hpos₂, ← hEq]
    have hru : (199 / 100 : ℝ) * wBase ≤ rVal n - (1 - 2 * wBase) := by
      unfold rVal; norm_num [wBase]; linarith
    have hru2 : rVal n - (1 - 2 * wBase) ≤ 2 * wBase := by
      unfold rVal; linarith [epsVal_pos n]
    have hT0 : 0 ≤ (rVal n - (1 - 2 * wBase)) / (qBase * (1 - 2 * wBase)) * Y₂ :=
      mul_nonneg (div_nonneg (by linarith [show (0 : ℝ) < wBase by norm_num [wBase]])
        (by norm_num [qBase, wBase])) (by linarith)
    have hT1 : (rVal n - (1 - 2 * wBase)) / (qBase * (1 - 2 * wBase)) * Y₂ ≤ 1 / 1000 := by
      have hden : (30000 : ℝ) ≤ qBase * (1 - 2 * wBase) := by norm_num [qBase, wBase]
      have hnum : (rVal n - (1 - 2 * wBase)) * Y₂ ≤ 1 := by
        have : 2 * wBase ≤ 1 / 100 := by norm_num [wBase]
        nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    exact fin_lo_ineq (Y := Y₂) (by norm_num [wBase]) (by norm_num [wBase]) hru
      hX₂1 (by linarith) hT0 hT1
  have hU_hi : polyU n (1 - wBase / 2) < 0 := by
    have hEq : (1 : ℝ) - wBase / 2 = 1 - wBase * (1 / 2) := by ring
    rw [hEq, hneg₁, ← hEq]
    have hru0 : 0 ≤ rVal n - (1 - wBase / 2) := by
      unfold rVal; norm_num [wBase]; linarith
    have hru1 : rVal n - (1 - wBase / 2) ≤ wBase / 2 := by
      unfold rVal; linarith [epsVal_pos n]
    have hT0 : 0 ≤ (rVal n - (1 - wBase / 2)) / (qBase * (1 - wBase / 2)) * Y₁ :=
      mul_nonneg (div_nonneg hru0 (by norm_num [qBase, wBase])) (by linarith)
    exact fin_hi_ineq (Y := Y₁) (by norm_num [wBase]) (by norm_num [wBase]) (by norm_num [wBase])
      hru0 hru1 hX₁1 (by linarith) hT0
  have hlt : (1 : ℝ) - 2 * wBase < 1 - wBase / 2 := by norm_num [wBase]
  obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo' hlt.le (polyU_continuous n).continuousOn
    ⟨hU_hi, hU_lo⟩
  have hpos_lo : (0 : ℝ) < 1 - 2 * wBase := by norm_num [wBase]
  exact ⟨u, hu, hpos_lo.trans hu.1, hu.2.trans hhi_lt_r, hzu⟩

end Dyadic

/-! ## Section 7: Nondegeneracy via algebraic tangent reduction and elasticity bounds -/

section Nondegeneracy

/-- Every vector in `(nsiteNetwork n).stoichSubspace` has zero `totalE`, `totalF`, and `totalS`. -/
theorem stoichSubspace_preserves_totals {n : ℕ} {v : NSiteSpecies n → ℝ}
    (hv : v ∈ (nsiteNetwork n).stoichSubspace) :
    totalE v = 0 ∧ totalF v = 0 ∧ totalS v = 0 := by
  -- Show the kernel of `(totalE, totalF, totalS)` is a submodule containing every reaction vector.
  let K : Submodule ℝ (NSiteSpecies n → ℝ) :=
    { carrier := {w | totalE w = 0 ∧ totalF w = 0 ∧ totalS w = 0}
      zero_mem' := by simp [totalE, totalF, totalS]
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_, ?_⟩
        · unfold totalE at *; simp [Pi.add_apply, sum_add_distrib]; linarith [ha.1, hb.1]
        · unfold totalF at *; simp [Pi.add_apply, sum_add_distrib]; linarith [ha.2.1, hb.2.1]
        · unfold totalS at *; simp [Pi.add_apply, sum_add_distrib]; linarith [ha.2.2, hb.2.2]
      smul_mem' := fun c {a} ha => by
        refine ⟨?_, ?_, ?_⟩
        · unfold totalE at *; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← mul_add, ha.1, mul_zero]
        · unfold totalF at *; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← mul_add, ha.2.1, mul_zero]
        · unfold totalS at *; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← mul_add, ha.2.2, mul_zero] }
  have hsub : (nsiteNetwork n).stoichSubspace ≤ K := by
    rw [stoichSubspace, Submodule.span_le]
    rintro _ ⟨⟨i, r⟩, rfl⟩
    show totalE ((nsiteNetwork n).reactionVector (i, r)) = 0 ∧
      totalF ((nsiteNetwork n).reactionVector (i, r)) = 0 ∧
      totalS ((nsiteNetwork n).reactionVector (i, r)) = 0
    have hXsum : ∀ f : NSiteSpecies n → ℝ,
        (∀ j : Fin n, j ≠ i → f (.X j) = 0) → (∑ j : Fin n, f (.X j)) = f (.X i) := fun f hf =>
      sum_eq_single i (fun j _ hj => hf j hj) (by simp)
    have hYsum : ∀ f : NSiteSpecies n → ℝ,
        (∀ j : Fin n, j ≠ i → f (.Y j) = 0) → (∑ j : Fin n, f (.Y j)) = f (.Y i) := fun f hf =>
      sum_eq_single i (fun j _ hj => hf j hj) (by simp)
    let k_lo : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let k_hi : Fin (n + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hlo_ne_hi : k_lo ≠ k_hi := by
      intro h; have := congr_arg Fin.val h; dsimp [k_lo, k_hi] at this; omega
    have hSsum : ∀ f : NSiteSpecies n → ℝ,
        (∀ k : Fin (n + 1), k ≠ k_lo → k ≠ k_hi → f (.S k) = 0) →
        (∑ k : Fin (n + 1), f (.S k)) = f (.S k_lo) + f (.S k_hi) := by
      intro f hf
      rw [← add_sum_erase _ _ (mem_univ k_lo)]
      have hhi_mem : k_hi ∈ univ.erase k_lo := mem_erase.mpr ⟨hlo_ne_hi.symm, mem_univ k_hi⟩
      rw [← add_sum_erase _ _ hhi_mem]
      have hrest : ∑ k ∈ (univ.erase k_lo).erase k_hi, f (.S k) = 0 :=
        sum_eq_zero fun k hk => hf k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
      rw [hrest, add_zero]
    fin_cases r <;> {
      unfold totalE totalF totalS
      rw [hXsum _ (fun j hj => by
          simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex, hj]),
        hYsum _ (fun j hj => by
          simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex, hj]),
        hSsum _ (fun k h1 h2 => by
          have h1' : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S k_lo := fun h => h1 (NSiteSpecies.S.inj h)
          have h2' : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S k_hi := fun h => h2 (NSiteSpecies.S.inj h)
          simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex,
            k_lo, k_hi, h1', h2'])]
      have hne' : (NSiteSpecies.S k_lo : NSiteSpecies n) ≠ .S k_hi := fun h => hlo_ne_hi (NSiteSpecies.S.inj h)
      have hne'' : (NSiteSpecies.S k_hi : NSiteSpecies n) ≠ .S k_lo := hne'.symm
      simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex,
        k_lo, k_hi, hne', hne'']
    }
  exact hsub hv

/-- Explicit formula for the `X i` component of the mass-action vector field. -/
private theorem nsite_field_X {n : ℕ} (κ : (nsiteNetwork n).RateConstants)
    (y : Concentration (NSiteSpecies n)) (i : Fin n) :
    (nsiteNetwork n).massActionVectorField κ y (.X i) =
      κ.k (i, 0) * (y .E * y (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) -
        (κ.k (i, 1) + κ.k (i, 2)) * y (.X i) := by
  rw [massActionVectorField_apply]
  change (∑ r : Fin n × Fin 6, _) = _
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · rw [Fin.sum_univ_six]
    have hE_ne : (NSiteSpecies.E : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by intro h; cases h
    simp only [massActionRate, reactionVector_apply, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_pair hE_ne, massActionMonomial_singleton, massActionMonomial_singleton]
    simp [pairComplex, singletonComplex]; ring
  · intro j _ hji
    rw [Fin.sum_univ_six]
    simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex, hji.symm]
  · simp

/-- Explicit formula for the `Y i` component of the mass-action vector field. -/
private theorem nsite_field_Y {n : ℕ} (κ : (nsiteNetwork n).RateConstants)
    (y : Concentration (NSiteSpecies n)) (i : Fin n) :
    (nsiteNetwork n).massActionVectorField κ y (.Y i) =
      κ.k (i, 3) * (y .F * y (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) -
        (κ.k (i, 4) + κ.k (i, 5)) * y (.Y i) := by
  rw [massActionVectorField_apply]
  change (∑ r : Fin n × Fin 6, _) = _
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · rw [Fin.sum_univ_six]
    have hF_ne : (NSiteSpecies.F : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by intro h; cases h
    simp only [massActionRate, reactionVector_apply, nsiteNetwork, nsiteReaction]
    rw [massActionMonomial_pair hF_ne, massActionMonomial_singleton, massActionMonomial_singleton]
    simp [pairComplex, singletonComplex]; ring
  · intro j _ hji
    rw [Fin.sum_univ_six]
    simp [reactionVector_apply, nsiteNetwork, nsiteReaction, pairComplex, singletonComplex, hji.symm]
  · simp

/-- Explicit formula for the level-`k` sum of the mass-action vector field:
`f(S_k) + f(X_k) + f(Y_{k-1}) = I_{k-1} - I_k`, where `I_i = c_i X_i - f_i Y_i`. -/
private theorem nsite_field_level {n : ℕ} (κ : (nsiteNetwork n).RateConstants)
    (y : Concentration (NSiteSpecies n)) (k : Fin (n + 1)) :
    (nsiteNetwork n).massActionVectorField κ y (.S k) +
      (if h : k.1 < n then (nsiteNetwork n).massActionVectorField κ y (.X ⟨k.1, h⟩) else 0) +
      (if h : 0 < k.1 then (nsiteNetwork n).massActionVectorField κ y (.Y ⟨k.1 - 1, by omega⟩) else 0) =
      (if h : 0 < k.1 then
          κ.k (⟨k.1 - 1, by omega⟩, 2) * y (.X ⟨k.1 - 1, by omega⟩) -
            κ.k (⟨k.1 - 1, by omega⟩, 5) * y (.Y ⟨k.1 - 1, by omega⟩) else 0) -
      (if h : k.1 < n then
          κ.k (⟨k.1, h⟩, 2) * y (.X ⟨k.1, h⟩) -
            κ.k (⟨k.1, h⟩, 5) * y (.Y ⟨k.1, h⟩) else 0) := by
  -- Evaluate `massActionVectorField κ y (.S k)` directly and combine with `nsite_field_X`, `nsite_field_Y`
  have hS : (nsiteNetwork n).massActionVectorField κ y (.S k) =
      (if h : k.1 < n then
          -(κ.k (⟨k.1, h⟩, 0) * (y .E * y (.S k))) +
            κ.k (⟨k.1, h⟩, 1) * y (.X ⟨k.1, h⟩) +
            κ.k (⟨k.1, h⟩, 5) * y (.Y ⟨k.1, h⟩) else 0) +
      (if h : 0 < k.1 then
          κ.k (⟨k.1 - 1, by omega⟩, 2) * y (.X ⟨k.1 - 1, by omega⟩) -
            κ.k (⟨k.1 - 1, by omega⟩, 3) * (y .F * y (.S k)) +
            κ.k (⟨k.1 - 1, by omega⟩, 4) * y (.Y ⟨k.1 - 1, by omega⟩) else 0) := by
    rw [massActionVectorField_apply]
    change (∑ r : Fin n × Fin 6, _) = _
    rw [Fintype.sum_prod_type]
    have hstep : ∀ i : Fin n,
        (∑ r2 : Fin 6, (nsiteNetwork n).massActionRate κ (i, r2) y *
          (nsiteNetwork n).reactionVector (i, r2) (.S k)) =
        (if k.1 = i.1 then
            -(κ.k (i, 0) * (y .E * y (.S k))) + κ.k (i, 1) * y (.X i) + κ.k (i, 5) * y (.Y i)
          else 0) +
        (if k.1 = i.1 + 1 then
            κ.k (i, 2) * y (.X i) - κ.k (i, 3) * (y .F * y (.S k)) + κ.k (i, 4) * y (.Y i)
          else 0) := by
      intro i
      rw [Fin.sum_univ_six]
      have hE_ne : (NSiteSpecies.E : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by intro h; cases h
      have hF_ne : (NSiteSpecies.F : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by intro h; cases h
      simp only [massActionRate, reactionVector_apply, nsiteNetwork, nsiteReaction]
      simp_rw [massActionMonomial_pair hE_ne, massActionMonomial_pair hF_ne,
        massActionMonomial_singleton]
      have hne_lo_hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      by_cases hlo : k.1 = i.1
      · have hk : k = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := Fin.ext hlo
        have hhi : k.1 ≠ i.1 + 1 := by omega
        have hne : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
          rw [hk]; intro heq; exact hne_lo_hi (NSiteSpecies.S.inj heq)
        simp [hk, hlo, hhi, hne, pairComplex, singletonComplex]
      · by_cases hhi : k.1 = i.1 + 1
        · have hk : k = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := Fin.ext hhi
          have hne : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            rw [hk]; intro heq; exact hne_lo_hi (NSiteSpecies.S.inj heq).symm
          simp [hk, hlo, hhi, hne, pairComplex, singletonComplex]; ring
        · have hne1 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            intro heq; exact hlo (congr_arg Fin.val (NSiteSpecies.S.inj heq))
          have hne2 : (NSiteSpecies.S k : NSiteSpecies n) ≠ .S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
            intro heq; exact hhi (congr_arg Fin.val (NSiteSpecies.S.inj heq))
          simp [hlo, hhi, hne1, hne2, pairComplex, singletonComplex]
    simp_rw [hstep, sum_add_distrib]
    congr 1
    · by_cases hk : k.1 < n
      · rw [dif_pos hk, sum_eq_single (⟨k.1, hk⟩ : Fin n)]
        · simp
        · intro i _ hi
          have : k.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
          simp [this]
        · simp
      · rw [dif_neg hk]
        exact sum_eq_zero fun i _ => if_neg (by omega)
    · by_cases hk : 0 < k.1
      · rw [dif_pos hk, sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin n)]
        · have hkeq : k.1 = k.1 - 1 + 1 := by omega
          rw [if_pos hkeq]
        · intro i _ hi
          have : k.1 ≠ i.1 + 1 := fun h => hi (Fin.ext (by dsimp; omega))
          simp [this]
        · simp
      · rw [dif_neg hk]
        exact sum_eq_zero fun i _ => if_neg (by omega)
  rw [hS]
  by_cases hkn : k.1 < n <;> by_cases hk0 : 0 < k.1
  · rw [dif_pos hkn, dif_pos hk0, dif_pos hkn, dif_pos hk0, dif_pos hk0, dif_pos hkn,
      nsite_field_X, nsite_field_Y]
    have hlo : (⟨k.1, Nat.lt_succ_of_lt hkn⟩ : Fin (n + 1)) = k := Fin.ext rfl
    have hhi : (⟨k.1 - 1 + 1, Nat.succ_lt_succ (by omega : k.1 - 1 < n)⟩ : Fin (n + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hlo, hhi]; ring
  · rw [dif_pos hkn, dif_neg hk0, dif_pos hkn, dif_neg hk0, dif_neg hk0, dif_pos hkn,
      nsite_field_X]
    have hlo : (⟨k.1, Nat.lt_succ_of_lt hkn⟩ : Fin (n + 1)) = k := Fin.ext rfl
    rw [hlo]; ring
  · rw [dif_neg hkn, dif_pos hk0, dif_neg hkn, dif_pos hk0, dif_pos hk0, dif_neg hkn,
      nsite_field_Y]
    have hhi : (⟨k.1 - 1 + 1, Nat.succ_lt_succ (by omega : k.1 - 1 < n)⟩ : Fin (n + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hhi]; ring
  · rw [dif_neg hkn, dif_neg hk0, dif_neg hkn, dif_neg hk0, dif_neg hk0, dif_neg hkn]; ring

/-- If `(nsiteNetwork n).massActionJacobianCLM κ x v = 0`, then all three linearized per-step
equations hold for `v` at `x`. -/
private theorem jacobian_zero_implies_step_eqs {n : ℕ}
    (κ : (nsiteNetwork n).RateConstants) (x v : Concentration (NSiteSpecies n))
    (hJv : (nsiteNetwork n).massActionJacobianCLM κ x v = 0) :
    (∀ i : Fin n,
      κ.k (i, 0) * (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
        x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
        (κ.k (i, 1) + κ.k (i, 2)) * v (.X i)) ∧
    (∀ i : Fin n,
      κ.k (i, 3) * (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
        x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
        (κ.k (i, 4) + κ.k (i, 5)) * v (.Y i)) ∧
    (∀ i : Fin n, κ.k (i, 2) * v (.X i) = κ.k (i, 5) * v (.Y i)) := by
  -- Directional derivative of each coordinate `s` at `t = 0` is `0`!
  have hdir : ∀ s : NSiteSpecies n,
      HasDerivAt (fun t : ℝ => (nsiteNetwork n).massActionVectorField κ (x + t • v) s) 0 0 := by
    intro s
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
      have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
      simpa using h1
    have hfx : HasFDerivAt (fun y => (nsiteNetwork n).massActionVectorField κ y)
        ((nsiteNetwork n).massActionJacobianCLM κ x) (x + (0 : ℝ) • v) := by
      simpa using (nsiteNetwork n).massActionVectorField_hasFDerivAt κ x
    have hcomp := hfx.comp_hasDerivAt (0 : ℝ) hline
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NSiteSpecies n => ℝ) s).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hzero : (nsiteNetwork n).massActionJacobianCLM κ x v s = 0 := congr_fun hJv s
    have hproj' : HasDerivAt (fun t : ℝ => (nsiteNetwork n).massActionVectorField κ (x + t • v) s)
        ((nsiteNetwork n).massActionJacobianCLM κ x v s) (0 : ℝ) := hproj
    rwa [hzero] at hproj'
  have hlin_coord : ∀ s : NSiteSpecies n,
      HasDerivAt (fun t : ℝ => (x + t • v) s) (v s) 0 := fun s => by
    have h := (hasDerivAt_const (0 : ℝ) (x s)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v s))
    simpa using h
  -- 1. `X i` equation
  have hX : ∀ i : Fin n,
      κ.k (i, 0) * (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
        x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
        (κ.k (i, 1) + κ.k (i, 2)) * v (.X i) := by
    intro i
    have hd1 := hdir (.X i)
    simp_rw [nsite_field_X] at hd1
    have hd2 : HasDerivAt (fun t : ℝ =>
        κ.k (i, 0) * ((x + t • v) .E * (x + t • v) (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) -
          (κ.k (i, 1) + κ.k (i, 2)) * (x + t • v) (.X i))
        (κ.k (i, 0) * (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) -
          (κ.k (i, 1) + κ.k (i, 2)) * v (.X i)) 0 := by
      have hprod := (hlin_coord .E).fun_mul (hlin_coord (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      have h := (hprod.const_mul (κ.k (i, 0))).fun_sub
        ((hlin_coord (.X i)).const_mul (κ.k (i, 1) + κ.k (i, 2)))
      simpa using h
    linarith [hd1.unique hd2]
  -- 2. `Y i` equation
  have hY : ∀ i : Fin n,
      κ.k (i, 3) * (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
        x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
        (κ.k (i, 4) + κ.k (i, 5)) * v (.Y i) := by
    intro i
    have hd1 := hdir (.Y i)
    simp_rw [nsite_field_Y] at hd1
    have hd2 : HasDerivAt (fun t : ℝ =>
        κ.k (i, 3) * ((x + t • v) .F * (x + t • v) (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) -
          (κ.k (i, 4) + κ.k (i, 5)) * (x + t • v) (.Y i))
        (κ.k (i, 3) * (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
          x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) -
          (κ.k (i, 4) + κ.k (i, 5)) * v (.Y i)) 0 := by
      have hprod := (hlin_coord .F).fun_mul (hlin_coord (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
      have h := (hprod.const_mul (κ.k (i, 3))).fun_sub
        ((hlin_coord (.Y i)).const_mul (κ.k (i, 4) + κ.k (i, 5)))
      simpa using h
    linarith [hd1.unique hd2]
  -- 3. Linearized current `I_i(v) = c_i v(X_i) - f_i v(Y_i) = 0` by induction on `k`
  have hlevel : ∀ k : Fin (n + 1),
      (if h : 0 < k.1 then
          κ.k (⟨k.1 - 1, by omega⟩, 2) * v (.X ⟨k.1 - 1, by omega⟩) -
            κ.k (⟨k.1 - 1, by omega⟩, 5) * v (.Y ⟨k.1 - 1, by omega⟩) else 0) =
      (if h : k.1 < n then
          κ.k (⟨k.1, h⟩, 2) * v (.X ⟨k.1, h⟩) -
            κ.k (⟨k.1, h⟩, 5) * v (.Y ⟨k.1, h⟩) else 0) := by
    intro k
    have hd_lhs : HasDerivAt (fun t : ℝ =>
        (nsiteNetwork n).massActionVectorField κ (x + t • v) (.S k) +
          (if h : k.1 < n then (nsiteNetwork n).massActionVectorField κ (x + t • v) (.X ⟨k.1, h⟩) else 0) +
          (if h : 0 < k.1 then (nsiteNetwork n).massActionVectorField κ (x + t • v) (.Y ⟨k.1 - 1, by omega⟩) else 0))
        0 0 := by
      have h1 := hdir (.S k)
      have h2 : HasDerivAt (fun t : ℝ =>
          if h : k.1 < n then (nsiteNetwork n).massActionVectorField κ (x + t • v) (.X ⟨k.1, h⟩) else 0) 0 0 := by
        split_ifs with h
        · exact hdir (.X ⟨k.1, h⟩)
        · exact hasDerivAt_const 0 0
      have h3 : HasDerivAt (fun t : ℝ =>
          if h : 0 < k.1 then (nsiteNetwork n).massActionVectorField κ (x + t • v) (.Y ⟨k.1 - 1, by omega⟩) else 0) 0 0 := by
        split_ifs with h
        · exact hdir (.Y ⟨k.1 - 1, by omega⟩)
        · exact hasDerivAt_const 0 0
      simpa using (h1.fun_add h2).fun_add h3
    simp_rw [nsite_field_level] at hd_lhs
    have hd_rhs : HasDerivAt (fun t : ℝ =>
        (if h : 0 < k.1 then
            κ.k (⟨k.1 - 1, by omega⟩, 2) * (x + t • v) (.X ⟨k.1 - 1, by omega⟩) -
              κ.k (⟨k.1 - 1, by omega⟩, 5) * (x + t • v) (.Y ⟨k.1 - 1, by omega⟩) else 0) -
        (if h : k.1 < n then
            κ.k (⟨k.1, h⟩, 2) * (x + t • v) (.X ⟨k.1, h⟩) -
              κ.k (⟨k.1, h⟩, 5) * (x + t • v) (.Y ⟨k.1, h⟩) else 0))
        ((if h : 0 < k.1 then
            κ.k (⟨k.1 - 1, by omega⟩, 2) * v (.X ⟨k.1 - 1, by omega⟩) -
              κ.k (⟨k.1 - 1, by omega⟩, 5) * v (.Y ⟨k.1 - 1, by omega⟩) else 0) -
        (if h : k.1 < n then
            κ.k (⟨k.1, h⟩, 2) * v (.X ⟨k.1, h⟩) -
              κ.k (⟨k.1, h⟩, 5) * v (.Y ⟨k.1, h⟩) else 0)) 0 := by
      have ha : HasDerivAt (fun t : ℝ =>
          if h : 0 < k.1 then
            κ.k (⟨k.1 - 1, by omega⟩, 2) * (x + t • v) (.X ⟨k.1 - 1, by omega⟩) -
              κ.k (⟨k.1 - 1, by omega⟩, 5) * (x + t • v) (.Y ⟨k.1 - 1, by omega⟩) else 0)
          (if h : 0 < k.1 then
            κ.k (⟨k.1 - 1, by omega⟩, 2) * v (.X ⟨k.1 - 1, by omega⟩) -
              κ.k (⟨k.1 - 1, by omega⟩, 5) * v (.Y ⟨k.1 - 1, by omega⟩) else 0) 0 := by
        split_ifs with h
        · exact ((hlin_coord (.X ⟨k.1 - 1, by omega⟩)).const_mul _).fun_sub
            ((hlin_coord (.Y ⟨k.1 - 1, by omega⟩)).const_mul _)
        · exact hasDerivAt_const 0 0
      have hb : HasDerivAt (fun t : ℝ =>
          if h : k.1 < n then
            κ.k (⟨k.1, h⟩, 2) * (x + t • v) (.X ⟨k.1, h⟩) -
              κ.k (⟨k.1, h⟩, 5) * (x + t • v) (.Y ⟨k.1, h⟩) else 0)
          (if h : k.1 < n then
            κ.k (⟨k.1, h⟩, 2) * v (.X ⟨k.1, h⟩) -
              κ.k (⟨k.1, h⟩, 5) * v (.Y ⟨k.1, h⟩) else 0) 0 := by
        split_ifs with h
        · exact ((hlin_coord (.X ⟨k.1, h⟩)).const_mul _).fun_sub
            ((hlin_coord (.Y ⟨k.1, h⟩)).const_mul _)
        · exact hasDerivAt_const 0 0
      exact ha.fun_sub hb
    linarith [hd_lhs.unique hd_rhs]
  have hI_aux : ∀ m : ℕ, ∀ hm : m < n,
      κ.k (⟨m, hm⟩, 2) * v (.X ⟨m, hm⟩) - κ.k (⟨m, hm⟩, 5) * v (.Y ⟨m, hm⟩) = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hlevel ⟨0, Nat.lt_succ_of_lt hm⟩
      simp only [lt_self_iff_false, dite_false, hm, dite_true] at h0
      linarith
    | succ k ih =>
      intro hm
      have hk := hlevel ⟨k + 1, Nat.lt_succ_of_lt hm⟩
      have hpos : 0 < k + 1 := Nat.succ_pos k
      simp only [hpos, dite_true, hm, Nat.add_sub_cancel] at hk
      linarith [ih (by omega)]
  exact ⟨hX, hY, fun i => by linarith [hI_aux i.1 i.2]⟩

/-- Algebraic log-derivative polynomials `dPolyG = u G'`, `dPolyT = u T'`, `dPolyP = u P'`,
`dPolyH = u H'`. -/
private noncomputable def dPolyG (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, (i : ℝ) * coeffG n i * u ^ i

private noncomputable def dPolyT (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range (n - 1), (i : ℝ) * coeffT n i * u ^ i

private noncomputable def dPolyP (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (k : ℝ) * coeffP n k * u ^ k

private noncomputable def dPolyA (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, (i : ℝ) * coeffA n i * u ^ i

private noncomputable def dPolyBhat (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n, (i : ℝ) * coeffBhat n i * u ^ i

private noncomputable def dPolyH (n : ℕ) (u : ℝ) : ℝ :=
  epsVal n * dPolyG n u + (rVal n - u) * dPolyT n u - u * polyT n u

/-- The elasticity `Λ(u) = u (log L)'(u)`. At a root `polyU n u = 0`, `Λ(u) ≠ 0` implies
nondegeneracy of `stateOfU n u`. -/
private noncomputable def lambdaVal (n : ℕ) (u : ℝ) : ℝ :=
  -u / (rVal n - u) - u / (1 - u) + dPolyP n u / polyP n u + dPolyG n u / polyG n u -
    1 - u / (1 + u) - 2 * (dPolyH n u / polyH n u)

private theorem dPolyA_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    dPolyA n u = dPolyG n u - u * dPolyT n u - u * polyT n u := by
  unfold dPolyA dPolyG dPolyT polyT coeffA
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  have h1 : (∑ i ∈ range n, (i : ℝ) * (if 0 < i then coeffT n (i - 1) else 0) * u ^ i) =
      u * (∑ i ∈ range (n - 1), (i : ℝ) * coeffT n i * u ^ i) +
      u * (∑ i ∈ range (n - 1), coeffT n i * u ^ i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    have hIco : (∑ i ∈ range n, (i : ℝ) * (if 0 < i then coeffT n (i - 1) else 0) * u ^ i) =
        ∑ i ∈ Ico 1 n, (i : ℝ) * coeffT n (i - 1) * u ^ i := by
      have hrange : range n = insert 0 (Ico 1 n) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hrange, sum_insert (by simp)]
      simp only [lt_self_iff_false, ite_false, mul_zero, zero_mul, zero_add]
      refine sum_congr rfl fun i hi => ?_
      have : 0 < i := (mem_Ico.mp hi).1
      simp [this]
    rw [hIco]
    refine sum_bij (fun i _ => i - 1) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
      (fun j hj => ?_) (fun i hi => ?_)
    · simp only [mem_Ico] at hi; simp only [mem_range]; omega
    · simp only [mem_Ico] at hi₁ hi₂; omega
    · simp only [mem_range] at hj
      exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [mem_Ico] at hi
      have hcast : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
        have : i = (i - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast, show u ^ i = u ^ (i - 1) * u by rw [← pow_succ, show i - 1 + 1 = i by omega]]
      ring
  linarith

private theorem dPolyBhat_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    dPolyBhat n u = dPolyG n u - dPolyT n u := by
  unfold dPolyBhat dPolyG dPolyT coeffBhat
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  have hsplit : range n = insert (n - 1) (range (n - 1)) := by
    ext x; simp only [mem_range, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have hlast : ¬ (n - 1 + 1 < n) := by omega
  simp only [hlast, ite_false, mul_zero, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have : i + 1 < n := by simp only [mem_range] at hi; omega
  simp [this]

private theorem dPolyP_eq {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    dPolyP n u = dPolyG n u + (n : ℝ) * coeffG n (n - 1) * u ^ n := by
  unfold dPolyP dPolyG coeffP coeffG
  rw [sum_range_succ]
  have hlast : gPExp n n = gExp n (n - 1) := by simp [gPExp]
  rw [hlast]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  simp [gPExp, hlt]

/-- **Purely algebraic nondegeneracy criterion:** at any root `u ∈ (0, rVal n)` of `polyU n u = 0`,
if `lambdaVal n u ≠ 0`, then `stateOfU n u` is a nondegenerate steady state of `nsiteNetwork n`. -/
private theorem stateOfU_isNondegenerate {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hur : u < rVal n) (hroot : polyU n u = 0) (hlam : lambdaVal n u ≠ 0) :
    (nsiteNetwork n).IsNondegenerateSteadyState (dyadicRates hn) (stateOfU n u) := by
  intro v hv_stoich hJv
  set x := stateOfU n u with hx_def
  have hxpos : x.Positive := stateOfU_positive hn hu0 hur
  obtain ⟨hvE, hvF, hvS⟩ := stoichSubspace_preserves_totals hv_stoich
  obtain ⟨hJX, hJY, hJI⟩ := jacobian_zero_implies_step_eqs (dyadicRates hn) x v hJv
  -- Relative perturbations `ρE, ρF, ρs, δ`
  set ρE : ℝ := v .E / x .E
  set ρF : ℝ := v .F / x .F
  set ρs : ℝ := v (.S 0) / x (.S 0)
  set δ : ℝ := ρE - ρF
  -- Step ratios: `v(S_{i+1}) / x(S_{i+1}) = v(S_i) / x(S_i) + δ`
  have hstep_ratio : ∀ i : Fin n,
      v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) / x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) =
        v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) / x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + δ ∧
      v (.X i) / x (.X i) = ρE + v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) / x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ∧
      v (.Y i) / x (.Y i) = ρF + v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) / x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
    intro i
    have hX_ss : (dyadicRates hn).k (i, 0) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
        ((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) * x (.X i) := by
      simp only [dyadicRates, x, stateOfU]
      have hP : coeffP n i.1 ≠ 0 := (coeffP_pos n i.1).ne'
      field_simp; ring
    have hY_ss : (dyadicRates hn).k (i, 3) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
        ((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) * x (.Y i) := by
      simp only [dyadicRates, x, stateOfU]
      have hP : coeffP n (i.1 + 1) ≠ 0 := (coeffP_pos n (i.1 + 1)).ne'
      field_simp; ring
    have hI_ss : (dyadicRates hn).k (i, 2) * x (.X i) = (dyadicRates hn).k (i, 5) * x (.Y i) := by
      simp only [dyadicRates, x, stateOfU]; rw [pow_succ]; ring
    have hk0 : 0 < (dyadicRates hn).k (i, 0) := (dyadicRates hn).positive (i, 0)
    have hk12 : 0 < (dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2) :=
      add_pos ((dyadicRates hn).positive (i, 1)) ((dyadicRates hn).positive (i, 2))
    have hk3 : 0 < (dyadicRates hn).k (i, 3) := (dyadicRates hn).positive (i, 3)
    have hk45 : 0 < (dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5) :=
      add_pos ((dyadicRates hn).positive (i, 4)) ((dyadicRates hn).positive (i, 5))
    have hk2 : 0 < (dyadicRates hn).k (i, 2) := (dyadicRates hn).positive (i, 2)
    have hk5 : 0 < (dyadicRates hn).k (i, 5) := (dyadicRates hn).positive (i, 5)
    have hX_rel : v (.X i) / x (.X i) =
        ρE + v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) / x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
      have h1 := hJX i
      have hneX : x (.X i) ≠ 0 := (hxpos (.X i)).ne'
      have hneE : x .E ≠ 0 := (hxpos .E).ne'
      have hneS : x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≠ 0 := (hxpos _).ne'
      simp only [ρE]
      rw [div_add_div _ _ hneE hneS, div_eq_div_iff hneX (mul_ne_zero hneE hneS)]
      have : ((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) *
          (v (.X i) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) =
          ((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) *
          ((v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
            x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) * x (.X i)) := by
        calc ((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) *
              (v (.X i) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
            = (((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) * v (.X i)) *
              (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := by ring
          _ = ((dyadicRates hn).k (i, 0) * (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) *
              (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := by rw [← h1]
          _ = (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) *
              ((dyadicRates hn).k (i, 0) * (x .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) := by ring
          _ = (v .E * x (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                x .E * v (.S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) *
              (((dyadicRates hn).k (i, 1) + (dyadicRates hn).k (i, 2)) * x (.X i)) := by rw [hX_ss]
          _ = _ := by ring
      exact mul_left_cancel₀ hk12.ne' this
    have hY_rel : v (.Y i) / x (.Y i) =
        ρF + v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) / x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
      have h1 := hJY i
      have hneY : x (.Y i) ≠ 0 := (hxpos (.Y i)).ne'
      have hneF : x .F ≠ 0 := (hxpos .F).ne'
      have hneS : x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ≠ 0 := (hxpos _).ne'
      simp only [ρF]
      rw [div_add_div _ _ hneF hneS, div_eq_div_iff hneY (mul_ne_zero hneF hneS)]
      have : ((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) *
          (v (.Y i) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) =
          ((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) *
          ((v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
            x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) * x (.Y i)) := by
        calc ((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) *
              (v (.Y i) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
            = (((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) * v (.Y i)) *
              (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by ring
          _ = ((dyadicRates hn).k (i, 3) * (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
                x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) *
              (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by rw [← h1]
          _ = (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
                x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
              ((dyadicRates hn).k (i, 3) * (x .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) := by ring
          _ = (v .F * x (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
                x .F * v (.S ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
              (((dyadicRates hn).k (i, 4) + (dyadicRates hn).k (i, 5)) * x (.Y i)) := by rw [hY_ss]
          _ = _ := by ring
      exact mul_left_cancel₀ hk45.ne' this
    have hXY_rel : v (.X i) / x (.X i) = v (.Y i) / x (.Y i) := by
      have hneX : x (.X i) ≠ 0 := (hxpos (.X i)).ne'
      have hneY : x (.Y i) ≠ 0 := (hxpos (.Y i)).ne'
      rw [div_eq_div_iff hneX hneY]
      have : (dyadicRates hn).k (i, 2) * (v (.X i) * x (.Y i)) =
          (dyadicRates hn).k (i, 2) * (v (.Y i) * x (.X i)) := by
        calc (dyadicRates hn).k (i, 2) * (v (.X i) * x (.Y i))
            = ((dyadicRates hn).k (i, 2) * v (.X i)) * x (.Y i) := by ring
          _ = ((dyadicRates hn).k (i, 5) * v (.Y i)) * x (.Y i) := by rw [hJI i]
          _ = v (.Y i) * ((dyadicRates hn).k (i, 5) * x (.Y i)) := by ring
          _ = v (.Y i) * ((dyadicRates hn).k (i, 2) * x (.X i)) := by rw [← hI_ss]
          _ = _ := by ring
      exact mul_left_cancel₀ hk2.ne' this
    refine ⟨by linarith, hX_rel, hY_rel⟩
  -- Induction on `k`: `v(S k) = (ρs + k * δ) * x(S k)`
  have hvS_formula : ∀ k : Fin (n + 1), v (.S k) = (ρs + (k.1 : ℝ) * δ) * x (.S k) := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, ρs]
      exact (div_mul_cancel₀ _ (hxpos (.S 0)).ne').symm
    | succ m ih =>
      have hstep := (hstep_ratio ⟨m, by omega⟩).1
      have ihm := ih (by omega)
      have hrel : v (.S ⟨m, by omega⟩) / x (.S ⟨m, by omega⟩) = ρs + (m : ℝ) * δ := by
        rw [ihm, mul_div_cancel_right₀ _ (hxpos _).ne']
      rw [hrel] at hstep
      have hne : x (.S ⟨m + 1, hk⟩) ≠ 0 := (hxpos _).ne'
      rw [div_eq_iff hne] at hstep
      rw [hstep]; push_cast; ring
  have hvX_formula : ∀ i : Fin n, v (.X i) = (ρE + ρs + (i.1 : ℝ) * δ) * x (.X i) := by
    intro i
    have hrel := (hstep_ratio i).2.1
    have hS := hvS_formula ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    rw [hS, mul_div_cancel_right₀ _ (hxpos _).ne'] at hrel
    rw [div_eq_iff (hxpos (.X i)).ne'] at hrel
    rw [hrel]; ring
  have hvY_formula : ∀ i : Fin n, v (.Y i) = (ρF + ρs + ((i.1 : ℝ) + 1) * δ) * x (.Y i) := by
    intro i
    have hrel := (hstep_ratio i).2.2
    have hS := hvS_formula ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    rw [hS, mul_div_cancel_right₀ _ (hxpos _).ne'] at hrel
    rw [div_eq_iff (hxpos (.Y i)).ne'] at hrel
    rw [hrel]; push_cast; ring
  -- Evaluate the three linearized conservation equations!
  have h1mu : 0 < 1 - u := by
    have : rVal n < 1 := by unfold rVal; linarith [epsVal_pos n]
    linarith
  have hG := polyG_pos hn hu0
  have hH := polyH_pos hn hu0 hur
  have hM := Mtot_pos n
  have hP : 0 < polyP n u := by
    rw [polyP_eq hn]; exact add_pos hG (mul_pos (coeffG_pos n (n - 1)) (pow_pos hu0 n))
  have hs_def : (rVal n - u) / (u * polyH n u) = (rVal n - u) / (u * polyH n u) := rfl
  let s_val : ℝ := (rVal n - u) / (u * polyH n u)
  let F_val : ℝ := Mtot n * polyH n u / ((1 - u) * polyG n u)
  let E_val : ℝ := u * F_val
  have hsumX : ∑ i : Fin n, x (.X i) = E_val * s_val * polyA n u := by
    simp only [x, stateOfU, polyA, E_val, F_val, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (u * (Mtot n * polyH n u / ((1 - u) * polyG n u))) *
        ((rVal n - u) / (u * polyH n u)) * coeffA n i * u ^ i), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hsum_iX : ∑ i : Fin n, (i.1 : ℝ) * x (.X i) = E_val * s_val * dPolyA n u := by
    simp only [x, stateOfU, dPolyA, E_val, F_val, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (i : ℝ) * ((u * (Mtot n * polyH n u / ((1 - u) * polyG n u))) *
        ((rVal n - u) / (u * polyH n u)) * coeffA n i * u ^ i)), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hsumY : ∑ i : Fin n, x (.Y i) = F_val * s_val * (u * polyBhat n u) := by
    simp only [x, stateOfU, polyBhat, F_val, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (Mtot n * polyH n u / ((1 - u) * polyG n u)) *
        ((rVal n - u) / (u * polyH n u)) * coeffBhat n i * u ^ (i + 1)), mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hsum_iY : ∑ i : Fin n, ((i.1 : ℝ) + 1) * x (.Y i) =
      F_val * s_val * (u * (dPolyBhat n u + polyBhat n u)) := by
    simp only [x, stateOfU, dPolyBhat, polyBhat, F_val, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      ((i : ℝ) + 1) * ((Mtot n * polyH n u / ((1 - u) * polyG n u)) *
        ((rVal n - u) / (u * polyH n u)) * coeffBhat n i * u ^ (i + 1)))]
    rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hsumS : ∑ k : Fin (n + 1), x (.S k) = s_val * polyP n u := by
    simp only [x, stateOfU, polyP, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((rVal n - u) / (u * polyH n u)) * coeffP n k * u ^ k), mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hsum_kS : ∑ k : Fin (n + 1), (k.1 : ℝ) * x (.S k) = s_val * dPolyP n u := by
    simp only [x, stateOfU, dPolyP, s_val]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (k : ℝ) * (((rVal n - u) / (u * polyH n u)) * coeffP n k * u ^ k)), mul_sum]
    exact sum_congr rfl fun k _ => by ring
  -- Expand `totalE v = 0`, `totalF v = 0`, `totalS v = 0`!
  obtain ⟨htotE, htotF, htotS⟩ := stateOfU_totals hn hu0 hur hroot
  have heqE : ρE * (rVal n * Mtot n) + ρs * (E_val * s_val * polyA n u) +
      δ * (E_val * s_val * dPolyA n u) = 0 := by
    have hvE' : v .E = ρE * x .E := (div_mul_cancel₀ _ (hxpos .E).ne').symm
    have hXsum_v : ∑ i : Fin n, v (.X i) =
        (ρE + ρs) * (∑ i : Fin n, x (.X i)) + δ * (∑ i : Fin n, (i.1 : ℝ) * x (.X i)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hvX_formula i]; ring
    have h1 : totalE v = ρE * totalE x + ρs * (∑ i : Fin n, x (.X i)) +
        δ * (∑ i : Fin n, (i.1 : ℝ) * x (.X i)) := by
      unfold totalE; rw [hvE', hXsum_v]; ring
    rw [hvE, htotE, hsumX, hsum_iX] at h1; linarith
  have heqF : ρF * Mtot n + ρs * (F_val * s_val * (u * polyBhat n u)) +
      δ * (F_val * s_val * (u * (dPolyBhat n u + polyBhat n u))) = 0 := by
    have hvF' : v .F = ρF * x .F := (div_mul_cancel₀ _ (hxpos .F).ne').symm
    have hYsum_v : ∑ i : Fin n, v (.Y i) =
        (ρF + ρs) * (∑ i : Fin n, x (.Y i)) + δ * (∑ i : Fin n, ((i.1 : ℝ) + 1) * x (.Y i)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hvY_formula i]; ring
    have h1 : totalF v = ρF * totalF x + ρs * (∑ i : Fin n, x (.Y i)) +
        δ * (∑ i : Fin n, ((i.1 : ℝ) + 1) * x (.Y i)) := by
      unfold totalF; rw [hvF', hYsum_v]; ring
    rw [hvF, htotF, hsumY, hsum_iY] at h1; linarith
  have heqS : ρs * (s_val * polyP n u) + δ * (s_val * dPolyP n u) -
      ρE * E_val - ρF * F_val = 0 := by
    have hvE' : v .E = ρE * E_val := (div_mul_cancel₀ _ (hxpos .E).ne').symm
    have hvF' : v .F = ρF * F_val := (div_mul_cancel₀ _ (hxpos .F).ne').symm
    have hSsum_v : ∑ k : Fin (n + 1), v (.S k) =
        ρs * (∑ k : Fin (n + 1), x (.S k)) + δ * (∑ k : Fin (n + 1), (k.1 : ℝ) * x (.S k)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [hvS_formula k]; ring
    have h1 : totalS v - totalE v - totalF v =
        (∑ k : Fin (n + 1), v (.S k)) - v .E - v .F := by
      unfold totalS totalE totalF; ring
    rw [hvS, hvE, hvF, hSsum_v, hsumS, hsum_kS, hvE', hvF'] at h1
    linarith
  -- Solve `heqE - r * heqF = 0` for `ρs`, then `heqF = 0` for `ρF`!
  have hA_eq := polyA_eq hn u
  have hB_eq := polyBhat_eq hn u
  have hdA_eq := dPolyA_eq hn u
  have hdB_eq := dPolyBhat_eq hn u
  have hH_def : polyH n u = (1 - rVal n) * polyG n u + (rVal n - u) * polyT n u := by
    unfold polyH rVal; ring
  have hdH_def : dPolyH n u = (1 - rVal n) * dPolyG n u + (rVal n - u) * dPolyT n u - u * polyT n u := by
    unfold dPolyH rVal; ring
  have hρs_eq : ρs = -(rVal n / (rVal n - u) + dPolyH n u / polyH n u) * δ := by
    have hdiff : (ρE * (rVal n * Mtot n) + ρs * (E_val * s_val * polyA n u) +
        δ * (E_val * s_val * dPolyA n u)) -
        rVal n * (ρF * Mtot n + ρs * (F_val * s_val * (u * polyBhat n u)) +
          δ * (F_val * s_val * (u * (dPolyBhat n u + polyBhat n u)))) = 0 := by
      rw [heqE, heqF]; ring
    have hρE_sub : ρE = ρF + δ := by simp only [δ]; ring
    rw [hρE_sub, hA_eq, hB_eq, hdA_eq, hdB_eq] at hdiff
    simp only [E_val, F_val, s_val] at hdiff
    have hru : rVal n - u ≠ 0 := (sub_pos.mpr hur).ne'
    have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
    have hG_ne : polyG n u ≠ 0 := hG.ne'
    have hH_ne : polyH n u ≠ 0 := hH.ne'
    have hM_ne : Mtot n ≠ 0 := hM.ne'
    have hu_ne : u ≠ 0 := hu0.ne'
    -- Clear denominators in `hdiff`
    have hcleared : Mtot n * (rVal n - u) * polyH n u *
        (ρs + (rVal n / (rVal n - u) + dPolyH n u / polyH n u) * δ) = 0 := by
      have hid : Mtot n * (rVal n - u) * polyH n u *
          (ρs + (rVal n / (rVal n - u) + dPolyH n u / polyH n u) * δ) =
          (1 - u) * polyG n u * ((ρF + δ) * (rVal n * Mtot n) +
            ρs * (u * (Mtot n * polyH n u / ((1 - u) * polyG n u)) *
              ((rVal n - u) / (u * polyH n u)) * (polyG n u - u * polyT n u)) +
            δ * (u * (Mtot n * polyH n u / ((1 - u) * polyG n u)) *
              ((rVal n - u) / (u * polyH n u)) * (dPolyG n u - u * dPolyT n u - u * polyT n u)) -
            rVal n * (ρF * Mtot n +
              ρs * (Mtot n * polyH n u / ((1 - u) * polyG n u) *
                ((rVal n - u) / (u * polyH n u)) * (u * (polyG n u - polyT n u))) +
              δ * (Mtot n * polyH n u / ((1 - u) * polyG n u) *
                ((rVal n - u) / (u * polyH n u)) *
                (u * (dPolyG n u - dPolyT n u + (polyG n u - polyT n u)))))) := by
        field_simp
        rw [hH_def, hdH_def]; ring
      rw [hid, hdiff, mul_zero]
    have hfac_ne : Mtot n * (rVal n - u) * polyH n u ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hM_ne hru) hH_ne
    have hzero := (mul_eq_zero.mp hcleared).resolve_left hfac_ne
    linarith
  have hρF_eq : ρF = (dPolyH n u / polyH n u + u / (1 - u) - dPolyG n u / polyG n u) * δ := by
    have h2 := heqF
    rw [hρs_eq, hB_eq, hdB_eq] at h2
    simp only [F_val, s_val] at h2
    have hru : rVal n - u ≠ 0 := (sub_pos.mpr hur).ne'
    have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
    have hG_ne : polyG n u ≠ 0 := hG.ne'
    have hH_ne : polyH n u ≠ 0 := hH.ne'
    have hM_ne : Mtot n ≠ 0 := hM.ne'
    have hu_ne : u ≠ 0 := hu0.ne'
    have hcleared : Mtot n * (ρF - (dPolyH n u / polyH n u + u / (1 - u) -
        dPolyG n u / polyG n u) * δ) = 0 := by
      have hid : Mtot n * (ρF - (dPolyH n u / polyH n u + u / (1 - u) -
          dPolyG n u / polyG n u) * δ) =
          ρF * Mtot n +
            -(rVal n / (rVal n - u) + dPolyH n u / polyH n u) * δ *
              (Mtot n * polyH n u / ((1 - u) * polyG n u) *
                ((rVal n - u) / (u * polyH n u)) * (u * (polyG n u - polyT n u))) +
            δ * (Mtot n * polyH n u / ((1 - u) * polyG n u) *
              ((rVal n - u) / (u * polyH n u)) *
              (u * (dPolyG n u - dPolyT n u + (polyG n u - polyT n u)))) := by
        field_simp
        rw [hH_def, hdH_def]; ring
      rw [hid, h2]
    have hzero := (mul_eq_zero.mp hcleared).resolve_left hM_ne
    linarith
  -- Plug into `heqS` to obtain `lambdaVal n u * δ = 0`!
  have hδ_zero : δ = 0 := by
    have hsP_eq : s_val * polyP n u = (1 + u) * F_val := by
      simp only [s_val, F_val]
      have hu_ne : u ≠ 0 := hu0.ne'
      have hH_ne : polyH n u ≠ 0 := hH.ne'
      have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
      have hG_ne : polyG n u ≠ 0 := hG.ne'
      have hU : (rVal n - u) * (1 - u) * polyP n u * polyG n u =
          Mtot n * u * (1 + u) * polyH n u ^ 2 := by
        unfold polyU at hroot; linarith
      field_simp; linarith
    have hF_pos : 0 < F_val := div_pos (mul_pos hM hH) (mul_pos h1mu hG)
    have h1u_pos : 0 < 1 + u := by linarith
    have hprod : (1 + u) * F_val * (lambdaVal n u * δ) = 0 := by
      have hid : (1 + u) * F_val * (lambdaVal n u * δ) =
          ρs * (s_val * polyP n u) + δ * (s_val * dPolyP n u) -
            (ρF + δ) * (u * F_val) - ρF * F_val := by
        have hsdP : s_val * dPolyP n u = (1 + u) * F_val * (dPolyP n u / polyP n u) := by
          rw [← hsP_eq]; field_simp [hP.ne']
        rw [hsP_eq, hsdP, hρs_eq, hρF_eq]
        unfold lambdaVal
        have hru : rVal n - u ≠ 0 := (sub_pos.mpr hur).ne'
        have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
        have h1u_ne : 1 + u ≠ 0 := h1u_pos.ne'
        have hH_ne : polyH n u ≠ 0 := hH.ne'
        have hG_ne : polyG n u ≠ 0 := hG.ne'
        have hP_ne : polyP n u ≠ 0 := hP.ne'
        field_simp; ring
      rw [hid]
      have hρE_sub : ρE = ρF + δ := by simp only [δ]; ring
      simpa only [E_val, hρE_sub] using heqS
    have hfac_ne : (1 + u) * F_val ≠ 0 := (mul_pos h1u_pos hF_pos).ne'
    have hld : lambdaVal n u * δ = 0 := (mul_eq_zero.mp hprod).resolve_left hfac_ne
    exact (mul_eq_zero.mp hld).resolve_left hlam
  -- `δ = 0` forces `ρs = 0`, `ρF = 0`, `ρE = 0`, hence `v = 0`!
  have hρs0 : ρs = 0 := by rw [hρs_eq, hδ_zero, mul_zero]
  have hρF0 : ρF = 0 := by rw [hρF_eq, hδ_zero, mul_zero]
  have hρE0 : ρE = 0 := by linarith
  ext s
  cases s with
  | E => rw [← div_mul_cancel₀ (v .E) (hxpos .E).ne']; change ρE * x .E = 0; rw [hρE0, zero_mul]
  | F => rw [← div_mul_cancel₀ (v .F) (hxpos .F).ne']; change ρF * x .F = 0; rw [hρF0, zero_mul]
  | S k => rw [hvS_formula k, hρs0, hδ_zero]; simp
  | X i => rw [hvX_formula i, hρE0, hρs0, hδ_zero]; simp
  | Y i => rw [hvY_formula i, hρF0, hρs0, hδ_zero]; simp

/-- Elasticity bound on ordinary brackets: `lambdaVal n u ≠ 0` everywhere on
`((1/2) * qBase ^ c, 2 * qBase ^ c)`. -/
private theorem ordinary_bracket_lambda_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi : i < n - 1) (k_pos : Bool) {u : ℝ}
    (hu_mem : u ∈ Set.Ioo ((1 / 2 : ℝ) * qBase ^ (-4 * ((n : ℤ) - 1 - i) + (if k_pos then 1 else -1)))
      (2 * qBase ^ (-4 * ((n : ℤ) - 1 - i) + (if k_pos then 1 else -1)))) :
    lambdaVal n u ≠ 0 := by
  set k : ℤ := if k_pos then 1 else -1
  set c : ℤ := -4 * ((n : ℤ) - 1 - i) + k
  let j : ℕ := if k_pos then i + 1 else i
  have hj : j < n := by simp only [j]; split_ifs <;> omega
  have hlo : (1 / 2 : ℝ) * qBase ^ c ≤ u := hu_mem.1.le
  have hhi : u ≤ 2 * qBase ^ c := hu_mem.2.le
  have hupos : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) (zpow_pos qBase_pos c)) hlo
  have hu_small : u ≤ 1 / 1000 := by
    have hc_le : c ≤ -3 := by simp only [c, k]; split_ifs <;> omega
    have h1 : qBase ^ c ≤ qBase ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num [qBase]) hc_le
    have hq3 : (qBase ^ (-3 : ℤ) : ℝ) ≤ 1 / 2000 := by norm_num [qBase]
    linarith
  have hr_ge : (999 / 1000 : ℝ) ≤ rVal n := by
    unfold rVal; have := epsVal_le hn
    have hq4 : (qBase ^ (-4 : ℤ) : ℝ) ≤ 1 / 1000 := by norm_num [qBase]
    linarith
  have hur : u < rVal n := by linarith
  -- Apply `dominant_term_deriv_bounds` to `G`, `T`, `P`!
  have hG_d := dominant_term_deriv_bounds qBase_ge_four hj (a := gExp n) hlo hhi
    (fun l hl => by rw [gExp_diff]; simp only [j, c, k] at hl ⊢; split_ifs at hl ⊢ <;> omega)
    (fun l hjl _ => by rw [gExp_diff]; simp only [j, c, k] at hjl ⊢; split_ifs at hjl ⊢ <;> omega)
  have hT_d := dominant_term_deriv_bounds qBase_ge_four hi (a := gTExp n) hlo hhi
    (fun l hl => by rw [gTExp_diff]; simp only [c, k]; split_ifs <;> omega)
    (fun l hil _ => by rw [gTExp_diff]; simp only [c, k]; split_ifs <;> omega)
  have hP_d := dominant_term_deriv_bounds qBase_ge_four (Nat.lt_succ_of_lt hj) (a := gPExp n) hlo hhi
    (fun l hl => by
      have hln : l < n := by omega
      rw [gPExp_diff n l hln, if_pos (by omega)]
      simp only [j, c, k] at hl ⊢; split_ifs at hl ⊢ <;> omega)
    (fun l hjl hlN => by
      have hln : l < n := by omega
      rw [gPExp_diff n l hln]; split_ifs with hlt
      · simp only [j, c, k] at hjl ⊢; split_ifs at hjl ⊢ <;> omega
      · simp only [c, k]; split_ifs <;> omega)
  have hG_bnd := dominant_term_bounds qBase_ge_four hj (a := gExp n) hlo hhi
    (fun l hl => by rw [gExp_diff]; simp only [j, c, k] at hl ⊢; split_ifs at hl ⊢ <;> omega)
    (fun l hjl _ => by rw [gExp_diff]; simp only [j, c, k] at hjl ⊢; split_ifs at hjl ⊢ <;> omega)
  have hT_bnd := dominant_term_bounds qBase_ge_four hi (a := gTExp n) hlo hhi
    (fun l hl => by rw [gTExp_diff]; simp only [c, k]; split_ifs <;> omega)
    (fun l hil _ => by rw [gTExp_diff]; simp only [c, k]; split_ifs <;> omega)
  -- Bound `|dPolyH / polyH - i|`!
  have hG_pos := polyG_pos hn hupos
  have hT_pos := polyT_pos hn hupos
  have hH_pos := polyH_pos hn hupos hur
  have h16q : (16 : ℝ) / qBase ≤ 1 / 1000 := by norm_num [qBase]
  have hG_el : |dPolyG n u / polyG n u - (j : ℝ)| ≤ 1 / 1000 := by
    have h1 : dPolyG n u / polyG n u =
        (∑ l ∈ range n, (l : ℝ) * (qBase ^ gExp n l * u ^ l)) /
          (∑ l ∈ range n, (qBase ^ gExp n l * u ^ l)) := by
      unfold dPolyG polyG coeffG; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [h1]; exact hG_d.trans h16q
  have hT_el : |dPolyT n u / polyT n u - (i : ℝ)| ≤ 1 / 1000 := by
    have h1 : dPolyT n u / polyT n u =
        (∑ l ∈ range (n - 1), (l : ℝ) * (qBase ^ gTExp n l * u ^ l)) /
          (∑ l ∈ range (n - 1), (qBase ^ gTExp n l * u ^ l)) := by
      unfold dPolyT polyT coeffT; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [h1]; exact hT_d.trans h16q
  have hP_el : |dPolyP n u / polyP n u - (j : ℝ)| ≤ 1 / 1000 := by
    have h1 : dPolyP n u / polyP n u =
        (∑ l ∈ range (n + 1), (l : ℝ) * (qBase ^ gPExp n l * u ^ l)) /
          (∑ l ∈ range (n + 1), (qBase ^ gPExp n l * u ^ l)) := by
      unfold dPolyP polyP coeffP; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [h1]; exact hP_d.trans h16q
  -- Weight `α = eps * G / H ≤ 1 / 1000`
  have hα_le : epsVal n * polyG n u / polyH n u ≤ 1 / 1000 := by
    let Gstar : ℝ := coeffG n j * u ^ j
    let Tstar : ℝ := coeffT n i * u ^ i
    have hGstar_pos : 0 < Gstar := mul_pos (coeffG_pos n j) (pow_pos hupos j)
    have hTstar_pos : 0 < Tstar := mul_pos (coeffT_pos n i) (pow_pos hupos i)
    have hG_le : polyG n u ≤ 2 * Gstar := by
      have h2 : polyG n u / Gstar ≤ 1 + 8 / qBase := hG_bnd.2
      rw [div_le_iff₀ hGstar_pos] at h2
      have h8q : (1 : ℝ) + 8 / qBase ≤ 2 := by norm_num [qBase]
      exact h2.trans (mul_le_mul_of_nonneg_right h8q hGstar_pos.le)
    have hT_ge : Tstar ≤ polyT n u := by
      have h1 : 1 ≤ polyT n u / Tstar := hT_bnd.1
      rwa [one_le_div hTstar_pos] at h1
    have hθ_le : epsVal n * Gstar / Tstar ≤ 2 / qBase ^ 2 := by
      let y : ℝ := u / qBase ^ c
      have hy2 : y ≤ 2 := (div_le_iff₀ (zpow_pos qBase_pos c)).mpr hhi
      have hypos : 0 < y := div_pos hupos (zpow_pos qBase_pos c)
      have hu_eq : u = y * qBase ^ c := (div_mul_cancel₀ u (zpow_pos qBase_pos c).ne').symm
      let b_exp : ℤ := gExp n j - gTExp n i + ((j : ℤ) - i) * c
      have hratio : Gstar / Tstar = qBase ^ b_exp * y ^ ((j : ℤ) - i) := by
        simp only [Gstar, Tstar, coeffG, coeffT, b_exp]
        rw [hu_eq]
        have hpow_ji : (y * qBase ^ c) ^ j / (y * qBase ^ c) ^ i =
            qBase ^ (((j : ℤ) - i) * c) * y ^ ((j : ℤ) - i) := by
          simp only [j]; split_ifs
          · rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero i (mul_pos hypos (zpow_pos qBase_pos c)).ne')]
            have : ((i + 1 : ℕ) : ℤ) - i = 1 := by omega
            rw [this, one_mul, zpow_one]; ring
          · rw [div_self (pow_ne_zero i (mul_pos hypos (zpow_pos qBase_pos c)).ne')]
            rw [sub_self, zero_mul, zpow_zero, zpow_zero, mul_one]
        rw [mul_div_mul_comm, hpow_ji, zpow_add₀ qBase_pos.ne', zpow_sub₀ qBase_pos.ne']; ring
      have hexp_θ : b_exp - 2 * (n : ℤ) ≤ -2 := by
        have hb_val : b_exp = if k_pos then 2 * (i : ℤ) + 2 else 2 * (i : ℤ) + 1 := by
          simp only [b_exp, gExp, gTExp, j, c, k]; split_ifs <;> push_cast <;> ring
        rw [hb_val]; split_ifs <;> omega
      have h1 : epsVal n * Gstar / Tstar = qBase ^ (b_exp - 2 * (n : ℤ)) * y ^ ((j : ℤ) - i) := by
        simp only [epsVal]; rw [mul_div_assoc, hratio, ← mul_assoc, ← zpow_add₀ qBase_pos.ne']
        congr 2; ring
      rw [h1]
      have hq_le : qBase ^ (b_exp - 2 * (n : ℤ)) ≤ qBase ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num [qBase]) hexp_θ
      have hy_le : y ^ ((j : ℤ) - i) ≤ 2 := by
        simp only [j]; split_ifs
        · have : ((i + 1 : ℕ) : ℤ) - i = 1 := by omega
          rw [this, zpow_one]; exact hy2
        · rw [sub_self, zpow_zero]; norm_num
      have hq2 : qBase ^ (-2 : ℤ) = 1 / qBase ^ 2 := by rw [zpow_neg, one_div]; norm_cast
      calc qBase ^ (b_exp - 2 * (n : ℤ)) * y ^ ((j : ℤ) - i)
          ≤ qBase ^ (-2 : ℤ) * 2 :=
            mul_le_mul hq_le hy_le (zpow_pos hypos _).le (zpow_pos qBase_pos _).le
        _ = 2 / qBase ^ 2 := by rw [hq2]; ring
    have hH_ge : (99 / 100 : ℝ) * Tstar ≤ polyH n u := by
      unfold polyH
      have h1 : (99 / 100 : ℝ) ≤ rVal n - u := by linarith
      have h2 : (99 / 100 : ℝ) * Tstar ≤ (rVal n - u) * polyT n u :=
        mul_le_mul h1 hT_ge hTstar_pos.le (by linarith)
      linarith [mul_pos (epsVal_pos n) hG_pos]
    rw [div_le_iff₀ hH_pos]
    have hnum : epsVal n * polyG n u ≤ (4 / qBase ^ 2) * Tstar := by
      have h1 : epsVal n * Gstar ≤ (2 / qBase ^ 2) * Tstar :=
        (div_le_iff₀ hTstar_pos).mp hθ_le
      have h2 : epsVal n * polyG n u ≤ epsVal n * (2 * Gstar) :=
        mul_le_mul_of_nonneg_left hG_le (epsVal_pos n).le
      have h3 : epsVal n * (2 * Gstar) = 2 * (epsVal n * Gstar) := by ring
      have h4 : 2 * ((2 / qBase ^ 2) * Tstar) = (4 / qBase ^ 2) * Tstar := by ring
      linarith
    have h4q : (4 : ℝ) / qBase ^ 2 ≤ (99 / 100000 : ℝ) := by norm_num [qBase]
    nlinarith [hTstar_pos]
  -- Now bound `|dPolyH / polyH - i|`!
  have hH_el : |dPolyH n u / polyH n u - (i : ℝ)| ≤ 1 / 100 := by
    let α : ℝ := epsVal n * polyG n u / polyH n u
    let β : ℝ := (rVal n - u) * polyT n u / polyH n u
    have hα0 : 0 ≤ α := (div_pos (mul_pos (epsVal_pos n) hG_pos) hH_pos).le
    have hβ0 : 0 ≤ β := (div_pos (mul_pos (sub_pos.mpr hur) hT_pos) hH_pos).le
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_div]; exact div_self hH_pos.ne'
    have hdecomp : dPolyH n u / polyH n u - (i : ℝ) =
        α * (dPolyG n u / polyG n u - (j : ℝ)) + α * ((j : ℝ) - i) +
          β * (dPolyT n u / polyT n u - (i : ℝ)) - u * polyT n u / polyH n u := by
      simp only [dPolyH, α, β]
      have hH_ne : polyH n u ≠ 0 := hH_pos.ne'
      have hG_ne : polyG n u ≠ 0 := hG_pos.ne'
      have hT_ne : polyT n u ≠ 0 := hT_pos.ne'
      field_simp
      unfold polyH; ring
    have hji_le : |(j : ℝ) - i| ≤ 1 := by
      simp only [j]; split_ifs
      · push_cast; norm_num
      · simp
    have huT_le : |u * polyT n u / polyH n u| ≤ 2 / 1000 := by
      rw [abs_of_pos (div_pos (mul_pos hupos hT_pos) hH_pos), div_le_iff₀ hH_pos]
      have hH_ge : (99 / 100 : ℝ) * polyT n u ≤ polyH n u := by
        unfold polyH; linarith [mul_pos (epsVal_pos n) hG_pos,
          mul_le_mul_of_nonneg_right (show (99 / 100 : ℝ) ≤ rVal n - u by linarith) hT_pos.le]
      nlinarith [hT_pos]
    rw [hdecomp]
    have h1 := abs_sub (α * (dPolyG n u / polyG n u - j) + α * (j - i) +
      β * (dPolyT n u / polyT n u - i)) (u * polyT n u / polyH n u)
    have h2 := abs_add_le (α * (dPolyG n u / polyG n u - j) + α * (j - i))
      (β * (dPolyT n u / polyT n u - i))
    have h3 := abs_add_le (α * (dPolyG n u / polyG n u - j)) (α * (j - i))
    rw [abs_mul, abs_of_nonneg hβ0] at h2
    rw [abs_mul, abs_mul, abs_of_nonneg hα0] at h3
    have hβ1 : β ≤ 1 := by linarith
    nlinarith [hα_le, hG_el, hT_el, hji_le, huT_le]
  -- Finally bound `lambdaVal n u` away from `0`!
  have hu_ru : u / (rVal n - u) ≤ 2 / 1000 := by
    rw [div_le_iff₀ (sub_pos.mpr hur)]; linarith
  have hu_1u : u / (1 - u) ≤ 2 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hu_1pu : u / (1 + u) ≤ 2 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : 0 ≤ u / (rVal n - u) := (div_pos hupos (sub_pos.mpr hur)).le
  have h2 : 0 ≤ u / (1 - u) := (div_pos hupos (by linarith)).le
  have h3 : 0 ≤ u / (1 + u) := (div_pos hupos (by linarith)).le
  rw [abs_le] at hG_el hP_el hH_el
  unfold lambdaVal
  have hneg_div : -u / (rVal n - u) = -(u / (rVal n - u)) := neg_div _ _
  rw [hneg_div]
  cases k_pos with
  | true =>
    have hj_eq : (j : ℝ) = (i : ℝ) + 1 := by simp [j]
    have hpos_lam : (0 : ℝ) < -(u / (rVal n - u)) - u / (1 - u) +
        dPolyP n u / polyP n u + dPolyG n u / polyG n u - 1 - u / (1 + u) -
        2 * (dPolyH n u / polyH n u) := by linarith
    exact hpos_lam.ne'
  | false =>
    have hj_eq : (j : ℝ) = (i : ℝ) := by simp [j]
    have hneg_lam : -(u / (rVal n - u)) - u / (1 - u) +
        dPolyP n u / polyP n u + dPolyG n u / polyG n u - 1 - u / (1 + u) -
        2 * (dPolyH n u / polyH n u) < (0 : ℝ) := by linarith
    exact hneg_lam.ne

/-- Elasticity bound on the final bracket: `lambdaVal n u < 0` everywhere on
`(1 - 2 * wBase, 1 - wBase / 2)`. -/
private theorem final_bracket_lambda_ne_zero {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu_mem : u ∈ Set.Ioo (1 - 2 * wBase) (1 - wBase / 2)) :
    lambdaVal n u ≠ 0 := by
  have hu_lo : (1 / 2 : ℝ) * qBase ^ (0 : ℤ) ≤ u := by
    simp only [zpow_zero, mul_one]; have := hu_mem.1; norm_num [wBase] at *; linarith
  have hu_hi : u ≤ 2 * qBase ^ (0 : ℤ) := by
    simp only [zpow_zero, mul_one]; have := hu_mem.2; norm_num [wBase] at *; linarith
  have hupos : 0 < u := by have := hu_mem.1; norm_num [wBase] at *; linarith
  have heps_le : epsVal n ≤ 1 / 1000000 := by
    have := epsVal_le hn
    have hq4 : (qBase ^ (-4 : ℤ) : ℝ) ≤ 1 / 1000000 := by norm_num [qBase]
    linarith
  have hur : u < rVal n := by
    unfold rVal; have := hu_mem.2; norm_num [wBase] at *; linarith
  have hG_pos := polyG_pos hn hupos
  have hT_pos := polyT_pos hn hupos
  have hH_pos := polyH_pos hn hupos hur
  have hP_pos : 0 < polyP n u := by
    rw [polyP_eq hn]; exact add_pos hG_pos (mul_pos (coeffG_pos n (n - 1)) (pow_pos hupos n))
  -- Trivial upper bounds: `dPolyG / polyG ≤ n - 1`, `dPolyP / polyP ≤ n`!
  have hG_upper : dPolyG n u / polyG n u ≤ (n - 1 : ℕ) := by
    rw [div_le_iff₀ hG_pos]
    unfold dPolyG polyG
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi_le : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by have := mem_range.mp hi; omega)
    have hterm : 0 ≤ coeffG n i * u ^ i := (mul_pos (coeffG_pos n i) (pow_pos hupos i)).le
    nlinarith
  have hP_upper : dPolyP n u / polyP n u ≤ (n : ℝ) := by
    rw [div_le_iff₀ hP_pos]
    unfold dPolyP polyP
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by have := mem_range.mp hk; omega)
    have hterm : 0 ≤ coeffP n k * u ^ k := (mul_pos (coeffP_pos n k) (pow_pos hupos k)).le
    nlinarith
  -- Lower bound on `dPolyH / polyH`: both `dPolyG/polyG` and `dPolyT/polyT` are `≥ n - 2 - 1/1000`!
  have hG_d := dominant_term_deriv_bounds qBase_ge_four (by omega : n - 1 < n) (a := gExp n)
    hu_lo hu_hi (fun l hl => by rw [gExp_diff]; omega) (fun l hbl hlN => by omega)
  have hT_d := dominant_term_deriv_bounds qBase_ge_four (by omega : n - 2 < n - 1) (a := gTExp n)
    hu_lo hu_hi (fun l hl => by rw [gTExp_diff]; omega) (fun l hbl hlN => by omega)
  have h16q : (16 : ℝ) / qBase ≤ 1 / 1000 := by norm_num [qBase]
  have hG_el : |dPolyG n u / polyG n u - ((n - 1 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    have h1 : dPolyG n u / polyG n u =
        (∑ l ∈ range n, (l : ℝ) * (qBase ^ gExp n l * u ^ l)) /
          (∑ l ∈ range n, (qBase ^ gExp n l * u ^ l)) := by
      unfold dPolyG polyG coeffG; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [h1]; exact hG_d.trans h16q
  have hT_el : |dPolyT n u / polyT n u - ((n - 2 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    have h1 : dPolyT n u / polyT n u =
        (∑ l ∈ range (n - 1), (l : ℝ) * (qBase ^ gTExp n l * u ^ l)) /
          (∑ l ∈ range (n - 1), (qBase ^ gTExp n l * u ^ l)) := by
      unfold dPolyT polyT coeffT; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [h1]; exact hT_d.trans h16q
  -- Also `u * T / H ≤ 1 / (qBase * (1 - 2 * wBase)) * 2 ≤ 1` (even simpler: `u * T / H ≤ 1`!)
  have huT_le : u * polyT n u / polyH n u ≤ 1 := by
    have hG_bnd := dominant_term_bounds qBase_ge_four (by omega : n - 1 < n) (a := gExp n)
      hu_lo hu_hi (fun l hl => by rw [gExp_diff]; omega) (fun l hbl hlN => by omega)
    have hT_bnd := dominant_term_bounds qBase_ge_four (by omega : n - 2 < n - 1) (a := gTExp n)
      hu_lo hu_hi (fun l hl => by rw [gTExp_diff]; omega) (fun l hbl hlN => by omega)
    let Gstar : ℝ := coeffG n (n - 1) * u ^ (n - 1)
    let Tstar : ℝ := coeffT n (n - 2) * u ^ (n - 2)
    have hGstar_pos : 0 < Gstar := mul_pos (coeffG_pos n (n - 1)) (pow_pos hupos (n - 1))
    have hTstar_pos : 0 < Tstar := mul_pos (coeffT_pos n (n - 2)) (pow_pos hupos (n - 2))
    have hG_ge : Gstar ≤ polyG n u := by
      have h1 : 1 ≤ polyG n u / Gstar := hG_bnd.1
      rwa [one_le_div hGstar_pos] at h1
    have hT_le : polyT n u ≤ 2 * Tstar := by
      have h2 : polyT n u / Tstar ≤ 1 + 8 / qBase := hT_bnd.2
      rw [div_le_iff₀ hTstar_pos] at h2
      have h8q : (1 : ℝ) + 8 / qBase ≤ 2 := by norm_num [qBase]
      exact h2.trans (mul_le_mul_of_nonneg_right h8q hTstar_pos.le)
    have hT_eq : u * Tstar = qBase⁻¹ * (epsVal n * Gstar) := by
      simp only [Tstar, Gstar, coeffT, coeffG, epsVal]
      have hexp : gTExp n (n - 2) = -1 + (-(2 * (n : ℤ)) + gExp n (n - 1)) := by
        have h1 : gExp n (n - 1) - gExp n (n - 2) = 4 := by
          have hd := gExp_diff n (n - 2)
          have hsub : (n - 2) + 1 = n - 1 := by omega
          have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
          rw [hsub] at hd; linarith
        have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        simp only [gTExp]; linarith
      rw [hexp, zpow_add₀ qBase_pos.ne', zpow_add₀ qBase_pos.ne', zpow_neg_one]
      have hupow : u * u ^ (n - 2) = u ^ (n - 1) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
      calc u * (qBase⁻¹ * (qBase ^ (-(2 * (n : ℤ))) * qBase ^ gExp n (n - 1)) * u ^ (n - 2))
          = qBase⁻¹ * (qBase ^ (-(2 * (n : ℤ))) * (qBase ^ gExp n (n - 1) * (u * u ^ (n - 2)))) := by ring
        _ = _ := by rw [hupow]
    have hH_ge : epsVal n * Gstar ≤ polyH n u := by
      unfold polyH
      have h1 : epsVal n * Gstar ≤ epsVal n * polyG n u :=
        mul_le_mul_of_nonneg_left hG_ge (epsVal_pos n).le
      linarith [mul_pos (sub_pos.mpr hur) hT_pos]
    rw [div_le_iff₀ hH_pos]
    have h2q : (2 : ℝ) * qBase⁻¹ ≤ 1 := by norm_num [qBase]
    have hnum : u * polyT n u ≤ 2 * (u * Tstar) := by
      have h1 := mul_le_mul_of_nonneg_left hT_le hupos.le
      linarith
    rw [hT_eq] at hnum
    nlinarith [mul_pos (epsVal_pos n) hGstar_pos]
  have hH_lower : ((n - 2 : ℕ) : ℝ) - 2 ≤ dPolyH n u / polyH n u := by
    rw [abs_le] at hG_el hT_el
    have hG_ge : ((n - 2 : ℕ) : ℝ) - 1 ≤ dPolyG n u / polyG n u := by
      have : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hT_ge : ((n - 2 : ℕ) : ℝ) - 1 ≤ dPolyT n u / polyT n u := by linarith
    have h1 : (((n - 2 : ℕ) : ℝ) - 1) * polyH n u ≤
        epsVal n * dPolyG n u + (rVal n - u) * dPolyT n u := by
      unfold polyH
      have hG1 : (((n - 2 : ℕ) : ℝ) - 1) * polyG n u ≤ dPolyG n u :=
        (le_div_iff₀ hG_pos).mp hG_ge
      have hT1 : (((n - 2 : ℕ) : ℝ) - 1) * polyT n u ≤ dPolyT n u :=
        (le_div_iff₀ hT_pos).mp hT_ge
      nlinarith [epsVal_pos n, sub_pos.mpr hur]
    have h2 : u * polyT n u ≤ polyH n u := by simpa only [one_mul] using (div_le_iff₀ hH_pos).mp huT_le
    rw [le_div_iff₀ hH_pos]
    unfold dPolyH; linarith
  -- Meanwhile `-u / (1 - u) < -100`!
  have hbig_neg : (100 : ℝ) < u / (1 - u) := by
    have h1mu : 0 < 1 - u := by have := hu_mem.2; norm_num [wBase] at *; linarith
    rw [lt_div_iff₀ h1mu]
    have := hu_mem.1; norm_num [wBase] at *; linarith
  have hru_pos : 0 ≤ u / (rVal n - u) := (div_pos hupos (sub_pos.mpr hur)).le
  have h1u_pos : 0 ≤ u / (1 + u) := (div_pos hupos (by linarith)).le
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  rw [hcast1] at hG_upper
  rw [hcast2] at hH_lower
  unfold lambdaVal
  have hneg_div : -u / (rVal n - u) = -(u / (rVal n - u)) := neg_div _ _
  rw [hneg_div]
  have hlt0 : -(u / (rVal n - u)) - u / (1 - u) + dPolyP n u / polyP n u +
      dPolyG n u / polyG n u - 1 - u / (1 + u) - 2 * (dPolyH n u / polyH n u) < 0 := by
    linarith
  exact hlt0.ne

end Nondegeneracy

/-! ## Section 8: Main theorem — $2n - 1$ nondegenerate positive steady states for every $n \ge 1$ -/

/-- **General-$n$ $n$-site sequential distributive phosphorylation theorem (with nondegeneracy):**
For every `n ≥ 1`, there exist positive mass-action rate constants `κ` and `2 * n - 1` pairwise
distinct **nondegenerate** positive steady states of `nsiteNetwork n`, all lying in the same
stoichiometric compatibility class. -/
theorem nsite_exists_2n_sub_1_positiveSteadyStates (n : ℕ) (hn : 1 ≤ n) :
    ∃ (κ : (nsiteNetwork n).RateConstants)
      (X : Fin (2 * n - 1) → Concentration (NSiteSpecies n)),
      Function.Injective X ∧
      (∀ m, (X m).Positive) ∧
      (∀ m, (nsiteNetwork n).IsMassActionSteadyState κ (X m)) ∧
      (∀ m, (nsiteNetwork n).IsNondegenerateSteadyState κ (X m)) ∧
      (∀ m₁ m₂, X m₁ - X m₂ ∈ (nsiteNetwork n).stoichSubspace) := by
  by_cases hn1 : n = 1
  · subst hn1
    let κ : (nsiteNetwork 1).RateConstants :=
      ⟨fun (r : Fin 1 × Fin 6) => if r.2 = 0 ∨ r.2 = 3 then 2 else 1, fun (r : Fin 1 × Fin 6) => by
        split_ifs <;> norm_num⟩
    let X : Fin (2 * 1 - 1) → Concentration (NSiteSpecies 1) := fun _ _ => 1
    refine ⟨κ, X, fun i j _ => Fin.ext (by omega), fun _ _ => one_pos, fun _ => ?_, fun _ => ?_,
      fun _ _ => by simp [X]⟩
    · apply nsite_isSteadyState_of_step_eqs <;> intro i <;> simp [κ, X] <;> norm_num
    · intro v hv_stoich hJv
      obtain ⟨hvE, hvF, hvS⟩ := stoichSubspace_preserves_totals hv_stoich
      obtain ⟨hJX, hJY, hJI⟩ := jacobian_zero_implies_step_eqs κ (fun _ => 1) v hJv
      have hX0 := hJX 0
      have hY0 := hJY 0
      have hI0 := hJI 0
      simp only [κ] at hX0 hY0 hI0
      norm_num at hX0 hY0 hI0
      unfold totalE at hvE
      unfold totalF at hvF
      unfold totalS at hvS
      simp only [Fin.sum_univ_one] at hvE hvF hvS
      have hsum2 : (∑ k : Fin (1 + 1), v (.S k)) = v (.S 0) + v (.S 1) := Fin.sum_univ_two _
      rw [hsum2] at hvS
      have hvX0 : v (.X 0) = 0 := by linarith
      have hvY0 : v (.Y 0) = 0 := by linarith
      have hvE0 : v .E = 0 := by linarith
      have hvF0 : v .F = 0 := by linarith
      have hvS0 : v (.S 0) = 0 := by linarith
      have hvS1 : v (.S 1) = 0 := by linarith
      ext s
      cases s with
      | E => exact hvE0
      | F => exact hvF0
      | X i => fin_cases i; exact hvX0
      | Y i => fin_cases i; exact hvY0
      | S k => fin_cases k; exact hvS0; exact hvS1
  · have hn2 : 2 ≤ n := by omega
    have hex_u : ∀ m : Fin (2 * n - 1),
        ∃ u : ℝ, 0 < u ∧ u < rVal n ∧ polyU n u = 0 ∧ lambdaVal n u ≠ 0 ∧
          (if h : m.1 < 2 * (n - 1) then
            let c : ℤ := -4 * ((n : ℤ) - 1 - (m.1 / 2 : ℕ)) + (if m.1 % 2 = 1 then 1 else -1)
            (1 / 2 : ℝ) * qBase ^ c < u ∧ u < 2 * qBase ^ c
          else
            1 - 2 * wBase < u ∧ u < 1 - wBase / 2) := by
      intro m
      by_cases hm : m.1 < 2 * (n - 1)
      · have hi : m.1 / 2 < n - 1 := by omega
        obtain ⟨u, hu, hu0, hur, hzu⟩ := ordinary_bracket_root hn2 hi (decide (m.1 % 2 = 1))
        have hlam := ordinary_bracket_lambda_ne_zero hn2 hi (decide (m.1 % 2 = 1)) hu
        refine ⟨u, hu0, hur, hzu, hlam, ?_⟩
        simp only [hm, dite_true]
        simpa [Bool.decide_eq_true] using hu
      · obtain ⟨u, hu, hu0, hur, hzu⟩ := final_bracket_root hn2
        have hlam := final_bracket_lambda_ne_zero hn2 hu
        refine ⟨u, hu0, hur, hzu, hlam, ?_⟩
        simp only [hm, dite_false]
        exact hu
    choose u hu0 hur hzu hlam hbr using hex_u
    have hu_strict : StrictMono u := by
      intro m₁ m₂ hlt
      have h1 := hbr m₁
      have h2 := hbr m₂
      by_cases hm₂ : m₂.1 < 2 * (n - 1)
      · have hm₁ : m₁.1 < 2 * (n - 1) := lt_trans hlt hm₂
        simp only [hm₁, hm₂, dite_true] at h1 h2
        set c₁ : ℤ := -4 * ((n : ℤ) - 1 - (m₁.1 / 2 : ℕ)) + (if m₁.1 % 2 = 1 then 1 else -1)
        set c₂ : ℤ := -4 * ((n : ℤ) - 1 - (m₂.1 / 2 : ℕ)) + (if m₂.1 % 2 = 1 then 1 else -1)
        have hgap : c₁ + 2 ≤ c₂ := by
          simp only [c₁, c₂]
          have hm_lt : m₁.1 < m₂.1 := hlt
          split_ifs <;> omega
        have hsep : (2 : ℝ) * qBase ^ c₁ ≤ (1 / 2 : ℝ) * qBase ^ c₂ := by
          have hq2 : qBase ^ (c₁ + 2) ≤ qBase ^ c₂ :=
            zpow_le_zpow_right₀ (by norm_num [qBase]) hgap
          rw [zpow_add₀ qBase_pos.ne'] at hq2
          have hqsq : qBase ^ (2 : ℤ) = 65536 ^ 2 := by norm_num [qBase]
          rw [hqsq] at hq2
          nlinarith [zpow_pos qBase_pos c₁]
        linarith [h1.2, h2.1]
      · have hm₁ : m₁.1 < 2 * (n - 1) := by have := m₂.2; omega
        simp only [hm₁, hm₂, dite_true, dite_false] at h1 h2
        set c₁ : ℤ := -4 * ((n : ℤ) - 1 - (m₁.1 / 2 : ℕ)) + (if m₁.1 % 2 = 1 then 1 else -1)
        have hc₁_le : c₁ ≤ -3 := by
          simp only [c₁]; split_ifs <;> omega
        have h1_le : (2 : ℝ) * qBase ^ c₁ ≤ 2 * qBase ^ (-3 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num [qBase]) hc₁_le) (by norm_num)
        have hsep : (2 : ℝ) * qBase ^ (-3 : ℤ) < 1 - 2 * wBase := by
          norm_num [qBase, wBase]
        linarith [h1.2, h2.1]
    refine ⟨dyadicRates hn2, fun m => stateOfU n (u m), ?_, ?_, ?_, ?_, ?_⟩
    · intro m₁ m₂ heq
      dsimp only at heq
      have hrat : u m₁ = u m₂ := by
        rw [← stateOfU_ratio hn2 (hu0 m₁) (hur m₁), ← stateOfU_ratio hn2 (hu0 m₂) (hur m₂), heq]
      exact hu_strict.injective hrat
    · intro m; exact stateOfU_positive hn2 (hu0 m) (hur m)
    · intro m; exact stateOfU_isSteadyState hn2 (hu0 m) (hur m)
    · intro m; exact stateOfU_isNondegenerate hn2 (hu0 m) (hur m) (hzu m) (hlam m)
    · intro m₁ m₂
      obtain ⟨hE₁, hF₁, hS₁⟩ := stateOfU_totals hn2 (hu0 m₁) (hur m₁) (hzu m₁)
      obtain ⟨hE₂, hF₂, hS₂⟩ := stateOfU_totals hn2 (hu0 m₂) (hur m₂) (hzu m₂)
      exact sub_mem_stoichSubspace_of_same_totals (hE₁.trans hE₂.symm)
        (hF₁.trans hF₂.symm) (hS₁.trans hS₂.symm)

end NSitePhosphorylation
end Network
end CRNT
