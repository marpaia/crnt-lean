import CRNT.Computation.Semilinear
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Stable Predicate Decision, Presburger Closure, and CDS Multiplexing (Leaf C2)

This module implements the constructive half of Chen–Doty–Soloveichik
(*Deterministic function computation with chemical reaction networks*, Natural Computing 13, 2014,
§3):

1. **Dual-rail stable predicate decision** (`StablyDecides`): a CRN `N` with dual-rail output
   species `y₀, y₁` stably decides a predicate `P : α → Prop` when every reachable configuration
   can reach a configuration that is output-stable for both `y₀` and `y₁` and displays
   `(y₁ = 1, y₀ = 0)` if `P x` and `(y₁ = 0, y₀ = 1)` if `¬ P x`.
2. **Linear threshold predicates** (`thresholdCRN_stablyDecides`, CDS 2014 Lemma 3.1):
   every threshold predicate `∑ i, a i * x i < ∑ i, b i * x i + c` is stably decided by an
   explicit terminating vote-cancellation CRN.
3. **Modular congruence predicates** (`modPredCRN_stablyDecides`, CDS 2014 Lemma 3.2):
   every modular predicate `(∑ i, a i * x i) % m = r` (`0 < m`, `r < m`) is stably decided by
   an explicit terminating cyclic-counter CRN.
4. **Boolean closure** (`stablyDecides_not`, `stablyDecides_and`, `stablyDecides_or`,
   CDS 2014 Lemma 3.3): stably decidable predicates are closed under negation, conjunction, and
   disjunction, via dual-rail swapping and catalytic gate composition.
5. **Single-copy input fan-out & Presburger predicate completeness** (`StandardInit`,
   `IsStandardInit`, `fanoutCRN`, `fanoutCRN_stablyDecides`, `fanoutCRN_stablyComputes`,
   `PresburgerPred`, `presburgerPred_stablyDecides`):
   every quantifier-free Presburger predicate (arbitrary finite Boolean combination of linear
   threshold and modular predicates) is stably decided by an explicit CRN under a genuine
   single-copy standard input encoding (`IsStandardInit`), using fan-out reactions
   `X_i → X_{i,1} + X_{i,2}` for compositional gates.
-/

namespace CRNT
namespace Computation

open scoped BigOperators

/-! ## 1. Dual-rail stable predicate decision -/

/-- A network `N` **stably decides** a predicate `P : α → Prop` with input encoding `init` and
dual-rail output species `(y₀, y₁)` if from every reachable configuration one can reach a
configuration that is output-stable for both `y₀` and `y₁` and has `(c y₁ = 1, c y₀ = 0)` when
`P x` and `(c y₁ = 0, c y₀ = 1)` when `¬ P x`. -/
def StablyDecides {S : Type} [DecidableEq S] [Fintype S] {α : Type*}
    (N : Network S) (init : α → Config S) (y₀ y₁ : S) (P : α → Prop) : Prop :=
  ∀ x c, Reach N (init x) c →
    ∃ c', Reach N c c' ∧ OutputStable N y₀ c' ∧ OutputStable N y₁ c' ∧
      ((P x ∧ c' y₁ = 1 ∧ c' y₀ = 0) ∨ (¬ P x ∧ c' y₁ = 0 ∧ c' y₀ = 1))

/-- A terminating network with dual-rail outputs stably decides `P` whenever every terminal
reachable configuration displays the truth value of `P x`. -/
theorem stablyDecides_of_terminating {S : Type} [DecidableEq S] [Fintype S] {α : Type*}
    (N : Network S) (init : α → Config S) (y₀ y₁ : S) (P : α → Prop)
    (μ : Config S → ℕ) (hμ : ∀ c c', Step N c c' → μ c' < μ c)
    (hout : ∀ x c, Reach N (init x) c → Terminal N c →
      (P x ∧ c y₁ = 1 ∧ c y₀ = 0) ∨ (¬ P x ∧ c y₁ = 0 ∧ c y₀ = 1)) :
    StablyDecides N init y₀ y₁ P := by
  intro x c hc
  obtain ⟨c', hcc', hterm⟩ := exists_terminal_of_decreasing N μ hμ c
  exact ⟨c', hcc', outputStable_of_terminal hterm y₀, outputStable_of_terminal hterm y₁,
    hout x c' (hc.trans hcc') hterm⟩

/-- **Negation closure (`NOT`)**: swapping the dual-rail outputs `y₀` and `y₁` decides `¬ P`. -/
theorem stablyDecides_not {S : Type} [DecidableEq S] [Fintype S] {α : Type*}
    {N : Network S} {init : α → Config S} {y₀ y₁ : S} {P : α → Prop}
    (h : StablyDecides N init y₀ y₁ P) :
    StablyDecides N init y₁ y₀ (fun x => ¬ P x) := by
  intro x c hc
  obtain ⟨c', hcc', hs0, hs1, hval⟩ := h x c hc
  refine ⟨c', hcc', hs1, hs0, ?_⟩
  rcases hval with ⟨hP, h1, h0⟩ | ⟨hnP, h1, h0⟩
  · exact Or.inr ⟨not_not.mpr hP, h0, h1⟩
  · exact Or.inl ⟨hnP, h0, h1⟩

/-! ## 2. Linear threshold predicates (CDS 2014, Lemma 3.1) -/

/-- Species of the linear threshold CRN for `d` inputs:
`inp i` = input `X_i`, `v0` = FALSE vote, `v1` = TRUE vote, `l0` = FALSE leader, `l1` = TRUE leader. -/
inductive ThresholdSpecies (d : ℕ) where
  | inp (i : Fin d)
  | v0
  | v1
  | l0
  | l1
  deriving DecidableEq

instance (d : ℕ) : Fintype (ThresholdSpecies d) :=
  Fintype.ofEquiv (Fin d ⊕ Fin 4)
    { toFun := fun
        | Sum.inl i => ThresholdSpecies.inp i
        | Sum.inr 0 => ThresholdSpecies.v0
        | Sum.inr 1 => ThresholdSpecies.v1
        | Sum.inr 2 => ThresholdSpecies.l0
        | Sum.inr 3 => ThresholdSpecies.l1
      invFun := fun
        | ThresholdSpecies.inp i => Sum.inl i
        | ThresholdSpecies.v0 => Sum.inr 0
        | ThresholdSpecies.v1 => Sum.inr 1
        | ThresholdSpecies.l0 => Sum.inr 2
        | ThresholdSpecies.l1 => Sum.inr 3
      left_inv := by
        rintro (i | j)
        · rfl
        · fin_cases j <;> rfl
      right_inv := by rintro (i | _ | _ | _ | _) <;> rfl }

/-- Reactions of the linear threshold CRN:
- `convert i` : `X_i → (a i) V_0 + (b i) V_1`
- `cancel` : `V_0 + V_1 → ∅`
- `flipTo1` : `L_0 + V_1 → L_1`
- `flipTo0` : `L_1 + V_0 → L_0` -/
inductive ThresholdRxn (d : ℕ) where
  | convert (i : Fin d)
  | cancel
  | flipTo1
  | flipTo0
  deriving DecidableEq

instance (d : ℕ) : Fintype (ThresholdRxn d) :=
  Fintype.ofEquiv (Fin d ⊕ Fin 3)
    { toFun := fun
        | Sum.inl i => ThresholdRxn.convert i
        | Sum.inr 0 => ThresholdRxn.cancel
        | Sum.inr 1 => ThresholdRxn.flipTo1
        | Sum.inr 2 => ThresholdRxn.flipTo0
      invFun := fun
        | ThresholdRxn.convert i => Sum.inl i
        | ThresholdRxn.cancel => Sum.inr 0
        | ThresholdRxn.flipTo1 => Sum.inr 1
        | ThresholdRxn.flipTo0 => Sum.inr 2
      left_inv := by
        rintro (i | j)
        · rfl
        · fin_cases j <;> rfl
      right_inv := by rintro (i | _ | _ | _) <;> rfl }

/-- The linear threshold CRN deciding `∑ i, a i * x i < ∑ i, b i * x i + c₀`. -/
def thresholdCRN {d : ℕ} (a b : Fin d → ℕ) : Network (ThresholdSpecies d) where
  R := ThresholdRxn d
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ThresholdRxn.convert i =>
      { source := fun s => if s = ThresholdSpecies.inp i then 1 else 0
        target := fun s =>
          if s = ThresholdSpecies.v0 then a i
          else if s = ThresholdSpecies.v1 then b i
          else 0 }
    | ThresholdRxn.cancel =>
      { source := fun s =>
          if s = ThresholdSpecies.v0 ∨ s = ThresholdSpecies.v1 then 1 else 0
        target := fun _ => 0 }
    | ThresholdRxn.flipTo1 =>
      { source := fun s =>
          if s = ThresholdSpecies.l0 ∨ s = ThresholdSpecies.v1 then 1 else 0
        target := fun s => if s = ThresholdSpecies.l1 then 1 else 0 }
    | ThresholdRxn.flipTo0 =>
      { source := fun s =>
          if s = ThresholdSpecies.l1 ∨ s = ThresholdSpecies.v0 then 1 else 0
        target := fun s => if s = ThresholdSpecies.l0 then 1 else 0 }

/-- Initial configuration for `thresholdCRN`: `x i` copies of `X_i`, `c₀` copies of `V_1`,
and `1` copy of `L_0`. -/
def thresholdInit {d : ℕ} (c₀ : ℕ) (x : Fin d → ℕ) : Config (ThresholdSpecies d)
  | ThresholdSpecies.inp i => x i
  | ThresholdSpecies.v0 => 0
  | ThresholdSpecies.v1 => c₀
  | ThresholdSpecies.l0 => 1
  | ThresholdSpecies.l1 => 0

/-- Signed balance invariant of `thresholdCRN`:
`Δ(c) = (c V_1 + c L_1) - c V_0 + ∑ i, (b i - a i) * c X_i`. -/
def thresholdBalance {d : ℕ} (a b : Fin d → ℕ) (c : Config (ThresholdSpecies d)) : ℤ :=
  (c ThresholdSpecies.v1 : ℤ) + (c ThresholdSpecies.l1 : ℤ) - (c ThresholdSpecies.v0 : ℤ) +
    ∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * (c (ThresholdSpecies.inp i) : ℤ)

/-- Strictly decreasing termination potential for `thresholdCRN`. -/
def thresholdPotential {d : ℕ} (a b : Fin d → ℕ) (c : Config (ThresholdSpecies d)) : ℕ :=
  2 * (∑ i : Fin d, (a i + b i + 1) * c (ThresholdSpecies.inp i)) +
    c ThresholdSpecies.v0 + c ThresholdSpecies.v1

private theorem threshold_step_invariants {d : ℕ} (a b : Fin d → ℕ)
    {c c' : Config (ThresholdSpecies d)} (h : Step (thresholdCRN a b) c c') :
    thresholdBalance a b c' = thresholdBalance a b c ∧
    c' ThresholdSpecies.l0 + c' ThresholdSpecies.l1 = c ThresholdSpecies.l0 + c ThresholdSpecies.l1 ∧
    thresholdPotential a b c' < thresholdPotential a b c := by
  obtain ⟨r, happ, rfl⟩ := h
  cases r with
  | convert i =>
    have hxi : 1 ≤ c (ThresholdSpecies.inp i) := by
      simpa [thresholdCRN, Applicable] using happ (ThresholdSpecies.inp i)
    have hf_inp : ∀ j : Fin d, fire (thresholdCRN a b) (ThresholdRxn.convert i) c
        (ThresholdSpecies.inp j) = if j = i then c (ThresholdSpecies.inp i) - 1
          else c (ThresholdSpecies.inp j) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [fire, thresholdCRN]
      · simp [fire, thresholdCRN, hji]
    have hf_v0 : fire (thresholdCRN a b) (ThresholdRxn.convert i) c ThresholdSpecies.v0 =
        c ThresholdSpecies.v0 + a i := by simp [fire, thresholdCRN]
    have hf_v1 : fire (thresholdCRN a b) (ThresholdRxn.convert i) c ThresholdSpecies.v1 =
        c ThresholdSpecies.v1 + b i := by simp [fire, thresholdCRN]
    have hf_l0 : fire (thresholdCRN a b) (ThresholdRxn.convert i) c ThresholdSpecies.l0 =
        c ThresholdSpecies.l0 := by simp [fire, thresholdCRN]
    have hf_l1 : fire (thresholdCRN a b) (ThresholdRxn.convert i) c ThresholdSpecies.l1 =
        c ThresholdSpecies.l1 := by simp [fire, thresholdCRN]
    refine ⟨?_, ?_, ?_⟩
    · unfold thresholdBalance
      rw [hf_v0, hf_v1, hf_l1]
      have hsum :
          ∑ j : Fin d, ((b j : ℤ) - (a j : ℤ)) *
            (fire (thresholdCRN a b) (ThresholdRxn.convert i) c (ThresholdSpecies.inp j) : ℤ) =
          (∑ j : Fin d, ((b j : ℤ) - (a j : ℤ)) * (c (ThresholdSpecies.inp j) : ℤ)) -
            ((b i : ℤ) - (a i : ℤ)) := by
        have h1 : ∀ j : Fin d,
            ((b j : ℤ) - (a j : ℤ)) *
              (fire (thresholdCRN a b) (ThresholdRxn.convert i) c (ThresholdSpecies.inp j) : ℤ) =
            ((b j : ℤ) - (a j : ℤ)) * (c (ThresholdSpecies.inp j) : ℤ) -
              if j = i then ((b i : ℤ) - (a i : ℤ)) else 0 := by
          intro j
          rw [hf_inp j]
          by_cases hji : j = i
          · subst hji
            have hcast : ((c (ThresholdSpecies.inp j) - 1 : ℕ) : ℤ) =
                (c (ThresholdSpecies.inp j) : ℤ) - 1 := Int.ofNat_sub hxi
            simp [hcast]; ring
          · simp [hji]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum]; push_cast; ring
    · rw [hf_l0, hf_l1]
    · unfold thresholdPotential
      rw [hf_v0, hf_v1]
      have hsum :
          (∑ j : Fin d, (a j + b j + 1) *
            fire (thresholdCRN a b) (ThresholdRxn.convert i) c (ThresholdSpecies.inp j)) +
            (a i + b i + 1) =
          ∑ j : Fin d, (a j + b j + 1) * c (ThresholdSpecies.inp j) := by
        have h1 : ∀ j : Fin d,
            (a j + b j + 1) *
              fire (thresholdCRN a b) (ThresholdRxn.convert i) c (ThresholdSpecies.inp j) +
              (if j = i then a i + b i + 1 else 0) =
            (a j + b j + 1) * c (ThresholdSpecies.inp j) := by
          intro j
          rw [hf_inp j]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            rw [Nat.mul_sub_left_distrib, mul_one]
            exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hxi)
          · simp [hji]
        have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h1 j)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
        simpa using h2
      omega
  | cancel =>
    have hv0 : 1 ≤ c ThresholdSpecies.v0 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.v0
    have hv1 : 1 ≤ c ThresholdSpecies.v1 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.v1
    have hf_inp : ∀ j, fire (thresholdCRN a b) ThresholdRxn.cancel c (ThresholdSpecies.inp j) =
        c (ThresholdSpecies.inp j) := fun j => by simp [fire, thresholdCRN]
    have hf_v0 : fire (thresholdCRN a b) ThresholdRxn.cancel c ThresholdSpecies.v0 =
        c ThresholdSpecies.v0 - 1 := by simp [fire, thresholdCRN]
    have hf_v1 : fire (thresholdCRN a b) ThresholdRxn.cancel c ThresholdSpecies.v1 =
        c ThresholdSpecies.v1 - 1 := by simp [fire, thresholdCRN]
    have hf_l0 : fire (thresholdCRN a b) ThresholdRxn.cancel c ThresholdSpecies.l0 =
        c ThresholdSpecies.l0 := by simp [fire, thresholdCRN]
    have hf_l1 : fire (thresholdCRN a b) ThresholdRxn.cancel c ThresholdSpecies.l1 =
        c ThresholdSpecies.l1 := by simp [fire, thresholdCRN]
    refine ⟨?_, ?_, ?_⟩
    · unfold thresholdBalance
      simp_rw [hf_inp, hf_v0, hf_v1, hf_l1]
      omega
    · rw [hf_l0, hf_l1]
    · unfold thresholdPotential
      simp_rw [hf_inp, hf_v0, hf_v1]
      omega
  | flipTo1 =>
    have hl0 : 1 ≤ c ThresholdSpecies.l0 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.l0
    have hv1 : 1 ≤ c ThresholdSpecies.v1 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.v1
    have hf_inp : ∀ j, fire (thresholdCRN a b) ThresholdRxn.flipTo1 c (ThresholdSpecies.inp j) =
        c (ThresholdSpecies.inp j) := fun j => by simp [fire, thresholdCRN]
    have hf_v0 : fire (thresholdCRN a b) ThresholdRxn.flipTo1 c ThresholdSpecies.v0 =
        c ThresholdSpecies.v0 := by simp [fire, thresholdCRN]
    have hf_v1 : fire (thresholdCRN a b) ThresholdRxn.flipTo1 c ThresholdSpecies.v1 =
        c ThresholdSpecies.v1 - 1 := by simp [fire, thresholdCRN]
    have hf_l0 : fire (thresholdCRN a b) ThresholdRxn.flipTo1 c ThresholdSpecies.l0 =
        c ThresholdSpecies.l0 - 1 := by simp [fire, thresholdCRN]
    have hf_l1 : fire (thresholdCRN a b) ThresholdRxn.flipTo1 c ThresholdSpecies.l1 =
        c ThresholdSpecies.l1 + 1 := by simp [fire, thresholdCRN]
    refine ⟨?_, ?_, ?_⟩
    · unfold thresholdBalance
      simp_rw [hf_inp, hf_v0, hf_v1, hf_l1]
      omega
    · rw [hf_l0, hf_l1]; omega
    · unfold thresholdPotential
      simp_rw [hf_inp, hf_v0, hf_v1]
      omega
  | flipTo0 =>
    have hl1 : 1 ≤ c ThresholdSpecies.l1 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.l1
    have hv0 : 1 ≤ c ThresholdSpecies.v0 := by simpa [thresholdCRN, Applicable] using happ ThresholdSpecies.v0
    have hf_inp : ∀ j, fire (thresholdCRN a b) ThresholdRxn.flipTo0 c (ThresholdSpecies.inp j) =
        c (ThresholdSpecies.inp j) := fun j => by simp [fire, thresholdCRN]
    have hf_v0 : fire (thresholdCRN a b) ThresholdRxn.flipTo0 c ThresholdSpecies.v0 =
        c ThresholdSpecies.v0 - 1 := by simp [fire, thresholdCRN]
    have hf_v1 : fire (thresholdCRN a b) ThresholdRxn.flipTo0 c ThresholdSpecies.v1 =
        c ThresholdSpecies.v1 := by simp [fire, thresholdCRN]
    have hf_l0 : fire (thresholdCRN a b) ThresholdRxn.flipTo0 c ThresholdSpecies.l0 =
        c ThresholdSpecies.l0 + 1 := by simp [fire, thresholdCRN]
    have hf_l1 : fire (thresholdCRN a b) ThresholdRxn.flipTo0 c ThresholdSpecies.l1 =
        c ThresholdSpecies.l1 - 1 := by simp [fire, thresholdCRN]
    refine ⟨?_, ?_, ?_⟩
    · unfold thresholdBalance
      simp_rw [hf_inp, hf_v0, hf_v1, hf_l1]
      omega
    · rw [hf_l0, hf_l1]; omega
    · unfold thresholdPotential
      simp_rw [hf_inp, hf_v0, hf_v1]
      omega

/-- **Chen–Doty–Soloveichik Lemma 3.1**: every linear threshold predicate
`∑ i, a i * x i < ∑ i, b i * x i + c₀` is stably decided by `thresholdCRN a b`. -/
theorem thresholdCRN_stablyDecides {d : ℕ} (a b : Fin d → ℕ) (c₀ : ℕ) :
    StablyDecides (thresholdCRN a b) (thresholdInit c₀)
      ThresholdSpecies.l0 ThresholdSpecies.l1
      (fun x : Fin d → ℕ => ∑ i, a i * x i < ∑ i, b i * x i + c₀) := by
  refine stablyDecides_of_terminating (thresholdCRN a b) (thresholdInit c₀)
    ThresholdSpecies.l0 ThresholdSpecies.l1 _ (thresholdPotential a b)
    (fun _ _ h => (threshold_step_invariants a b h).2.2) ?_
  intro x c hreach hterm
  have hinv' : thresholdBalance a b c = thresholdBalance a b (thresholdInit c₀ x) ∧
      c ThresholdSpecies.l0 + c ThresholdSpecies.l1 = 1 := by
    clear hterm
    induction hreach with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hstep ih =>
      have hi := threshold_step_invariants a b hstep
      exact ⟨hi.1.trans ih.1, hi.2.1.trans ih.2⟩
  -- At a terminal configuration, all inputs are 0.
  have hxi_zero : ∀ i : Fin d, c (ThresholdSpecies.inp i) = 0 := by
    intro i
    by_contra hne
    have h1 : 1 ≤ c (ThresholdSpecies.inp i) := Nat.pos_of_ne_zero hne
    apply hterm (ThresholdRxn.convert i)
    intro s
    by_cases hs : s = ThresholdSpecies.inp i
    · subst hs; simpa [thresholdCRN] using h1
    · simp [thresholdCRN, hs]
  have hbal_init : thresholdBalance a b (thresholdInit c₀ x) =
      (∑ i : Fin d, (b i : ℤ) * (x i : ℤ)) + (c₀ : ℤ) -
      (∑ i : Fin d, (a i : ℤ) * (x i : ℤ)) := by
    unfold thresholdBalance thresholdInit
    have hsum : ∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * (x i : ℤ) =
        (∑ i : Fin d, (b i : ℤ) * (x i : ℤ)) - (∑ i : Fin d, (a i : ℤ) * (x i : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Nat.cast_zero, add_zero, sub_zero]
    rw [hsum]; ring
  have hbal_c : thresholdBalance a b c =
      (c ThresholdSpecies.v1 : ℤ) + (c ThresholdSpecies.l1 : ℤ) - (c ThresholdSpecies.v0 : ℤ) := by
    unfold thresholdBalance
    simp [hxi_zero]
  have hlt_iff : (∑ i, a i * x i < ∑ i, b i * x i + c₀) ↔
      0 < thresholdBalance a b (thresholdInit c₀ x) := by
    rw [hbal_init]
    have ha : ((∑ i, a i * x i : ℕ) : ℤ) = ∑ i : Fin d, (a i : ℤ) * (x i : ℤ) := by push_cast; rfl
    have hb : ((∑ i, b i * x i + c₀ : ℕ) : ℤ) =
        (∑ i : Fin d, (b i : ℤ) * (x i : ℤ)) + (c₀ : ℤ) := by push_cast; rfl
    omega
  have hl_sum := hinv'.2
  by_cases hl1 : c ThresholdSpecies.l1 = 1
  · have hl0 : c ThresholdSpecies.l0 = 0 := by omega
    have hv0 : c ThresholdSpecies.v0 = 0 := by
      by_contra hne
      apply hterm ThresholdRxn.flipTo0
      intro s
      cases s <;> simp [thresholdCRN] <;> omega
    have hpos : 0 < thresholdBalance a b (thresholdInit c₀ x) := by
      rw [← hinv'.1, hbal_c, hl1, hv0]; omega
    exact Or.inl ⟨hlt_iff.mpr hpos, hl1, hl0⟩
  · have hl1_0 : c ThresholdSpecies.l1 = 0 := by omega
    have hl0 : c ThresholdSpecies.l0 = 1 := by omega
    have hv1 : c ThresholdSpecies.v1 = 0 := by
      by_contra hne
      apply hterm ThresholdRxn.flipTo1
      intro s
      cases s <;> simp [thresholdCRN] <;> omega
    have hnonpos : thresholdBalance a b (thresholdInit c₀ x) ≤ 0 := by
      rw [← hinv'.1, hbal_c, hl1_0, hv1]; omega
    exact Or.inr ⟨fun h => by linarith [hlt_iff.mp h], hl1_0, hl0⟩

/-! ## 3. Modular congruence predicates (CDS 2014, Lemma 3.2) -/

/-- Species of the terminating dual-rail modular congruence CRN for `d` inputs and modulus `m > 0`:
`inp i` = input `X_i`, `tok` = counter token `T`, `state j` = leader in residue `j : Fin m`,
and `l0, l1` = synchronized dual-rail output leaders (`l1 = 1 ↔ state r = 1`). -/
inductive ModDualSpecies (d m : ℕ) where
  | inp (i : Fin d)
  | tok
  | state (j : Fin m)
  | l0
  | l1
  deriving DecidableEq

instance (d m : ℕ) : Fintype (ModDualSpecies d m) :=
  Fintype.ofEquiv ((Fin d ⊕ Fin 3) ⊕ Fin m)
    { toFun := fun
        | Sum.inl (Sum.inl i) => ModDualSpecies.inp i
        | Sum.inl (Sum.inr 0) => ModDualSpecies.tok
        | Sum.inl (Sum.inr 1) => ModDualSpecies.l0
        | Sum.inl (Sum.inr 2) => ModDualSpecies.l1
        | Sum.inr j => ModDualSpecies.state j
      invFun := fun
        | ModDualSpecies.inp i => Sum.inl (Sum.inl i)
        | ModDualSpecies.tok => Sum.inl (Sum.inr 0)
        | ModDualSpecies.l0 => Sum.inl (Sum.inr 1)
        | ModDualSpecies.l1 => Sum.inl (Sum.inr 2)
        | ModDualSpecies.state j => Sum.inr j
      left_inv := by
        rintro ((i | k) | j)
        · rfl
        · fin_cases k <;> rfl
        · rfl
      right_inv := by rintro (i | _ | j | _ | _) <;> rfl }

inductive ModDualRxn (d m : ℕ) where
  | convert (i : Fin d)
  | advance (j : Fin m) (cur : Bool)
  deriving DecidableEq

instance (d m : ℕ) : Fintype (ModDualRxn d m) :=
  Fintype.ofEquiv (Fin d ⊕ (Fin m × Bool))
    { toFun := fun
        | Sum.inl i => ModDualRxn.convert i
        | Sum.inr (j, b) => ModDualRxn.advance j b
      invFun := fun
        | ModDualRxn.convert i => Sum.inl i
        | ModDualRxn.advance j b => Sum.inr (j, b)
      left_inv := by rintro (i | ⟨j, b⟩) <;> rfl
      right_inv := by rintro (i | ⟨j, b⟩) <;> rfl }

/-- Next residue modulo `m` (for `0 < m`). -/
def nextMod {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩

/-- The terminating dual-rail modular congruence CRN deciding `(∑ i, a i * x i) % m = r`. -/
def modPredCRN {d m : ℕ} (hm : 0 < m) (a : Fin d → ℕ) (r : Fin m) :
    Network (ModDualSpecies d m) where
  R := ModDualRxn d m
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | ModDualRxn.convert i =>
      { source := fun s => if s = ModDualSpecies.inp i then 1 else 0
        target := fun s => if s = ModDualSpecies.tok then a i else 0 }
    | ModDualRxn.advance j cur =>
      let j' := nextMod hm j
      let curL := if cur then ModDualSpecies.l1 else ModDualSpecies.l0
      let nextL := if j' = r then ModDualSpecies.l1 else ModDualSpecies.l0
      { source := fun s =>
          if s = ModDualSpecies.state j ∨ s = ModDualSpecies.tok ∨ s = curL then 1 else 0
        target := fun s =>
          if s = ModDualSpecies.state j' ∨ s = nextL then 1 else 0 }

/-- Initial configuration for `modPredCRN`: `x i` copies of `X_i`, `1` copy of `state 0`,
and `1` copy of `l1` if `r = 0` else `l0`. -/
def modPredInit {d m : ℕ} (hm : 0 < m) (r : Fin m) (x : Fin d → ℕ) :
    Config (ModDualSpecies d m)
  | ModDualSpecies.inp i => x i
  | ModDualSpecies.tok => 0
  | ModDualSpecies.state j => if j = ⟨0, hm⟩ then 1 else 0
  | ModDualSpecies.l0 => if (⟨0, hm⟩ : Fin m) = r then 0 else 1
  | ModDualSpecies.l1 => if (⟨0, hm⟩ : Fin m) = r then 1 else 0

/-- Potential for `modPredCRN`: strictly decreases at every step. -/
def modPredPotential {d m : ℕ} (a : Fin d → ℕ) (c : Config (ModDualSpecies d m)) : ℕ :=
  2 * (∑ i : Fin d, (a i + 1) * c (ModDualSpecies.inp i)) + c ModDualSpecies.tok

/-- State invariant of `modPredCRN`: there is a unique residue `j : Fin m` with `state j = 1`
(all others `0`), `l1 = 1` iff `j = r` (and `l0 + l1 = 1`), and
`(j.val + c tok + ∑ i, a i * c (inp i)) % m = target`. -/
def ModPredInv {d m : ℕ} (a : Fin d → ℕ) (r : Fin m) (target : ℕ)
    (c : Config (ModDualSpecies d m)) : Prop :=
  ∃ j : Fin m,
    (∀ k : Fin m, c (ModDualSpecies.state k) = if k = j then 1 else 0) ∧
    c ModDualSpecies.l1 = (if j = r then 1 else 0) ∧
    c ModDualSpecies.l0 = (if j = r then 0 else 1) ∧
    (j.val + c ModDualSpecies.tok + ∑ i : Fin d, a i * c (ModDualSpecies.inp i)) % m = target

private theorem modPred_step_invariants {d m : ℕ} (hm : 0 < m) (a : Fin d → ℕ) (r : Fin m)
    {target : ℕ} {c c' : Config (ModDualSpecies d m)}
    (hinv : ModPredInv a r target c) (h : Step (modPredCRN hm a r) c c') :
    ModPredInv a r target c' ∧ modPredPotential a c' < modPredPotential a c := by
  obtain ⟨j, hst, hl1, hl0, hmod⟩ := hinv
  obtain ⟨rxn, happ, rfl⟩ := h
  cases rxn with
  | convert i =>
    have hxi : 1 ≤ c (ModDualSpecies.inp i) := by
      simpa [modPredCRN, Applicable] using happ (ModDualSpecies.inp i)
    have hf_inp : ∀ k : Fin d, fire (modPredCRN hm a r) (ModDualRxn.convert i) c
        (ModDualSpecies.inp k) = if k = i then c (ModDualSpecies.inp i) - 1
          else c (ModDualSpecies.inp k) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [fire, modPredCRN]
      · simp [fire, modPredCRN, hki]
    have hf_tok : fire (modPredCRN hm a r) (ModDualRxn.convert i) c ModDualSpecies.tok =
        c ModDualSpecies.tok + a i := by simp [fire, modPredCRN]
    have hf_st : ∀ k : Fin m, fire (modPredCRN hm a r) (ModDualRxn.convert i) c
        (ModDualSpecies.state k) = c (ModDualSpecies.state k) := fun k => by simp [fire, modPredCRN]
    have hf_l0 : fire (modPredCRN hm a r) (ModDualRxn.convert i) c ModDualSpecies.l0 =
        c ModDualSpecies.l0 := by simp [fire, modPredCRN]
    have hf_l1 : fire (modPredCRN hm a r) (ModDualRxn.convert i) c ModDualSpecies.l1 =
        c ModDualSpecies.l1 := by simp [fire, modPredCRN]
    have hsum_a :
        (∑ k : Fin d, a k *
          fire (modPredCRN hm a r) (ModDualRxn.convert i) c (ModDualSpecies.inp k)) + a i =
        ∑ k : Fin d, a k * c (ModDualSpecies.inp k) := by
      have h1 : ∀ k : Fin d,
          a k * fire (modPredCRN hm a r) (ModDualRxn.convert i) c (ModDualSpecies.inp k) +
            (if k = i then a i else 0) = a k * c (ModDualSpecies.inp k) := by
        intro k; rw [hf_inp k]
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          rw [Nat.mul_sub_left_distrib, mul_one]
          exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hxi)
        · simp [hki]
      have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h1 k)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
      simpa using h2
    refine ⟨⟨j, fun k => by rw [hf_st, hst], by rw [hf_l1, hl1], by rw [hf_l0, hl0], ?_⟩, ?_⟩
    · rw [hf_tok]
      have heq : j.val + (c ModDualSpecies.tok + a i) +
          ∑ k : Fin d, a k * fire (modPredCRN hm a r) (ModDualRxn.convert i) c (ModDualSpecies.inp k) =
          j.val + c ModDualSpecies.tok + ∑ k : Fin d, a k * c (ModDualSpecies.inp k) := by omega
      rw [heq, hmod]
    · unfold modPredPotential
      rw [hf_tok]
      have hsum_p :
          (∑ k : Fin d, (a k + 1) *
            fire (modPredCRN hm a r) (ModDualRxn.convert i) c (ModDualSpecies.inp k)) + (a i + 1) =
          ∑ k : Fin d, (a k + 1) * c (ModDualSpecies.inp k) := by
        have h1 : ∀ k : Fin d,
            (a k + 1) * fire (modPredCRN hm a r) (ModDualRxn.convert i) c (ModDualSpecies.inp k) +
              (if k = i then a i + 1 else 0) = (a k + 1) * c (ModDualSpecies.inp k) := by
          intro k; rw [hf_inp k]
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte]
            rw [Nat.mul_sub_left_distrib, mul_one]
            exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hxi)
          · simp [hki]
        have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h1 k)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
        simpa using h2
      omega
  | advance j₀ cur =>
    have hst_j0 : 1 ≤ c (ModDualSpecies.state j₀) := by
      simpa [modPredCRN, Applicable] using happ (ModDualSpecies.state j₀)
    have htok : 1 ≤ c ModDualSpecies.tok := by
      simpa [modPredCRN, Applicable] using happ ModDualSpecies.tok
    have hj0_eq : j₀ = j := by
      by_contra hne
      simp [hst j₀, hne] at hst_j0
    subst j₀
    have hcur_eq : cur = decide (j = r) := by
      cases cur with
      | true =>
        have h1 : 1 ≤ c ModDualSpecies.l1 := by
          simpa [modPredCRN, Applicable] using happ ModDualSpecies.l1
        by_cases hjr : j = r
        · simp [hjr]
        · simp [hl1, hjr] at h1
      | false =>
        have h1 : 1 ≤ c ModDualSpecies.l0 := by
          simpa [modPredCRN, Applicable] using happ ModDualSpecies.l0
        by_cases hjr : j = r
        · simp [hl0, hjr] at h1
        · simp [hjr]
    let j' := nextMod hm j
    have hf_inp : ∀ k : Fin d, fire (modPredCRN hm a r) (ModDualRxn.advance j cur) c
        (ModDualSpecies.inp k) = c (ModDualSpecies.inp k) := fun k => by
      cases cur <;> by_cases hjr' : j' = r <;> simp [fire, modPredCRN, j', hjr']
    have hf_tok : fire (modPredCRN hm a r) (ModDualRxn.advance j cur) c ModDualSpecies.tok =
        c ModDualSpecies.tok - 1 := by
      cases cur <;> by_cases hjr' : j' = r <;> simp [fire, modPredCRN, j', hjr']
    have hf_st : ∀ k : Fin m, fire (modPredCRN hm a r) (ModDualRxn.advance j cur) c
        (ModDualSpecies.state k) = if k = j' then 1 else 0 := by
      intro k
      have hk := hst k
      dsimp only [fire, modPredCRN, j']
      rw [hk]
      by_cases hkj : k = j <;> by_cases hkj' : k = nextMod hm j <;>
        cases cur <;> by_cases hjr' : nextMod hm j = r <;>
        simp [hkj, hkj', hjr']
    have hf_l1 : fire (modPredCRN hm a r) (ModDualRxn.advance j cur) c ModDualSpecies.l1 =
        if j' = r then 1 else 0 := by
      subst hcur_eq
      dsimp only [j']
      by_cases hjr : j = r <;> by_cases hjr' : nextMod hm j = r <;>
        simp [hjr, hjr', fire, modPredCRN, hl1]
    have hf_l0 : fire (modPredCRN hm a r) (ModDualRxn.advance j cur) c ModDualSpecies.l0 =
        if j' = r then 0 else 1 := by
      subst hcur_eq
      dsimp only [j']
      by_cases hjr : j = r <;> by_cases hjr' : nextMod hm j = r <;>
        simp [hjr, hjr', fire, modPredCRN, hl0]
    refine ⟨⟨j', hf_st, hf_l1, hf_l0, ?_⟩, ?_⟩
    · simp_rw [hf_inp, hf_tok]
      have hval : j'.val = (j.val + 1) % m := rfl
      rw [hval, ← hmod]
      have hsub : (j.val + 1) + (c ModDualSpecies.tok - 1) = j.val + c ModDualSpecies.tok := by omega
      calc ((j.val + 1) % m + (c ModDualSpecies.tok - 1) +
              ∑ i : Fin d, a i * c (ModDualSpecies.inp i)) % m
          = (((j.val + 1) % m + ((c ModDualSpecies.tok - 1) +
              ∑ i : Fin d, a i * c (ModDualSpecies.inp i))) % m) := by ring_nf
        _ = ((j.val + 1) + ((c ModDualSpecies.tok - 1) +
              ∑ i : Fin d, a i * c (ModDualSpecies.inp i))) % m := by
            rw [Nat.mod_add_mod]
        _ = (j.val + c ModDualSpecies.tok + ∑ i : Fin d, a i * c (ModDualSpecies.inp i)) % m := by
            congr 1; omega
    · unfold modPredPotential
      simp_rw [hf_inp, hf_tok]
      omega

/-- **Chen–Doty–Soloveichik Lemma 3.2**: every modular congruence predicate
`(∑ i, a i * x i) % m = r` (`0 < m`) is stably decided by `modPredCRN hm a r`. -/
theorem modPredCRN_stablyDecides {d m : ℕ} (hm : 0 < m) (a : Fin d → ℕ) (r : Fin m) :
    StablyDecides (modPredCRN hm a r) (modPredInit hm r)
      ModDualSpecies.l0 ModDualSpecies.l1
      (fun x : Fin d → ℕ => (∑ i, a i * x i) % m = r.val) := by
  intro x c hreach
  have hinv_init : ModPredInv a r ((∑ i, a i * x i) % m) (modPredInit hm r x) := by
    refine ⟨⟨0, hm⟩, fun k => rfl, rfl, rfl, ?_⟩
    simp [modPredInit]
  have hinv_c : ModPredInv a r ((∑ i, a i * x i) % m) c := by
    induction hreach with
    | refl => exact hinv_init
    | tail _ hstep ih => exact (modPred_step_invariants hm a r ih hstep).1
  -- Descend by strong induction on `modPredPotential a c` to a terminal configuration.
  have hterm_reach : ∀ c₁, ModPredInv a r ((∑ i, a i * x i) % m) c₁ →
      ∃ c', Reach (modPredCRN hm a r) c₁ c' ∧ Terminal (modPredCRN hm a r) c' ∧
        ModPredInv a r ((∑ i, a i * x i) % m) c' := by
    intro c₁ hc₁
    induction hpot : modPredPotential a c₁ using Nat.strong_induction_on generalizing c₁ with
    | _ n ih =>
      by_cases ht : Terminal (modPredCRN hm a r) c₁
      · exact ⟨c₁, Relation.ReflTransGen.refl, ht, hc₁⟩
      · simp only [Terminal, not_forall, not_not] at ht
        obtain ⟨rxn, hr⟩ := ht
        have hstep : Step (modPredCRN hm a r) c₁ (fire (modPredCRN hm a r) rxn c₁) := ⟨rxn, hr, rfl⟩
        have ⟨hc₂, hlt⟩ := modPred_step_invariants hm a r hc₁ hstep
        obtain ⟨c', hreach', hterm', hinv'⟩ := ih _ (hpot ▸ hlt) _ hc₂ rfl
        exact ⟨c', Relation.ReflTransGen.head hstep hreach', hterm', hinv'⟩
  obtain ⟨c', hcc', hterm, ⟨j, hst, hl1, hl0, hmod⟩⟩ := hterm_reach c hinv_c
  refine ⟨c', hcc', outputStable_of_terminal hterm _, outputStable_of_terminal hterm _, ?_⟩
  have hxi_zero : ∀ i : Fin d, c' (ModDualSpecies.inp i) = 0 := by
    intro i
    by_contra hne
    have h1 : 1 ≤ c' (ModDualSpecies.inp i) := Nat.pos_of_ne_zero hne
    apply hterm (ModDualRxn.convert i)
    intro s
    by_cases hs : s = ModDualSpecies.inp i
    · subst hs; simpa [modPredCRN] using h1
    · simp [modPredCRN, hs]
  have htok_zero : c' ModDualSpecies.tok = 0 := by
    by_contra hne
    have h1 : 1 ≤ c' ModDualSpecies.tok := Nat.pos_of_ne_zero hne
    apply hterm (ModDualRxn.advance j (decide (j = r)))
    intro s
    by_cases hjr : j = r
    · cases s <;> simp [modPredCRN, hjr, hst, hl1, h1]
    · cases s <;> simp [modPredCRN, hjr, hst, hl0, h1]
  have hj_mod : j.val = (∑ i, a i * x i) % m := by
    have h1 : (j.val + c' ModDualSpecies.tok + ∑ i : Fin d, a i * c' (ModDualSpecies.inp i)) % m =
        j.val := by
      simp [hxi_zero, htok_zero, Nat.mod_eq_of_lt j.isLt]
    exact h1.symm.trans hmod
  by_cases hjr : j = r
  · refine Or.inl ⟨by show (∑ i, a i * x i) % m = r.val; rw [← hj_mod]; exact congrArg Fin.val hjr, ?_, ?_⟩
    · simp [hl1, hjr]
    · simp [hl0, hjr]
  · refine Or.inr ⟨fun heq => hjr (Fin.ext (by omega)), ?_, ?_⟩
    · simp [hl1, hjr]
    · simp [hl0, hjr]

/-! ## 4. Conjunction, disjunction, and Presburger predicate completeness (CDS 2014, Lemma 3.3) -/

/-- Species of the catalytic conjunction network `andCRN N₁ N₂`:
disjoint union of `S₁`, `S₂`, and dual-rail output `Bool` (`false` = `Y₀`, `true` = `Y₁`). -/
abbrev AndSpecies (S₁ S₂ : Type) := (S₁ ⊕ S₂) ⊕ Bool

/-- Reactions of `andCRN N₁ N₂`:
- reactions of `N₁` lifted to `S₁`,
- reactions of `N₂` lifted to `S₂`,
- `0` : `y₁₁ + y₂₁ + Y₀ → y₁₁ + y₂₁ + Y₁`,
- `1` : `y₁₀ + Y₁ → y₁₀ + Y₀`,
- `2` : `y₂₀ + Y₁ → y₂₀ + Y₀`. -/
def andCRN {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁] [DecidableEq S₂] [Fintype S₂]
    (N₁ : Network S₁) (N₂ : Network S₂) (y₁₀ y₁₁ : S₁) (y₂₀ y₂₁ : S₂) :
    Network (AndSpecies S₁ S₂) where
  R := (N₁.R ⊕ N₂.R) ⊕ Fin 3
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | Sum.inl (Sum.inl r₁) =>
      { source := fun
          | Sum.inl (Sum.inl s₁) => (N₁.reaction r₁).source s₁
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s₁) => (N₁.reaction r₁).target s₁
          | _ => 0 }
    | Sum.inl (Sum.inr r₂) =>
      { source := fun
          | Sum.inl (Sum.inr s₂) => (N₂.reaction r₂).source s₂
          | _ => 0
        target := fun
          | Sum.inl (Sum.inr s₂) => (N₂.reaction r₂).target s₂
          | _ => 0 }
    | Sum.inr 0 =>
      { source := fun
          | Sum.inl (Sum.inl s₁) => if s₁ = y₁₁ then 1 else 0
          | Sum.inl (Sum.inr s₂) => if s₂ = y₂₁ then 1 else 0
          | Sum.inr false => 1
          | Sum.inr true => 0
        target := fun
          | Sum.inl (Sum.inl s₁) => if s₁ = y₁₁ then 1 else 0
          | Sum.inl (Sum.inr s₂) => if s₂ = y₂₁ then 1 else 0
          | Sum.inr false => 0
          | Sum.inr true => 1 }
    | Sum.inr 1 =>
      { source := fun
          | Sum.inl (Sum.inl s₁) => if s₁ = y₁₀ then 1 else 0
          | Sum.inr true => 1
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s₁) => if s₁ = y₁₀ then 1 else 0
          | Sum.inr false => 1
          | _ => 0 }
    | Sum.inr 2 =>
      { source := fun
          | Sum.inl (Sum.inr s₂) => if s₂ = y₂₀ then 1 else 0
          | Sum.inr true => 1
          | _ => 0
        target := fun
          | Sum.inl (Sum.inr s₂) => if s₂ = y₂₀ then 1 else 0
          | Sum.inr false => 1
          | _ => 0 }

/-- Initial configuration of `andCRN`: `init₁ x` in `S₁`, `init₂ x` in `S₂`, `Y₀ = 1`, `Y₁ = 0`. -/
def andInit {S₁ S₂ : Type} {α : Type*} (init₁ : α → Config S₁) (init₂ : α → Config S₂)
    (x : α) : Config (AndSpecies S₁ S₂)
  | Sum.inl (Sum.inl s₁) => init₁ x s₁
  | Sum.inl (Sum.inr s₂) => init₂ x s₂
  | Sum.inr false => 1
  | Sum.inr true => 0

private def proj1 {S₁ S₂ : Type} (c : Config (AndSpecies S₁ S₂)) : Config S₁ :=
  fun s₁ => c (Sum.inl (Sum.inl s₁))

private def proj2 {S₁ S₂ : Type} (c : Config (AndSpecies S₁ S₂)) : Config S₂ :=
  fun s₂ => c (Sum.inl (Sum.inr s₂))

private theorem andCRN_proj_reach {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁]
    [DecidableEq S₂] [Fintype S₂]
    (N₁ : Network S₁) (N₂ : Network S₂) (y₁₀ y₁₁ : S₁) (y₂₀ y₂₁ : S₂)
    {c c' : Config (AndSpecies S₁ S₂)}
    (h : Reach (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) c c') :
    Reach N₁ (proj1 c) (proj1 c') ∧ Reach N₂ (proj2 c) (proj2 c') ∧
      c' (Sum.inr false) + c' (Sum.inr true) = c (Sum.inr false) + c (Sum.inr true) := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, rfl⟩
  | @tail b d _ hstep ih =>
    obtain ⟨r, happ, rfl⟩ := hstep
    rcases r with (r₁ | r₂) | k
    · have happ₁ : Applicable N₁ r₁ (proj1 b) := fun s₁ => happ (Sum.inl (Sum.inl s₁))
      have hp1 : proj1 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inl r₁)) b) =
          fire N₁ r₁ (proj1 b) := by funext s₁; simp [proj1, fire, andCRN]
      have hp2 : proj2 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inl r₁)) b) =
          proj2 b := by funext s₂; simp [proj2, fire, andCRN]
      refine ⟨ih.1.tail ⟨r₁, happ₁, hp1⟩, hp2 ▸ ih.2.1, ?_⟩
      simpa [fire, andCRN] using ih.2.2
    · have happ₂ : Applicable N₂ r₂ (proj2 b) := fun s₂ => happ (Sum.inl (Sum.inr s₂))
      have hp1 : proj1 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inr r₂)) b) =
          proj1 b := by funext s₁; simp [proj1, fire, andCRN]
      have hp2 : proj2 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inr r₂)) b) =
          fire N₂ r₂ (proj2 b) := by funext s₂; simp [proj2, fire, andCRN]
      refine ⟨hp1 ▸ ih.1, ih.2.1.tail ⟨r₂, happ₂, hp2⟩, ?_⟩
      simpa [fire, andCRN] using ih.2.2
    · fin_cases k
      · have hy1 : 1 ≤ b (Sum.inl (Sum.inl y₁₁)) := by simpa [andCRN] using happ (Sum.inl (Sum.inl y₁₁))
        have hy2 : 1 ≤ b (Sum.inl (Sum.inr y₂₁)) := by simpa [andCRN] using happ (Sum.inl (Sum.inr y₂₁))
        have hy0 : 1 ≤ b (Sum.inr false) := by simpa [andCRN] using happ (Sum.inr false)
        have hp1 : proj1 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 0) b) = proj1 b := by
          funext s₁; by_cases hs : s₁ = y₁₁
          · subst s₁; simp [proj1, fire, andCRN]; omega
          · simp [proj1, fire, andCRN, hs]
        have hp2 : proj2 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 0) b) = proj2 b := by
          funext s₂; by_cases hs : s₂ = y₂₁
          · subst s₂; simp [proj2, fire, andCRN]; omega
          · simp [proj2, fire, andCRN, hs]
        refine ⟨hp1 ▸ ih.1, hp2 ▸ ih.2.1, ?_⟩
        simp only [fire, andCRN]
        omega
      · have hy1 : 1 ≤ b (Sum.inl (Sum.inl y₁₀)) := by simpa [andCRN] using happ (Sum.inl (Sum.inl y₁₀))
        have hy0 : 1 ≤ b (Sum.inr true) := by simpa [andCRN] using happ (Sum.inr true)
        have hp1 : proj1 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 1) b) = proj1 b := by
          funext s₁; by_cases hs : s₁ = y₁₀
          · subst s₁; simp [proj1, fire, andCRN]; omega
          · simp [proj1, fire, andCRN, hs]
        have hp2 : proj2 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 1) b) = proj2 b := by
          funext s₂; simp [proj2, fire, andCRN]
        refine ⟨hp1 ▸ ih.1, hp2 ▸ ih.2.1, ?_⟩
        simp only [fire, andCRN]
        omega
      · have hy2 : 1 ≤ b (Sum.inl (Sum.inr y₂₀)) := by simpa [andCRN] using happ (Sum.inl (Sum.inr y₂₀))
        have hy0 : 1 ≤ b (Sum.inr true) := by simpa [andCRN] using happ (Sum.inr true)
        have hp1 : proj1 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 2) b) = proj1 b := by
          funext s₁; simp [proj1, fire, andCRN]
        have hp2 : proj2 (fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inr 2) b) = proj2 b := by
          funext s₂; by_cases hs : s₂ = y₂₀
          · subst s₂; simp [proj2, fire, andCRN]; omega
          · simp [proj2, fire, andCRN, hs]
        refine ⟨hp1 ▸ ih.1, hp2 ▸ ih.2.1, ?_⟩
        simp only [fire, andCRN]
        omega

private theorem andCRN_lift1 {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁]
    [DecidableEq S₂] [Fintype S₂]
    (N₁ : Network S₁) (N₂ : Network S₂) (y₁₀ y₁₁ : S₁) (y₂₀ y₂₁ : S₂)
    {c : Config (AndSpecies S₁ S₂)} {c₁' : Config S₁}
    (h : Reach N₁ (proj1 c) c₁') :
    ∃ c', Reach (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) c c' ∧
      proj1 c' = c₁' ∧ proj2 c' = proj2 c ∧
      c' (Sum.inr false) = c (Sum.inr false) ∧ c' (Sum.inr true) = c (Sum.inr true) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl, rfl, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c', hrc', hp1, hp2, hf, ht⟩ := ih
    obtain ⟨r₁, happ₁, rfl⟩ := hstep
    have happ : Applicable (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inl r₁)) c' := by
      rintro ((s₁ | s₂) | b)
      · simpa [andCRN, ← hp1, proj1] using happ₁ s₁
      · simp [andCRN]
      · simp [andCRN]
    refine ⟨fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inl r₁)) c',
      hrc'.tail ⟨Sum.inl (Sum.inl r₁), happ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · funext s₁; simp [proj1, fire, andCRN, ← hp1]
    · funext s₂; simpa [proj2, fire, andCRN] using congrFun hp2 s₂
    · simpa [fire, andCRN] using hf
    · simpa [fire, andCRN] using ht

private theorem andCRN_lift2 {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁]
    [DecidableEq S₂] [Fintype S₂]
    (N₁ : Network S₁) (N₂ : Network S₂) (y₁₀ y₁₁ : S₁) (y₂₀ y₂₁ : S₂)
    {c : Config (AndSpecies S₁ S₂)} {c₂' : Config S₂}
    (h : Reach N₂ (proj2 c) c₂') :
    ∃ c', Reach (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) c c' ∧
      proj1 c' = proj1 c ∧ proj2 c' = c₂' ∧
      c' (Sum.inr false) = c (Sum.inr false) ∧ c' (Sum.inr true) = c (Sum.inr true) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl, rfl, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c', hrc', hp1, hp2, hf, ht⟩ := ih
    obtain ⟨r₂, happ₂, rfl⟩ := hstep
    have happ : Applicable (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inr r₂)) c' := by
      rintro ((s₁ | s₂) | b)
      · simp [andCRN]
      · simpa [andCRN, ← hp2, proj2] using happ₂ s₂
      · simp [andCRN]
    refine ⟨fire (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (Sum.inl (Sum.inr r₂)) c',
      hrc'.tail ⟨Sum.inl (Sum.inr r₂), happ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · funext s₁; simpa [proj1, fire, andCRN] using congrFun hp1 s₁
    · funext s₂; simp [proj2, fire, andCRN, ← hp2]
    · simpa [fire, andCRN] using hf
    · simpa [fire, andCRN] using ht

/-- **Conjunction closure (`AND`, CDS 2014 Lemma 3.3)**: if `N₁` stably decides `P₁` and `N₂`
stably decides `P₂`, then `andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁` stably decides `P₁ ∧ P₂`. -/
theorem stablyDecides_and {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁]
    [DecidableEq S₂] [Fintype S₂] {α : Type*}
    {N₁ : Network S₁} {init₁ : α → Config S₁} {y₁₀ y₁₁ : S₁} {P₁ : α → Prop}
    {N₂ : Network S₂} {init₂ : α → Config S₂} {y₂₀ y₂₁ : S₂} {P₂ : α → Prop}
    (h₁ : StablyDecides N₁ init₁ y₁₀ y₁₁ P₁)
    (h₂ : StablyDecides N₂ init₂ y₂₀ y₂₁ P₂) :
    StablyDecides (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) (andInit init₁ init₂)
      (Sum.inr false) (Sum.inr true) (fun x => P₁ x ∧ P₂ x) := by
  let N := andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁
  intro x c hreach
  have ⟨hr1, hr2, hsum_c⟩ := andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hreach
  have hsum_init : andInit init₁ init₂ x (Sum.inr false) + andInit init₁ init₂ x (Sum.inr true) = 1 := rfl
  rw [hsum_init] at hsum_c
  -- Stabilize component 1, then component 2.
  obtain ⟨c₁', hc₁', hs10, hs11, hv1⟩ := h₁ x (proj1 c) hr1
  obtain ⟨c₁, hcc₁, hp1_1, hp2_1, hf1, ht1⟩ := andCRN_lift1 N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₁'
  obtain ⟨c₂', hc₂', hs20, hs21, hv2⟩ := h₂ x (proj2 c₁) (hp2_1 ▸ hr2)
  obtain ⟨c₂, hc₁c₂, hp1_2, hp2_2, hf2, ht2⟩ := andCRN_lift2 N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂'
  have hcc₂ : Reach N c c₂ := hcc₁.trans hc₁c₂
  have hsum_c₂ : c₂ (Sum.inr false) + c₂ (Sum.inr true) = 1 := by rw [hf2, ht2, hf1, ht1]; exact hsum_c
  have hp1_c₂ : proj1 c₂ = c₁' := hp1_2.trans hp1_1
  -- Helper: if both `c₁'` and `c₂'` are output-stable and a gate reaction cannot fire, `Y₀, Y₁` are constant.
  have hstable_of_no_flip : ∀ d, Reach N c₂ d →
      ((d (Sum.inr true) = 1 ∧ d (Sum.inr false) = 0 ∧ proj1 d y₁₀ = 0 ∧ proj2 d y₂₀ = 0) ∨
       (d (Sum.inr true) = 0 ∧ d (Sum.inr false) = 1 ∧ (proj1 d y₁₁ = 0 ∨ proj2 d y₂₁ = 0))) →
      OutputStable N (Sum.inr false) d ∧ OutputStable N (Sum.inr true) d := by
    intro d hcd hcond
    have hconst : ∀ d', Reach N d d' →
        d' (Sum.inr false) = d (Sum.inr false) ∧ d' (Sum.inr true) = d (Sum.inr true) := by
      intro d' hdd'
      induction hdd' with
      | refl => exact ⟨rfl, rfl⟩
      | @tail m d'' hdm hstep ih =>
        have ⟨hdm1, hdm2, _⟩ := andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ (hcd.trans hdm)
        have ⟨hcd1, hcd2, _⟩ := andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hcd
        obtain ⟨r, happ, rfl⟩ := hstep
        rcases r with (r₁ | r₂) | k
        · simpa [N, fire, andCRN] using ih
        · simpa [N, fire, andCRN] using ih
        · fin_cases k
          · -- `y₁₁ + y₂₁ + Y₀ → y₁₁ + y₂₁ + Y₁`
            have h0 : 1 ≤ m (Sum.inr false) := by simpa [N, andCRN] using happ (Sum.inr false)
            have hy11 : 1 ≤ m (Sum.inl (Sum.inl y₁₁)) := by simpa [N, andCRN] using happ (Sum.inl (Sum.inl y₁₁))
            have hy21 : 1 ≤ m (Sum.inl (Sum.inr y₂₁)) := by simpa [N, andCRN] using happ (Sum.inl (Sum.inr y₂₁))
            rcases hcond with ⟨_, hd0, _, _⟩ | ⟨_, _, hzero⟩
            · omega
            · rcases hzero with h11 | h21
              · have hm11 := hs11 _ (hp1_c₂ ▸ hdm1)
                have hd11 := hs11 _ (hp1_c₂ ▸ hcd1)
                change proj1 m y₁₁ ≥ 1 at hy11; omega
              · have hm21 := hs21 _ (hp2_2 ▸ hdm2)
                have hd21 := hs21 _ (hp2_2 ▸ hcd2)
                change proj2 m y₂₁ ≥ 1 at hy21; omega
          · -- `y₁₀ + Y₁ → y₁₀ + Y₀`
            have h1 : 1 ≤ m (Sum.inr true) := by simpa [N, andCRN] using happ (Sum.inr true)
            have hy10 : 1 ≤ m (Sum.inl (Sum.inl y₁₀)) := by simpa [N, andCRN] using happ (Sum.inl (Sum.inl y₁₀))
            rcases hcond with ⟨_, _, h10, _⟩ | ⟨hd1, _, _⟩
            · have hm10 := hs10 _ (hp1_c₂ ▸ hdm1)
              have hd10 := hs10 _ (hp1_c₂ ▸ hcd1)
              change proj1 m y₁₀ ≥ 1 at hy10; omega
            · omega
          · -- `y₂₀ + Y₁ → y₂₀ + Y₀`
            have h1 : 1 ≤ m (Sum.inr true) := by simpa [N, andCRN] using happ (Sum.inr true)
            have hy20 : 1 ≤ m (Sum.inl (Sum.inr y₂₀)) := by simpa [N, andCRN] using happ (Sum.inl (Sum.inr y₂₀))
            rcases hcond with ⟨_, _, _, h20⟩ | ⟨hd1, _, _⟩
            · have hm20 := hs20 _ (hp2_2 ▸ hdm2)
              have hd20 := hs20 _ (hp2_2 ▸ hcd2)
              change proj2 m y₂₀ ≥ 1 at hy20; omega
            · omega
    exact ⟨fun d' h => (hconst d' h).1, fun d' h => (hconst d' h).2⟩
  rcases hv1 with ⟨hP1, h11, h10⟩ | ⟨hnP1, h11, h10⟩ <;>
    rcases hv2 with ⟨hP2, h21, h20⟩ | ⟨hnP2, h21, h20⟩
  · -- Case `P₁ x ∧ P₂ x`
    by_cases ht : c₂ (Sum.inr true) = 1
    · have hf : c₂ (Sum.inr false) = 0 := by omega
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₂ Relation.ReflTransGen.refl
        (Or.inl ⟨ht, hf, by rw [hp1_c₂, h10], by rw [hp2_2, h20]⟩)
      exact ⟨c₂, hcc₂, hsf, hst, Or.inl ⟨⟨hP1, hP2⟩, ht, hf⟩⟩
    · have ht0 : c₂ (Sum.inr true) = 0 := by omega
      have hf1 : c₂ (Sum.inr false) = 1 := by omega
      have happ0 : Applicable N (Sum.inr 0) c₂ := by
        rintro ((s₁ | s₂) | b)
        · by_cases hs : s₁ = y₁₁
          · subst s₁; simp only [N, andCRN, ↓reduceIte]
            have : c₂ (Sum.inl (Sum.inl y₁₁)) = 1 := by simpa [proj1] using (congrFun hp1_c₂ y₁₁).trans h11
            omega
          · simp [N, andCRN, hs]
        · by_cases hs : s₂ = y₂₁
          · subst s₂; simp only [N, andCRN, ↓reduceIte]
            have : c₂ (Sum.inl (Sum.inr y₂₁)) = 1 := by simpa [proj2] using (congrFun hp2_2 y₂₁).trans h21
            omega
          · simp [N, andCRN, hs]
        · cases b <;> simp [N, andCRN, hf1]
      let c₃ := fire N (Sum.inr 0) c₂
      have hc₂c₃ : Reach N c₂ c₃ := Relation.ReflTransGen.single ⟨Sum.inr 0, happ0, rfl⟩
      have hc₃_t : c₃ (Sum.inr true) = 1 := by simp [c₃, N, fire, andCRN, ht0]
      have hc₃_f : c₃ (Sum.inr false) = 0 := by simp [c₃, N, fire, andCRN, hf1]
      have hc₃_10 : proj1 c₃ y₁₀ = 0 := by
        have hstep := (andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂c₃).1
        rw [hp1_c₂] at hstep
        rw [hs10 _ hstep, h10]
      have hc₃_20 : proj2 c₃ y₂₀ = 0 := by
        have hstep := (andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂c₃).2.1
        rw [hp2_2] at hstep
        rw [hs20 _ hstep, h20]
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₃ hc₂c₃ (Or.inl ⟨hc₃_t, hc₃_f, hc₃_10, hc₃_20⟩)
      exact ⟨c₃, hcc₂.trans hc₂c₃, hsf, hst, Or.inl ⟨⟨hP1, hP2⟩, hc₃_t, hc₃_f⟩⟩
  · -- Case `P₁ x ∧ ¬ P₂ x`
    by_cases hf : c₂ (Sum.inr false) = 1
    · have ht : c₂ (Sum.inr true) = 0 := by omega
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₂ Relation.ReflTransGen.refl
        (Or.inr ⟨ht, hf, Or.inr (by rw [hp2_2, h21])⟩)
      exact ⟨c₂, hcc₂, hsf, hst, Or.inr ⟨fun h => hnP2 h.2, ht, hf⟩⟩
    · have hf0 : c₂ (Sum.inr false) = 0 := by omega
      have ht1 : c₂ (Sum.inr true) = 1 := by omega
      have happ2 : Applicable N (Sum.inr 2) c₂ := by
        rintro ((s₁ | s₂) | b)
        · simp [N, andCRN]
        · by_cases hs : s₂ = y₂₀
          · subst s₂; simp only [N, andCRN, ↓reduceIte]
            have : c₂ (Sum.inl (Sum.inr y₂₀)) = 1 := by simpa [proj2] using (congrFun hp2_2 y₂₀).trans h20
            omega
          · simp [N, andCRN, hs]
        · cases b <;> simp [N, andCRN, ht1]
      let c₃ := fire N (Sum.inr 2) c₂
      have hc₂c₃ : Reach N c₂ c₃ := Relation.ReflTransGen.single ⟨Sum.inr 2, happ2, rfl⟩
      have hc₃_t : c₃ (Sum.inr true) = 0 := by simp [c₃, N, fire, andCRN, ht1]
      have hc₃_f : c₃ (Sum.inr false) = 1 := by simp [c₃, N, fire, andCRN, hf0]
      have hc₃_21 : proj2 c₃ y₂₁ = 0 := by
        have hstep := (andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂c₃).2.1
        rw [hp2_2] at hstep; rw [hs21 _ hstep, h21]
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₃ hc₂c₃ (Or.inr ⟨hc₃_t, hc₃_f, Or.inr hc₃_21⟩)
      exact ⟨c₃, hcc₂.trans hc₂c₃, hsf, hst, Or.inr ⟨fun h => hnP2 h.2, hc₃_t, hc₃_f⟩⟩
  · -- Case `¬ P₁ x ∧ P₂ x`
    by_cases hf : c₂ (Sum.inr false) = 1
    · have ht : c₂ (Sum.inr true) = 0 := by omega
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₂ Relation.ReflTransGen.refl
        (Or.inr ⟨ht, hf, Or.inl (by rw [hp1_c₂, h11])⟩)
      exact ⟨c₂, hcc₂, hsf, hst, Or.inr ⟨fun h => hnP1 h.1, ht, hf⟩⟩
    · have hf0 : c₂ (Sum.inr false) = 0 := by omega
      have ht1 : c₂ (Sum.inr true) = 1 := by omega
      have happ1 : Applicable N (Sum.inr 1) c₂ := by
        rintro ((s₁ | s₂) | b)
        · by_cases hs : s₁ = y₁₀
          · subst s₁; simp only [N, andCRN, ↓reduceIte]
            have : c₂ (Sum.inl (Sum.inl y₁₀)) = 1 := by simpa [proj1] using (congrFun hp1_c₂ y₁₀).trans h10
            omega
          · simp [N, andCRN, hs]
        · simp [N, andCRN]
        · cases b <;> simp [N, andCRN, ht1]
      let c₃ := fire N (Sum.inr 1) c₂
      have hc₂c₃ : Reach N c₂ c₃ := Relation.ReflTransGen.single ⟨Sum.inr 1, happ1, rfl⟩
      have hc₃_t : c₃ (Sum.inr true) = 0 := by simp [c₃, N, fire, andCRN, ht1]
      have hc₃_f : c₃ (Sum.inr false) = 1 := by simp [c₃, N, fire, andCRN, hf0]
      have hc₃_11 : proj1 c₃ y₁₁ = 0 := by
        have hstep := (andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂c₃).1
        rw [hp1_c₂] at hstep; rw [hs11 _ hstep, h11]
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₃ hc₂c₃ (Or.inr ⟨hc₃_t, hc₃_f, Or.inl hc₃_11⟩)
      exact ⟨c₃, hcc₂.trans hc₂c₃, hsf, hst, Or.inr ⟨fun h => hnP1 h.1, hc₃_t, hc₃_f⟩⟩
  · -- Case `¬ P₁ x ∧ ¬ P₂ x`
    by_cases hf : c₂ (Sum.inr false) = 1
    · have ht : c₂ (Sum.inr true) = 0 := by omega
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₂ Relation.ReflTransGen.refl
        (Or.inr ⟨ht, hf, Or.inl (by rw [hp1_c₂, h11])⟩)
      exact ⟨c₂, hcc₂, hsf, hst, Or.inr ⟨fun h => hnP1 h.1, ht, hf⟩⟩
    · have hf0 : c₂ (Sum.inr false) = 0 := by omega
      have ht1 : c₂ (Sum.inr true) = 1 := by omega
      have happ1 : Applicable N (Sum.inr 1) c₂ := by
        rintro ((s₁ | s₂) | b)
        · by_cases hs : s₁ = y₁₀
          · subst s₁; simp only [N, andCRN, ↓reduceIte]
            have : c₂ (Sum.inl (Sum.inl y₁₀)) = 1 := by simpa [proj1] using (congrFun hp1_c₂ y₁₀).trans h10
            omega
          · simp [N, andCRN, hs]
        · simp [N, andCRN]
        · cases b <;> simp [N, andCRN, ht1]
      let c₃ := fire N (Sum.inr 1) c₂
      have hc₂c₃ : Reach N c₂ c₃ := Relation.ReflTransGen.single ⟨Sum.inr 1, happ1, rfl⟩
      have hc₃_t : c₃ (Sum.inr true) = 0 := by simp [c₃, N, fire, andCRN, ht1]
      have hc₃_f : c₃ (Sum.inr false) = 1 := by simp [c₃, N, fire, andCRN, hf0]
      have hc₃_11 : proj1 c₃ y₁₁ = 0 := by
        have hstep := (andCRN_proj_reach N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁ hc₂c₃).1
        rw [hp1_c₂] at hstep; rw [hs11 _ hstep, h11]
      have ⟨hsf, hst⟩ := hstable_of_no_flip c₃ hc₂c₃ (Or.inr ⟨hc₃_t, hc₃_f, Or.inl hc₃_11⟩)
      exact ⟨c₃, hcc₂.trans hc₂c₃, hsf, hst, Or.inr ⟨fun h => hnP1 h.1, hc₃_t, hc₃_f⟩⟩

/-- **Disjunction closure (`OR`)** via De Morgan's law (`¬ (¬ P₁ ∧ ¬ P₂)`). -/
theorem stablyDecides_or {S₁ S₂ : Type} [DecidableEq S₁] [Fintype S₁]
    [DecidableEq S₂] [Fintype S₂] {α : Type*}
    {N₁ : Network S₁} {init₁ : α → Config S₁} {y₁₀ y₁₁ : S₁} {P₁ : α → Prop}
    {N₂ : Network S₂} {init₂ : α → Config S₂} {y₂₀ y₂₁ : S₂} {P₂ : α → Prop}
    (h₁ : StablyDecides N₁ init₁ y₁₀ y₁₁ P₁)
    (h₂ : StablyDecides N₂ init₂ y₂₀ y₂₁ P₂) :
    StablyDecides (andCRN N₁ N₂ y₁₁ y₁₀ y₂₁ y₂₀) (andInit init₁ init₂)
      (Sum.inr true) (Sum.inr false) (fun x => P₁ x ∨ P₂ x) := by
  have h := stablyDecides_not (stablyDecides_and (stablyDecides_not h₁) (stablyDecides_not h₂))
  intro x c hreach
  obtain ⟨c', hcc', hs0, hs1, hval⟩ := h x c hreach
  refine ⟨c', hcc', hs0, hs1, ?_⟩
  rcases hval with ⟨hP, h1, h0⟩ | ⟨hnP, h1, h0⟩
  · refine Or.inl ⟨?_, h1, h0⟩
    by_contra hnor
    push Not at hnor
    exact hP hnor
  · refine Or.inr ⟨?_, h1, h0⟩
    intro hor
    exact hnP (fun ⟨hn1, hn2⟩ => hor.elim hn1 hn2)

/-! ## 5. Standard single-copy input encoding and generic input fan-out -/

/-- A **standard single-copy CRN input encoding** on `d` inputs:
each input coordinate `x i` is placed into a designated input species `inp i`,
added to a fixed input-independent base configuration `base`. -/
def StandardInit {S : Type} [DecidableEq S] {d : ℕ}
    (inp : Fin d → S) (base : Config S) (x : Fin d → ℕ) : Config S :=
  fun s => base s + ∑ i : Fin d, if s = inp i then x i else 0

/-- An input encoding `init : (Fin d → ℕ) → Config S` is **standard** when it places each input
coordinate `x i` into a distinct dedicated input species `inp i` (with `base (inp i) = 0`) and
initializes all other species to fixed constants `base s` independent of `x`. -/
def IsStandardInit {S : Type} [DecidableEq S] {d : ℕ}
    (init : (Fin d → ℕ) → Config S) : Prop :=
  ∃ (inp : Fin d → S) (base : Config S),
    Function.Injective inp ∧ (∀ i, base (inp i) = 0) ∧ init = StandardInit inp base

/-- The **input fan-out wrapper** `fanoutCRN N target` on species `S ⊕ Fin d`:
adds `d` fresh input species `Sum.inr i` and `d` fan-out reactions `Sum.inr i → target i`
(consuming `1` copy of `Sum.inr i` and producing `target i s` copies of `Sum.inl s`). -/
def fanoutCRN {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S) : Network (S ⊕ Fin d) where
  R := N.R ⊕ Fin d
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | Sum.inl r =>
      { source := fun
          | Sum.inl s => (N.reaction r).source s
          | Sum.inr _ => 0
        target := fun
          | Sum.inl s => (N.reaction r).target s
          | Sum.inr _ => 0 }
    | Sum.inr i =>
      { source := fun
          | Sum.inl _ => 0
          | Sum.inr j => if j = i then 1 else 0
        target := fun
          | Sum.inl s => target i s
          | Sum.inr _ => 0 }

/-- Base configuration for `fanoutCRN`: `base s` on `Sum.inl s` and `0` on `Sum.inr i`. -/
def fanoutBase {S : Type} {d : ℕ} (base : Config S) : Config (S ⊕ Fin d)
  | Sum.inl s => base s
  | Sum.inr _ => 0

/-- Single-copy standard initial configuration for `fanoutCRN`. -/
def fanoutInit {S : Type} [DecidableEq S] {d : ℕ} (base : Config S) :
    (Fin d → ℕ) → Config (S ⊕ Fin d) :=
  StandardInit (S := S ⊕ Fin d) Sum.inr (fanoutBase base)

theorem fanoutInit_isStandard {S : Type} [DecidableEq S] {d : ℕ} (base : Config S) :
    IsStandardInit (fanoutInit (d := d) base) :=
  ⟨Sum.inr, fanoutBase base, Sum.inr_injective, fun _ => rfl, rfl⟩

private def fanoutShadow {S : Type} {d : ℕ} (target : Fin d → Complex S)
    (c : Config (S ⊕ Fin d)) : Config S :=
  fun s => c (Sum.inl s) + ∑ i : Fin d, c (Sum.inr i) * target i s

private theorem fanoutShadow_init {S : Type} [DecidableEq S] {d : ℕ}
    (target : Fin d → Complex S) (base : Config S) (x : Fin d → ℕ) :
    fanoutShadow target (fanoutInit base x) =
      fun s => base s + ∑ i : Fin d, x i * target i s := by
  funext s
  unfold fanoutShadow fanoutInit StandardInit fanoutBase
  simp

private theorem fanoutCRN_shadow_reach {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S)
    {c c' : Config (S ⊕ Fin d)} (h : Reach (fanoutCRN N target) c c') :
    Reach N (fanoutShadow target c) (fanoutShadow target c') ∧
      ∀ i : Fin d, c' (Sum.inr i) ≤ c (Sum.inr i) := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, fun _ => le_rfl⟩
  | @tail b e _ hstep ih =>
    obtain ⟨r, happ, rfl⟩ := hstep
    rcases r with rN | j
    · have happN : Applicable N rN (fanoutShadow target b) := fun s =>
        le_trans (happ (Sum.inl s)) (Nat.le_add_right _ _)
      have hsh : fanoutShadow target (fire (fanoutCRN N target) (Sum.inl rN) b) =
          fire N rN (fanoutShadow target b) := by
        funext s
        have hsrc : (N.reaction rN).source s ≤ b (Sum.inl s) := happ (Sum.inl s)
        unfold fanoutShadow fire fanoutCRN
        simp only [Nat.sub_zero, add_zero]
        omega
      refine ⟨ih.1.tail ⟨rN, happN, hsh⟩, fun i => ?_⟩
      simpa [fire, fanoutCRN] using ih.2 i
    · have hbj : 1 ≤ b (Sum.inr j) := by simpa [fanoutCRN] using happ (Sum.inr j)
      have hsh : fanoutShadow target (fire (fanoutCRN N target) (Sum.inr j) b) =
          fanoutShadow target b := by
        funext s
        unfold fanoutShadow fire fanoutCRN
        dsimp only
        have hsum :
            (∑ i : Fin d, (b (Sum.inr i) - (if i = j then 1 else 0) + 0) * target i s) +
              target j s =
            ∑ i : Fin d, b (Sum.inr i) * target i s := by
          have h1 : ∀ i : Fin d,
              (b (Sum.inr i) - (if i = j then 1 else 0) + 0) * target i s +
                (if i = j then target j s else 0) =
              b (Sum.inr i) * target i s := by
            intro i
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, add_zero]
              rw [Nat.sub_mul, one_mul]
              exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hbj)
            · simp [hij]
          have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
          simpa using h2
        omega
      refine ⟨hsh ▸ ih.1, fun i => ?_⟩
      have hle : fire (fanoutCRN N target) (Sum.inr j) b (Sum.inr i) ≤ b (Sum.inr i) := by
        unfold fire fanoutCRN
        dsimp only
        by_cases hij : i = j <;> simp [hij]
      exact hle.trans (ih.2 i)

private theorem fanoutCRN_drain {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S) (c : Config (S ⊕ Fin d)) :
    ∃ c₁, Reach (fanoutCRN N target) c c₁ ∧
      (∀ i : Fin d, c₁ (Sum.inr i) = 0) ∧
      (∀ s : S, c₁ (Sum.inl s) = fanoutShadow target c s) := by
  induction htot : (∑ i : Fin d, c (Sum.inr i)) generalizing c with
  | zero =>
    have hzero : ∀ i : Fin d, c (Sum.inr i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff.mp htot) i (Finset.mem_univ i)
    refine ⟨c, Relation.ReflTransGen.refl, hzero, fun s => ?_⟩
    simp [fanoutShadow, hzero]
  | succ n ih =>
    have hex : ∃ j : Fin d, 1 ≤ c (Sum.inr j) := by
      by_contra hno
      push Not at hno
      have hz : ∀ i : Fin d, c (Sum.inr i) = 0 := fun i => Nat.lt_one_iff.mp (hno i)
      simp [hz] at htot
    obtain ⟨j, hbj⟩ := hex
    have happ : Applicable (fanoutCRN N target) (Sum.inr j) c := by
      rintro (s | i)
      · simp [fanoutCRN]
      · by_cases hij : i = j
        · subst hij; simpa [fanoutCRN] using hbj
        · simp [fanoutCRN, hij]
    let c' := fire (fanoutCRN N target) (Sum.inr j) c
    have hstep : Step (fanoutCRN N target) c c' := ⟨Sum.inr j, happ, rfl⟩
    have htot' : ∑ i : Fin d, c' (Sum.inr i) = n := by
      have h1 : ∀ i : Fin d,
          c' (Sum.inr i) + (if i = j then 1 else 0) = c (Sum.inr i) := by
        intro i
        dsimp only [c', fire, fanoutCRN]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, add_zero]; omega
        · simp [hij]
      have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
      simp only [Finset.mem_univ, ↓reduceIte] at h2
      omega
    have hsh : fanoutShadow target c' = fanoutShadow target c := by
      funext s
      dsimp only [c', fanoutShadow, fire, fanoutCRN]
      have hsum :
          (∑ i : Fin d, (c (Sum.inr i) - (if i = j then 1 else 0) + 0) * target i s) +
            target j s =
          ∑ i : Fin d, c (Sum.inr i) * target i s := by
        have h1 : ∀ i : Fin d,
            (c (Sum.inr i) - (if i = j then 1 else 0) + 0) * target i s +
              (if i = j then target j s else 0) =
            c (Sum.inr i) * target i s := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, add_zero]
            rw [Nat.sub_mul, one_mul]
            exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hbj)
          · simp [hij]
        have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
        simpa using h2
      omega
    obtain ⟨c₁, hreach', hzero, hval⟩ := ih c' htot'
    exact ⟨c₁, Relation.ReflTransGen.head hstep hreach', hzero, fun s => by rw [hval s, hsh]⟩

private theorem fanoutCRN_lift {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S)
    {c : Config (S ⊕ Fin d)} {c' : Config S}
    (hzero : ∀ i : Fin d, c (Sum.inr i) = 0)
    (h : Reach N (fun s => c (Sum.inl s)) c') :
    ∃ e, Reach (fanoutCRN N target) c e ∧
      (∀ s : S, e (Sum.inl s) = c' s) ∧ (∀ i : Fin d, e (Sum.inr i) = 0) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, fun _ => rfl, hzero⟩
  | tail _ hstep ih =>
    obtain ⟨e, hce, he_l, he_r⟩ := ih
    obtain ⟨r, happ, rfl⟩ := hstep
    have happ' : Applicable (fanoutCRN N target) (Sum.inl r) e := by
      rintro (s | i)
      · simpa [fanoutCRN, he_l s] using happ s
      · simp [fanoutCRN]
    refine ⟨fire (fanoutCRN N target) (Sum.inl r) e,
      hce.tail ⟨Sum.inl r, happ', rfl⟩, fun s => ?_, fun i => ?_⟩
    · simp [fire, fanoutCRN, he_l s]
    · simpa [fire, fanoutCRN] using he_r i

private theorem fanoutCRN_outputStable {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S) (o : S)
    {c : Config (S ⊕ Fin d)}
    (hzero : ∀ i : Fin d, c (Sum.inr i) = 0)
    (hstab : OutputStable N o (fun s => c (Sum.inl s))) :
    OutputStable (fanoutCRN N target) (Sum.inl o) c := by
  intro e hce
  obtain ⟨hr, hle⟩ := fanoutCRN_shadow_reach N target hce
  have hez : ∀ i : Fin d, e (Sum.inr i) = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((hle i).trans_eq (hzero i))
  have hsh_c : fanoutShadow target c = fun s => c (Sum.inl s) := by
    funext s; simp [fanoutShadow, hzero]
  have hsh_e : fanoutShadow target e = fun s => e (Sum.inl s) := by
    funext s; simp [fanoutShadow, hez]
  rw [hsh_c, hsh_e] at hr
  exact hstab _ hr

/-- **Generic input fan-out theorem for stable predicate decision**:
if `N` stably decides `P` from `x ↦ base + ∑ i, x i • target i`, then `fanoutCRN N target`
stably decides `P` from the single-copy standard initial configuration `fanoutInit base`. -/
theorem fanoutCRN_stablyDecides {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S) (base : Config S)
    {y₀ y₁ : S} {P : (Fin d → ℕ) → Prop}
    (h : StablyDecides N (fun x s => base s + ∑ i : Fin d, x i * target i s) y₀ y₁ P) :
    StablyDecides (fanoutCRN N target) (fanoutInit base) (Sum.inl y₀) (Sum.inl y₁) P := by
  intro x c hreach
  obtain ⟨hr_sh, _⟩ := fanoutCRN_shadow_reach N target hreach
  rw [fanoutShadow_init] at hr_sh
  obtain ⟨c₁, hcc₁, hz₁, hval₁⟩ := fanoutCRN_drain N target c
  obtain ⟨c₂', hc₁c₂', hs0, hs1, hval⟩ := h x (fanoutShadow target c) hr_sh
  have heq_l : (fun s => c₁ (Sum.inl s)) = fanoutShadow target c := funext hval₁
  obtain ⟨c₂, hc₁c₂, hval₂, hz₂⟩ := fanoutCRN_lift N target hz₁ (heq_l.symm ▸ hc₁c₂')
  have heq₂ : (fun s => c₂ (Sum.inl s)) = c₂' := funext hval₂
  refine ⟨c₂, hcc₁.trans hc₁c₂,
    fanoutCRN_outputStable N target y₀ hz₂ (heq₂.symm ▸ hs0),
    fanoutCRN_outputStable N target y₁ hz₂ (heq₂.symm ▸ hs1), ?_⟩
  simpa [hval₂] using hval

/-- **Generic input fan-out theorem for stable function computation**:
if `N` stably computes `f` from `x ↦ base + ∑ i, x i • target i`, then `fanoutCRN N target`
stably computes `f` from the single-copy standard initial configuration `fanoutInit base`. -/
theorem fanoutCRN_stablyComputes {S : Type} [DecidableEq S] [Fintype S] {d : ℕ}
    (N : Network S) (target : Fin d → Complex S) (base : Config S)
    {o : S} {f : (Fin d → ℕ) → ℕ}
    (h : StablyComputes N (fun x s => base s + ∑ i : Fin d, x i * target i s) o f) :
    StablyComputes (fanoutCRN N target) (fanoutInit base) (Sum.inl o) f := by
  intro x c hreach
  obtain ⟨hr_sh, _⟩ := fanoutCRN_shadow_reach N target hreach
  rw [fanoutShadow_init] at hr_sh
  obtain ⟨c₁, hcc₁, hz₁, hval₁⟩ := fanoutCRN_drain N target c
  obtain ⟨c₂', hc₁c₂', hs, hval⟩ := h x (fanoutShadow target c) hr_sh
  have heq_l : (fun s => c₁ (Sum.inl s)) = fanoutShadow target c := funext hval₁
  obtain ⟨c₂, hc₁c₂, hval₂, hz₂⟩ := fanoutCRN_lift N target hz₁ (heq_l.symm ▸ hc₁c₂')
  have heq₂ : (fun s => c₂ (Sum.inl s)) = c₂' := funext hval₂
  exact ⟨c₂, hcc₁.trans hc₁c₂,
    fanoutCRN_outputStable N target o hz₂ (heq₂.symm ▸ hs),
    by rw [hval₂ o, hval]⟩

theorem thresholdInit_isStandard {d : ℕ} (c₀ : ℕ) :
    IsStandardInit (thresholdInit (d := d) c₀) := by
  let base : Config (ThresholdSpecies d) := fun
    | ThresholdSpecies.inp _ => 0
    | ThresholdSpecies.v0 => 0
    | ThresholdSpecies.v1 => c₀
    | ThresholdSpecies.l0 => 1
    | ThresholdSpecies.l1 => 0
  refine ⟨ThresholdSpecies.inp, base, fun _ _ h => ThresholdSpecies.inp.inj h, fun _ => rfl, ?_⟩
  funext x s
  cases s with
  | inp i => simp [thresholdInit, StandardInit, base]
  | v0 => simp [thresholdInit, StandardInit, base]
  | v1 => simp [thresholdInit, StandardInit, base]
  | l0 => simp [thresholdInit, StandardInit, base]
  | l1 => simp [thresholdInit, StandardInit, base]

theorem modPredInit_isStandard {d m : ℕ} (hm : 0 < m) (r : Fin m) :
    IsStandardInit (modPredInit (d := d) hm r) := by
  let base : Config (ModDualSpecies d m) := fun
    | ModDualSpecies.inp _ => 0
    | ModDualSpecies.tok => 0
    | ModDualSpecies.state j => if j = ⟨0, hm⟩ then 1 else 0
    | ModDualSpecies.l0 => if (⟨0, hm⟩ : Fin m) = r then 0 else 1
    | ModDualSpecies.l1 => if (⟨0, hm⟩ : Fin m) = r then 1 else 0
  refine ⟨ModDualSpecies.inp, base, fun _ _ h => ModDualSpecies.inp.inj h, fun _ => rfl, ?_⟩
  funext x s
  cases s with
  | inp i => simp [modPredInit, StandardInit, base]
  | tok => simp [modPredInit, StandardInit, base]
  | state j => simp [modPredInit, StandardInit, base]
  | l0 => simp [modPredInit, StandardInit, base]
  | l1 => simp [modPredInit, StandardInit, base]

/-- Syntax of **quantifier-free Presburger predicates** on `ℕ^d`:
arbitrary finite Boolean combinations of linear threshold predicates and modular congruences. -/
inductive PresburgerPred (d : ℕ) where
  | threshold (a b : Fin d → ℕ) (c₀ : ℕ)
  | modEq (m : ℕ) (hm : 0 < m) (a : Fin d → ℕ) (r : Fin m)
  | not (p : PresburgerPred d)
  | and (p q : PresburgerPred d)
  | or (p q : PresburgerPred d)

/-- Semantics of a `PresburgerPred d`. -/
def PresburgerPred.eval {d : ℕ} : PresburgerPred d → (Fin d → ℕ) → Prop
  | .threshold a b c₀ => fun x => ∑ i, a i * x i < ∑ i, b i * x i + c₀
  | .modEq m _ a r => fun x => (∑ i, a i * x i) % m = r.val
  | .not p => fun x => ¬ p.eval x
  | .and p q => fun x => p.eval x ∧ q.eval x
  | .or p q => fun x => p.eval x ∨ q.eval x

/-- **Chen–Doty–Soloveichik Presburger Predicate Theorem**:
every quantifier-free Presburger predicate on `ℕ^d` is stably decided by an explicit CRN
under a **standard single-copy input encoding** (`IsStandardInit`), using fan-out reactions
`X_i → X_{i,1} + X_{i,2}` at Boolean gates. -/
theorem presburgerPred_stablyDecides {d : ℕ} (φ : PresburgerPred d) :
    ∃ (S : Type) (_ : DecidableEq S) (_ : Fintype S) (N : Network S)
      (init : (Fin d → ℕ) → Config S) (y₀ y₁ : S),
      IsStandardInit init ∧ StablyDecides N init y₀ y₁ φ.eval := by
  induction φ with
  | threshold a b c₀ =>
    exact ⟨ThresholdSpecies d, inferInstance, inferInstance, thresholdCRN a b,
      thresholdInit c₀, ThresholdSpecies.l0, ThresholdSpecies.l1,
      thresholdInit_isStandard c₀, thresholdCRN_stablyDecides a b c₀⟩
  | modEq m hm a r =>
    exact ⟨ModDualSpecies d m, inferInstance, inferInstance, modPredCRN hm a r,
      modPredInit hm r, ModDualSpecies.l0, ModDualSpecies.l1,
      modPredInit_isStandard hm r, modPredCRN_stablyDecides hm a r⟩
  | not p ih =>
    obtain ⟨S, _, _, N, init, y₀, y₁, hstd, h⟩ := ih
    exact ⟨S, inferInstance, inferInstance, N, init, y₁, y₀, hstd, stablyDecides_not h⟩
  | and p q ihp ihq =>
    obtain ⟨S₁, _, _, N₁, init₁, y₁₀, y₁₁, ⟨inp₁, base₁, _, _, rfl⟩, h₁⟩ := ihp
    obtain ⟨S₂, _, _, N₂, init₂, y₂₀, y₂₁, ⟨inp₂, base₂, _, _, rfl⟩, h₂⟩ := ihq
    let target : Fin d → Complex (AndSpecies S₁ S₂) := fun i =>
      fun
        | Sum.inl (Sum.inl s₁) => if s₁ = inp₁ i then 1 else 0
        | Sum.inl (Sum.inr s₂) => if s₂ = inp₂ i then 1 else 0
        | Sum.inr _ => 0
    let base : Config (AndSpecies S₁ S₂) := fun
      | Sum.inl (Sum.inl s₁) => base₁ s₁
      | Sum.inl (Sum.inr s₂) => base₂ s₂
      | Sum.inr false => 1
      | Sum.inr true => 0
    have hinit_eq : (fun x s => base s + ∑ i : Fin d, x i * target i s) =
        andInit (StandardInit inp₁ base₁) (StandardInit inp₂ base₂) := by
      funext x s
      rcases s with (s₁ | s₂) | b
      · simp [base, target, andInit, StandardInit]
      · simp [base, target, andInit, StandardInit]
      · cases b <;> simp [base, target, andInit]
    have hand := stablyDecides_and h₁ h₂
    rw [← hinit_eq] at hand
    exact ⟨AndSpecies S₁ S₂ ⊕ Fin d, inferInstance, inferInstance,
      fanoutCRN (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) target,
      fanoutInit base, Sum.inl (Sum.inr false), Sum.inl (Sum.inr true),
      fanoutInit_isStandard base,
      fanoutCRN_stablyDecides (andCRN N₁ N₂ y₁₀ y₁₁ y₂₀ y₂₁) target base hand⟩
  | or p q ihp ihq =>
    obtain ⟨S₁, _, _, N₁, init₁, y₁₀, y₁₁, ⟨inp₁, base₁, _, _, rfl⟩, h₁⟩ := ihp
    obtain ⟨S₂, _, _, N₂, init₂, y₂₀, y₂₁, ⟨inp₂, base₂, _, _, rfl⟩, h₂⟩ := ihq
    let target : Fin d → Complex (AndSpecies S₁ S₂) := fun i =>
      fun
        | Sum.inl (Sum.inl s₁) => if s₁ = inp₁ i then 1 else 0
        | Sum.inl (Sum.inr s₂) => if s₂ = inp₂ i then 1 else 0
        | Sum.inr _ => 0
    let base : Config (AndSpecies S₁ S₂) := fun
      | Sum.inl (Sum.inl s₁) => base₁ s₁
      | Sum.inl (Sum.inr s₂) => base₂ s₂
      | Sum.inr false => 1
      | Sum.inr true => 0
    have hinit_eq : (fun x s => base s + ∑ i : Fin d, x i * target i s) =
        andInit (StandardInit inp₁ base₁) (StandardInit inp₂ base₂) := by
      funext x s
      rcases s with (s₁ | s₂) | b
      · simp [base, target, andInit, StandardInit]
      · simp [base, target, andInit, StandardInit]
      · cases b <;> simp [base, target, andInit]
    have hor := stablyDecides_or h₁ h₂
    rw [← hinit_eq] at hor
    exact ⟨AndSpecies S₁ S₂ ⊕ Fin d, inferInstance, inferInstance,
      fanoutCRN (andCRN N₁ N₂ y₁₁ y₁₀ y₂₁ y₂₀) target,
      fanoutInit base, Sum.inl (Sum.inr true), Sum.inl (Sum.inr false),
      fanoutInit_isStandard base,
      fanoutCRN_stablyDecides (andCRN N₁ N₂ y₁₁ y₁₀ y₂₁ y₂₀) target base hor⟩

end Computation
end CRNT
