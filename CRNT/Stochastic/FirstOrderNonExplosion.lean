import CRNT.Stochastic.FirstOrderFoster
import CRNT.Stochastic.MinimalSemigroupNonExplosion
import CRNT.Stochastic.MinimalSemigroupMinimality

/-!
# Unconditional Non-Explosion and Uniqueness for First-Order Stochastic CRNs (Leaf P7)

Every first-order chemical reaction network (where every reaction is zeroth order or unimolecular)
is unconditionally non-explosive for every choice of positive rate constants, and its minimal
transition function is the unique substochastic solution of the backward Kolmogorov integral
equation.
-/

namespace CRNT
namespace Network

open scoped BigOperators

variable {S : Type} [DecidableEq S] [Fintype S]

/-- In a first-order network, every reaction has source molecularity at most `1`. -/
theorem source_molecularity_le_one_of_firstOrder {N : Network S} (h : N.IsFirstOrderNetwork)
    (r : N.R) : ∑ s : S, (N.reaction r).source s ≤ 1 := by
  rcases h r with h0 | ⟨s₀, hs₀, hrest⟩
  · have hsum : ∑ s : S, (N.reaction r).source s = 0 :=
      Finset.sum_eq_zero fun s _ => h0 s
    omega
  · rw [Finset.sum_eq_single s₀]
    · omega
    · intro s _ hne; exact hrest s hne
    · intro habs; exact absurd (Finset.mem_univ s₀) habs

/-- **Unconditional non-explosion for first-order CRNs**: every first-order mass-action network
is non-explosive (`∑_m P(t)(n, m) = 1`) for every positive rate vector `κ`, every `t ≥ 0`, and
every initial count `n`. -/
theorem hasSum_transition_one_of_firstOrder {N : Network S} (h : N.IsFirstOrderNetwork)
    (κ : RateConstants N) {t : ℝ} (ht : 0 ≤ t) (n : S → ℕ) :
    HasSum (fun m => N.transition κ t n m) 1 :=
  N.hasSum_transition_one_of_weight κ (fun _ => 1) (fun _ => one_pos)
    (fun r _ => source_molecularity_le_one_of_firstOrder h r) ht n

/-- **Uniqueness of the backward Kolmogorov solution for first-order CRNs**: for every
first-order network and every positive rate vector, the minimal transition function is the
unique substochastic solution of the backward integral equation. -/
theorem eq_transition_of_solution_of_firstOrder {N : Network S} (h : N.IsFirstOrderNetwork)
    (κ : RateConstants N)
    (F : ℝ → (S → ℕ) → (S → ℕ) → ℝ) (hF0 : ∀ t, 0 ≤ t → ∀ n m, 0 ≤ F t n m)
    (hFc : ∀ n m, ContinuousOn (fun t => F t n m) (Set.Ici 0))
    (hsol : ∀ t, 0 ≤ t → ∀ n m, F t n m = Real.exp (-((N.jumpSystem κ).q n * t)) *
      (if n = m then 1 else 0) + ∫ s in (0 : ℝ)..t, Real.exp (-((N.jumpSystem κ).q n * s)) *
        ∑ i, (N.jumpSystem κ).rate i n * F (t - s) ((N.jumpSystem κ).next i n) m)
    (hsub : ∀ t, 0 ≤ t → ∀ n (B : Finset (S → ℕ)), ∑ m ∈ B, F t n m ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n m : S → ℕ) : F t n m = N.transition κ t n m :=
  N.eq_transition_of_solution κ (fun _ => 1) (fun _ => one_pos)
    (fun r _ => source_molecularity_le_one_of_firstOrder h r) F hF0 hFc hsol hsub ht n m

end Network
end CRNT
