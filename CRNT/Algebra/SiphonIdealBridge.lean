import CRNT.Algebra.SiphonSupport
import CRNT.Algebra.SteadyStateIdeal
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Algebraic siphon–ideal bridge (Shiu–Sturmfels 2010)

This module supplies the genuine polynomial-ideal layer on top of `CRNT.Algebra.SiphonSupport`
and `CRNT.Algebra.SteadyStateIdeal` in `MvPolynomial S ℝ`:

* `speciesPrimeIdeal P := Ideal.span (X '' P)` is proved to be a genuine **prime ideal**
  (`speciesPrimeIdeal_isPrime`), realized as the kernel of the variable-killing endomorphism
  `killSpecies P`, and `P ↦ speciesPrimeIdeal P` is an order embedding (`speciesPrimeIdeal_le_iff`).
* **Monomial membership:** `complexMonomialPolynomial c ∈ speciesPrimeIdeal P ↔ ComplexUsesSpeciesSet P c`.
* **Siphon–ideal equivalence:** `N.IsSiphon P` holds iff `speciesPrimeIdeal P` is backward-closed
  on reaction monomials, equivalently iff `N.productSourceIdeal s ≤ speciesPrimeIdeal P` for
  every `s ∈ P`.
* **Steady-state ideal containment:** if `N.IsSiphon P`, then every species steady-state polynomial
  `N.steadyStatePolynomial κ s` (`s ∈ P`) lies in `speciesPrimeIdeal P`, so the partial steady-state
  ideal `N.speciesSteadyStateIdeal κ P` is contained in `speciesPrimeIdeal P`.
* **Minimal primes & saturation:** minimal siphons correspond to minimal nonempty siphon
  species-prime ideals; `∏ s, X s ∈ speciesPrimeIdeal P` whenever `P.Nonempty`, so positive-torus
  saturation (`positiveTorusSaturation I`) eliminates every prime ideal containing a nonempty
  species prime ideal.
-/

namespace CRNT
namespace Network

open scoped BigOperators
open MvPolynomial

variable {S : Type} [DecidableEq S] [Fintype S]

/-- The species-vanishing ideal `⟨x_s : s ∈ P⟩ ⊆ ℝ[x_s : s ∈ S]`. -/
noncomputable def speciesPrimeIdeal (P : Finset S) : Ideal (MvPolynomial S ℝ) :=
  Ideal.span ((fun s : S => (X s : MvPolynomial S ℝ)) '' (P : Set S))

/-- The `ℝ`-algebra endomorphism of `MvPolynomial S ℝ` that sets `X s ↦ 0` for `s ∈ P`
and fixes `X s` for `s ∉ P`. -/
noncomputable def killSpecies (P : Finset S) : MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial S ℝ :=
  MvPolynomial.aeval (fun s : S => if s ∈ P then (0 : MvPolynomial S ℝ) else X s)

@[simp] theorem killSpecies_X (P : Finset S) (s : S) :
    killSpecies P (X s) = if s ∈ P then 0 else X s := by
  simp [killSpecies]

@[simp] theorem killSpecies_C (P : Finset S) (a : ℝ) :
    killSpecies P (C a) = C a := by
  simp [killSpecies]

theorem killSpecies_monomial (P : Finset S) (d : S →₀ ℕ) (a : ℝ) :
    killSpecies P (monomial d a) =
      if ∀ s ∈ P, d s = 0 then monomial d a else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, killSpecies_C]
  have hprod :
      killSpecies P (d.prod fun s k => (X s : MvPolynomial S ℝ) ^ k) =
        if ∀ s ∈ P, d s = 0 then d.prod fun s k => (X s : MvPolynomial S ℝ) ^ k else 0 := by
    rw [Finsupp.prod, map_prod]
    by_cases h : ∀ s ∈ P, d s = 0
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [map_pow, killSpecies_X]
      have hsP : s ∉ P := fun hmem => (Finsupp.mem_support_iff.mp hs) (h s hmem)
      rw [if_neg hsP]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨s, hsP, hds⟩ := h
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) ?_
      rw [map_pow, killSpecies_X, if_pos hsP, zero_pow hds]
  rw [hprod]
  split_ifs <;> simp

theorem monomial_mem_speciesPrimeIdeal_of_exists {P : Finset S} {d : S →₀ ℕ} {a : ℝ}
    (h : ∃ s ∈ P, d s ≠ 0) :
    monomial d a ∈ speciesPrimeIdeal P := by
  obtain ⟨s, hsP, hds⟩ := h
  have hX : (X s : MvPolynomial S ℝ) ∈ speciesPrimeIdeal P :=
    Ideal.subset_span ⟨s, hsP, rfl⟩
  rw [MvPolynomial.monomial_eq]
  have hpow : (X s : MvPolynomial S ℝ) ^ d s ∈ speciesPrimeIdeal P :=
    Ideal.pow_mem_of_mem _ hX (d s) (Nat.pos_of_ne_zero hds)
  have hprod : (d.prod fun t k => (X t : MvPolynomial S ℝ) ^ k) ∈ speciesPrimeIdeal P := by
    rw [Finsupp.prod]
    have hmem : s ∈ d.support := Finsupp.mem_support_iff.mpr hds
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact Ideal.mul_mem_right _ _ hpow
  exact Ideal.mul_mem_left _ _ hprod

/-- Every polynomial differs from `killSpecies P p` by an element of `speciesPrimeIdeal P`. -/
theorem sub_killSpecies_mem_speciesPrimeIdeal (P : Finset S) (p : MvPolynomial S ℝ) :
    p - killSpecies P p ∈ speciesPrimeIdeal P := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [killSpecies_monomial]
    by_cases h : ∀ s ∈ P, d s = 0
    · rw [if_pos h, sub_self]
      exact Ideal.zero_mem _
    · rw [if_neg h, sub_zero]
      push_neg at h
      exact monomial_mem_speciesPrimeIdeal_of_exists h
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq

/-- **Kernel characterization:** `speciesPrimeIdeal P` is the kernel of `killSpecies P`. -/
theorem speciesPrimeIdeal_eq_ker_killSpecies (P : Finset S) :
    speciesPrimeIdeal P = RingHom.ker (killSpecies P).toRingHom := by
  apply le_antisymm
  · rw [speciesPrimeIdeal, Ideal.span_le]
    rintro _ ⟨s, hsP, rfl⟩
    change killSpecies P (X s) = 0
    simp [Finset.mem_coe.mp hsP]
  · intro p hp
    have h0 : killSpecies P p = 0 := hp
    have hsub := sub_killSpecies_mem_speciesPrimeIdeal P p
    simpa [h0] using hsub

/-- Membership in `speciesPrimeIdeal P` is equivalent to vanishing under `killSpecies P`. -/
theorem mem_speciesPrimeIdeal_iff_killSpecies_eq_zero (P : Finset S) (p : MvPolynomial S ℝ) :
    p ∈ speciesPrimeIdeal P ↔ killSpecies P p = 0 := by
  rw [speciesPrimeIdeal_eq_ker_killSpecies]
  rfl

/-- **Primality:** `speciesPrimeIdeal P = ⟨x_s : s ∈ P⟩` is a genuine prime ideal of
`MvPolynomial S ℝ`. -/
theorem speciesPrimeIdeal_isPrime (P : Finset S) : (speciesPrimeIdeal P).IsPrime := by
  rw [speciesPrimeIdeal_eq_ker_killSpecies]
  exact RingHom.ker_isPrime (killSpecies P).toRingHom

/-- Variable membership: `X s ∈ ⟨x_t : t ∈ P⟩ ↔ s ∈ P`. -/
theorem X_mem_speciesPrimeIdeal_iff (P : Finset S) (s : S) :
    (X s : MvPolynomial S ℝ) ∈ speciesPrimeIdeal P ↔ s ∈ P := by
  rw [mem_speciesPrimeIdeal_iff_killSpecies_eq_zero, killSpecies_X]
  by_cases h : s ∈ P
  · simp [h]
  · simp [h, MvPolynomial.X_ne_zero]

/-- **Order embedding:** `⟨x_s : s ∈ P⟩ ≤ ⟨x_s : s ∈ Q⟩ ↔ P ⊆ Q`. -/
theorem speciesPrimeIdeal_le_iff (P Q : Finset S) :
    speciesPrimeIdeal P ≤ speciesPrimeIdeal Q ↔ P ⊆ Q := by
  constructor
  · intro hle s hsP
    exact (X_mem_speciesPrimeIdeal_iff Q s).mp (hle ((X_mem_speciesPrimeIdeal_iff P s).mpr hsP))
  · intro hsub
    rw [speciesPrimeIdeal, Ideal.span_le]
    rintro _ ⟨s, hsP, rfl⟩
    exact (X_mem_speciesPrimeIdeal_iff Q s).mpr (hsub hsP)

theorem speciesPrimeIdeal_eq_iff (P Q : Finset S) :
    speciesPrimeIdeal P = speciesPrimeIdeal Q ↔ P = Q := by
  constructor
  · intro h
    exact Finset.Subset.antisymm
      ((speciesPrimeIdeal_le_iff P Q).mp h.le)
      ((speciesPrimeIdeal_le_iff Q P).mp h.ge)
  · rintro rfl; rfl

/-- **Monomial membership theorem:** a complex monomial `x^c` lies in `⟨x_s : s ∈ P⟩` iff `c`
uses at least one species in `P`. -/
theorem complexMonomialPolynomial_mem_speciesPrimeIdeal_iff (P : Finset S) (c : Complex S) :
    complexMonomialPolynomial c ∈ speciesPrimeIdeal P ↔ ComplexUsesSpeciesSet P c := by
  rw [mem_speciesPrimeIdeal_iff_killSpecies_eq_zero, complexMonomialPolynomial,
    killSpecies_monomial]
  have hiff : (∀ s ∈ P, complexExponent c s = 0) ↔ ¬ ComplexUsesSpeciesSet P c := by
    simp [complexExponent, ComplexUsesSpeciesSet]
  by_cases h : ∀ s ∈ P, complexExponent c s = 0
  · rw [if_pos h]
    have hne : (monomial (complexExponent c) (1 : ℝ)) ≠ 0 := by
      simp [MvPolynomial.monomial_eq_zero]
    exact ⟨fun habs => (hne habs).elim, fun hc => ((hiff.mp h) hc).elim⟩
  · rw [if_neg h]
    have hc : ComplexUsesSpeciesSet P c := by
      by_contra hnc
      exact h (hiff.mpr hnc)
    exact ⟨fun _ => hc, fun _ => rfl⟩

/-- **Siphon–prime-ideal backward closure:** `P` is a siphon iff `⟨x_s : s ∈ P⟩` is backward
closed on reaction complex monomials. -/
theorem isSiphon_iff_speciesPrimeIdeal_backwardClosed (N : Network S) (P : Finset S) :
    N.IsSiphon P ↔
      ∀ r : N.R,
        complexMonomialPolynomial (N.reaction r).target ∈ speciesPrimeIdeal P →
          complexMonomialPolynomial (N.reaction r).source ∈ speciesPrimeIdeal P := by
  rw [isSiphon_iff_supportBackwardClosed, SupportBackwardClosed]
  simp_rw [complexMonomialPolynomial_mem_speciesPrimeIdeal_iff]

/-- The monomial ideal generated by the source monomials of all reactions producing species `s`. -/
noncomputable def productSourceIdeal (N : Network S) (s : S) : Ideal (MvPolynomial S ℝ) :=
  Ideal.span { p : MvPolynomial S ℝ | ∃ r : N.R, N.IsProduct r s ∧
    p = complexMonomialPolynomial (N.reaction r).source }

/-- **Ideal-containment siphon criterion:** `P` is a siphon iff for every `s ∈ P`, the
product-source monomial ideal of `s` is contained in `speciesPrimeIdeal P`. -/
theorem isSiphon_iff_productSourceIdeal_le (N : Network S) (P : Finset S) :
    N.IsSiphon P ↔ ∀ s ∈ P, N.productSourceIdeal s ≤ speciesPrimeIdeal P := by
  rw [isSiphon_iff_speciesPrimeIdeal_backwardClosed]
  constructor
  · intro h s hsP
    rw [productSourceIdeal, Ideal.span_le]
    rintro p ⟨r, hprod, rfl⟩
    apply h r
    rw [complexMonomialPolynomial_mem_speciesPrimeIdeal_iff]
    exact ⟨s, hsP, hprod⟩
  · intro h r htgt
    rw [complexMonomialPolynomial_mem_speciesPrimeIdeal_iff] at htgt
    obtain ⟨s, hsP, hprod⟩ := htgt
    exact h s hsP (Ideal.subset_span ⟨r, hprod, rfl⟩)

/-- **Steady-state polynomial membership:** if `P` is a siphon, then for every rate-constant
vector `κ` and every `s ∈ P`, the steady-state polynomial `f_s(x)` lies in `⟨x_t : t ∈ P⟩`. -/
theorem steadyStatePolynomial_mem_speciesPrimeIdeal_of_isSiphon (N : Network S)
    (κ : N.RateConstants) {P : Finset S} (hP : N.IsSiphon P) {s : S} (hs : s ∈ P) :
    N.steadyStatePolynomial κ s ∈ speciesPrimeIdeal P := by
  rw [steadyStatePolynomial]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hzero : N.reactionVector r s = 0
  · rw [hzero, map_zero, zero_mul]
    exact Ideal.zero_mem _
  · have huse : ComplexUsesSpeciesSet P (N.reaction r).source := by
      by_cases hsrc : (N.reaction r).source s ≠ 0
      · exact ⟨s, hs, hsrc⟩
      · have htgt : (N.reaction r).target s ≠ 0 := by
          intro ht
          apply hzero
          simp [reactionVector_apply, not_not.mp hsrc, ht]
        exact hP r ⟨s, hs, htgt⟩
    have hmon : complexMonomialPolynomial (N.reaction r).source ∈ speciesPrimeIdeal P :=
      (complexMonomialPolynomial_mem_speciesPrimeIdeal_iff P _).mpr huse
    rw [reactionRatePolynomial]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hmon)

/-- The ideal generated by the steady-state polynomials of the species in `P`. -/
noncomputable def speciesSteadyStateIdeal (N : Network S) (κ : N.RateConstants) (P : Finset S) :
    Ideal (MvPolynomial S ℝ) :=
  Ideal.span ((fun s : S => N.steadyStatePolynomial κ s) '' (P : Set S))

/-- If `P` is a siphon, the ideal generated by `{f_s : s ∈ P}` is contained in
`speciesPrimeIdeal P`. -/
theorem speciesSteadyStateIdeal_le_speciesPrimeIdeal_of_isSiphon (N : Network S)
    (κ : N.RateConstants) {P : Finset S} (hP : N.IsSiphon P) :
    N.speciesSteadyStateIdeal κ P ≤ speciesPrimeIdeal P := by
  rw [speciesSteadyStateIdeal, Ideal.span_le]
  rintro _ ⟨s, hsP, rfl⟩
  exact N.steadyStatePolynomial_mem_speciesPrimeIdeal_of_isSiphon κ hP hsP

omit [DecidableEq S] [Fintype S] in
/-- Every polynomial in `speciesPrimeIdeal P` vanishes at any concentration `x` that is zero
on `P`. -/
theorem eval_eq_zero_of_mem_speciesPrimeIdeal {P : Finset S} {x : S → ℝ}
    (hx : ∀ s ∈ P, x s = 0) {p : MvPolynomial S ℝ} (hp : p ∈ speciesPrimeIdeal P) :
    eval x p = 0 := by
  have hle : speciesPrimeIdeal P ≤ RingHom.ker (eval x) := by
    rw [speciesPrimeIdeal, Ideal.span_le]
    rintro _ ⟨s, hsP, rfl⟩
    simp [RingHom.mem_ker, hx s hsP]
  exact hle hp

/-- **Minimal siphons as minimal siphon species-prime ideals:** `P` is a minimal siphon iff
`speciesPrimeIdeal P` is inclusion-minimal among nonempty siphon species-prime ideals. -/
theorem isMinimalSiphon_iff_minimal_speciesPrimeIdeal (N : Network S) (P : Finset S) :
    N.IsMinimalSiphon P ↔
      (P.Nonempty ∧ ∀ s ∈ P, N.productSourceIdeal s ≤ speciesPrimeIdeal P) ∧
        ∀ Q : Finset S, Q.Nonempty →
          (∀ s ∈ Q, N.productSourceIdeal s ≤ speciesPrimeIdeal Q) →
          speciesPrimeIdeal Q ≤ speciesPrimeIdeal P →
          speciesPrimeIdeal Q = speciesPrimeIdeal P := by
  rw [isMinimalSiphon_iff_minimalNonemptySupport, IsMinimalNonemptySiphonSupport]
  simp_rw [isNonemptySiphonSupport_iff, isSiphon_iff_productSourceIdeal_le,
    speciesPrimeIdeal_le_iff, speciesPrimeIdeal_eq_iff]
  constructor
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, ?_⟩
    intro Q hQne hQs hQP
    by_contra hne
    exact hmin Q hQP hne hQne ⟨hQne, hQs⟩
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, ?_⟩
    intro Q hQP hne hQne ⟨_, hQs⟩
    exact hne (hmin Q hQne hQs hQP)

/-- The product of all species indeterminates `∏ s, x_s` in `MvPolynomial S ℝ`. -/
noncomputable def allSpeciesProduct : MvPolynomial S ℝ :=
  ∏ s : S, (X s : MvPolynomial S ℝ)

/-- Every nonempty species prime ideal contains `∏ s, x_s`. -/
theorem allSpeciesProduct_mem_speciesPrimeIdeal {P : Finset S} (hP : P.Nonempty) :
    allSpeciesProduct (S := S) ∈ speciesPrimeIdeal P := by
  obtain ⟨s, hsP⟩ := hP
  rw [allSpeciesProduct, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  exact Ideal.mul_mem_right _ _ ((X_mem_speciesPrimeIdeal_iff P s).mpr hsP)

/-- The positive-torus saturation `(I : (∏ s, x_s)^∞)` of an ideal `I ⊆ ℝ[x_s : s ∈ S]`. -/
noncomputable def positiveTorusSaturation (I : Ideal (MvPolynomial S ℝ)) :
    Ideal (MvPolynomial S ℝ) where
  carrier := { p | ∃ k : ℕ, (allSpeciesProduct (S := S)) ^ k * p ∈ I }
  add_mem' := by
    rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
    refine ⟨ka + kb, ?_⟩
    have h1 : (allSpeciesProduct (S := S)) ^ (ka + kb) * a ∈ I := by
      rw [pow_add, mul_comm ((allSpeciesProduct (S := S)) ^ ka), mul_assoc]
      exact Ideal.mul_mem_left _ _ ha
    have h2 : (allSpeciesProduct (S := S)) ^ (ka + kb) * b ∈ I := by
      rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ hb
    simpa [mul_add] using Ideal.add_mem _ h1 h2
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c p ⟨k, hp⟩
    refine ⟨k, ?_⟩
    have : (allSpeciesProduct (S := S)) ^ k * (c * p) =
        c * ((allSpeciesProduct (S := S)) ^ k * p) := by ring
    rw [smul_eq_mul, this]
    exact Ideal.mul_mem_left _ _ hp

/-- `I` is contained in its positive-torus saturation. -/
theorem le_positiveTorusSaturation (I : Ideal (MvPolynomial S ℝ)) :
    I ≤ positiveTorusSaturation I :=
  fun _ hp => ⟨0, by simpa using hp⟩

/-- **Saturation–prime separation:** any prime ideal `q` containing `I` that avoids
`∏ s, x_s` (in particular, any prime not containing a nonempty `speciesPrimeIdeal P`)
still contains the entire positive-torus saturation `(I : (∏ s, x_s)^∞)`. -/
theorem positiveTorusSaturation_le_of_prime_not_mem {I q : Ideal (MvPolynomial S ℝ)}
    (hq : q.IsPrime) (hIq : I ≤ q) (hprod : allSpeciesProduct (S := S) ∉ q) :
    positiveTorusSaturation I ≤ q := by
  rintro p ⟨k, hp⟩
  have hmem : (allSpeciesProduct (S := S)) ^ k * p ∈ q := hIq hp
  rcases hq.mem_or_mem hmem with hpow | hpq
  · exact (hprod (hq.mem_of_pow_mem k hpow)).elim
  · exact hpq

/-- Consequently, if `q` is a prime ideal containing a nonempty `speciesPrimeIdeal P`,
then `∏ s, x_s ∈ q`, so `q` lies on the boundary locus eliminated by positive-torus
saturation. -/
theorem allSpeciesProduct_mem_of_speciesPrimeIdeal_le {P : Finset S} (hP : P.Nonempty)
    {q : Ideal (MvPolynomial S ℝ)} (hle : speciesPrimeIdeal P ≤ q) :
    allSpeciesProduct (S := S) ∈ q :=
  hle (allSpeciesProduct_mem_speciesPrimeIdeal hP)

/-- Every prime ideal containing `N.steadyStateIdeal κ` contains a minimal prime of
`N.steadyStateIdeal κ` (in particular, any siphon `speciesPrimeIdeal P` containing the full
steady-state ideal dominates a minimal prime of `N.steadyStateIdeal κ`). -/
theorem exists_minimalPrime_le_speciesPrimeIdeal (N : Network S) (κ : N.RateConstants)
    {P : Finset S} (hle : N.steadyStateIdeal κ ≤ speciesPrimeIdeal P) :
    ∃ q ∈ (N.steadyStateIdeal κ).minimalPrimes, q ≤ speciesPrimeIdeal P := by
  haveI : (speciesPrimeIdeal P).IsPrime := speciesPrimeIdeal_isPrime P
  exact Ideal.exists_minimalPrimes_le (J := speciesPrimeIdeal P) hle

end Network
end CRNT
