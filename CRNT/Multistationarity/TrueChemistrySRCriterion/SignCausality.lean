import CRNT.Multistationarity.TrueChemistrySRCriterion.Core

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]
open scoped BigOperators

/-! ## Sign-causality kernel for a fully-open discordance witness

The fully-open inflow/outflow coordinates force the original-reaction balance at each
nonzero species to have the same sign as the witness displacement.  Consequently every
active species has an internal reaction contributing with that sign, while the strong
concordance witness condition supplies another active species on the same reaction with
the opposite contribution sign.  These are the local causal units used by the classical
source-block/ear-decomposition proof. -/

open scoped BigOperators

private theorem outflow_pos_of_sigma_pos (N : Network S) {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : 0 < σ s) :
    0 < α (Sum.inr (Sum.inr s)) := by
  rcases lt_trichotomy (α (Sum.inr (Sum.inr s))) 0 with hneg | hzero | hpos
  · obtain ⟨t, ht⟩ := W.negative_reaction (Sum.inr (Sum.inr s)) hneg
    rcases ht with ⟨htsign, htne⟩
    have hts : t = s := by
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply] at htne
      exact htne
    subst t
    simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
      singletonComplex_apply, hs] at htsign
  · rcases W.zero_reaction (Sum.inr (Sum.inr s)) hzero with hall | hopp
    · have hz := hall s (by simp [fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply])
      linarith
    · rcases hopp with ⟨u, v, hu, hv⟩
      rcases hu with ⟨husign, hune⟩
      rcases hv with ⟨hvsign, hvne⟩
      have hus : u = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at hune
        exact hune
      have hvs : v = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at hvne
        exact hvne
      subst u; subst v
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply, hs] at husign hvsign
  · exact hpos
private theorem inflow_nonpos_of_sigma_pos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : 0 < σ s) :
    α (Sum.inr (Sum.inl s)) ≤ 0 := by
  by_contra h
  have hpos : 0 < α (Sum.inr (Sum.inl s)) := lt_of_not_ge h
  obtain ⟨t, ht⟩ := W.positive_reaction (Sum.inr (Sum.inl s)) hpos
  rcases ht with ⟨htsign, htne⟩
  have hts : t = s := by
    simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
      singletonComplex_apply] at htne
    exact htne
  subst t
  simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
    singletonComplex_apply, hs] at htsign

private theorem outflow_neg_of_sigma_neg (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s < 0) :
    α (Sum.inr (Sum.inr s)) < 0 := by
  rcases lt_trichotomy (α (Sum.inr (Sum.inr s))) 0 with hneg | hzero | hpos
  · exact hneg
  · rcases W.zero_reaction (Sum.inr (Sum.inr s)) hzero with hall | hopp
    · have hz := hall s (by simp [fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply])
      linarith
    · rcases hopp with ⟨u, v, hu, hv⟩
      rcases hu with ⟨husign, hune⟩
      rcases hv with ⟨hvsign, hvne⟩
      have hus : u = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at hune
        exact hune
      have hvs : v = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at hvne
        exact hvne
      subst u; subst v
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply, hs] at husign hvsign
  · obtain ⟨t, ht⟩ := W.positive_reaction (Sum.inr (Sum.inr s)) hpos
    rcases ht with ⟨htsign, htne⟩
    have hts : t = s := by
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply] at htne
      exact htne
    subst t
    simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
      singletonComplex_apply, hs] at htsign

private theorem inflow_nonneg_of_sigma_neg (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s < 0) :
    0 ≤ α (Sum.inr (Sum.inl s)) := by
  by_contra h
  have hneg : α (Sum.inr (Sum.inl s)) < 0 := lt_of_not_ge h
  obtain ⟨t, ht⟩ := W.negative_reaction (Sum.inr (Sum.inl s)) hneg
  rcases ht with ⟨htsign, htne⟩
  have hts : t = s := by
    simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
      singletonComplex_apply] at htne
    exact htne
  subst t
  simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
    singletonComplex_apply, hs] at htsign

private theorem flow_zero_of_sigma_zero (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s = 0) :
    α (Sum.inr (Sum.inl s)) = 0 ∧ α (Sum.inr (Sum.inr s)) = 0 := by
  constructor
  · rcases lt_trichotomy (α (Sum.inr (Sum.inl s))) 0 with hneg | hzero | hpos
    · obtain ⟨t, ht⟩ := W.negative_reaction (Sum.inr (Sum.inl s)) hneg
      rcases ht with ⟨htsign, htne⟩
      have hts : t = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
          singletonComplex_apply] at htne
        exact htne
      subst t
      simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
        singletonComplex_apply, hs] at htsign
    · exact hzero
    · obtain ⟨t, ht⟩ := W.positive_reaction (Sum.inr (Sum.inl s)) hpos
      rcases ht with ⟨htsign, htne⟩
      have hts : t = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
          singletonComplex_apply] at htne
        exact htne
      subst t
      simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
        singletonComplex_apply, hs] at htsign
  · rcases lt_trichotomy (α (Sum.inr (Sum.inr s))) 0 with hneg | hzero | hpos
    · obtain ⟨t, ht⟩ := W.negative_reaction (Sum.inr (Sum.inr s)) hneg
      rcases ht with ⟨htsign, htne⟩
      have hts : t = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at htne
        exact htne
      subst t
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply, hs] at htsign
    · exact hzero
    · obtain ⟨t, ht⟩ := W.positive_reaction (Sum.inr (Sum.inr s)) hpos
      rcases ht with ⟨htsign, htne⟩
      have hts : t = s := by
        simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
          singletonComplex_apply] at htne
        exact htne
      subst t
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply, hs] at htsign

private theorem internal_balance_eq_flow_difference (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : S) :
    (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) =
      α (Sum.inr (Sum.inr s)) - α (Sum.inr (Sum.inl s)) := by
  have hk := N.fullyOpen.inKerL_apply W.mem_kerL s
  change (∑ q : N.R ⊕ (S ⊕ S), α q * N.fullyOpen.reactionVector q s) = 0 at hk
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hk
  have hin : (∑ t : S, α (Sum.inr (Sum.inl t)) *
      N.fullyOpen.reactionVector (Sum.inr (Sum.inl t)) s) =
      α (Sum.inr (Sum.inl s)) := by
    rw [Finset.sum_eq_single s]
    · rw [N.reactionVector_inflow s]
      simp
    · intro t _ hts
      rw [N.reactionVector_inflow t]
      simp [Pi.single_eq_of_ne (Ne.symm hts)]
    · simp
  have hout : (∑ t : S, α (Sum.inr (Sum.inr t)) *
      N.fullyOpen.reactionVector (Sum.inr (Sum.inr t)) s) =
      - α (Sum.inr (Sum.inr s)) := by
    rw [Finset.sum_eq_single s]
    · rw [N.reactionVector_outflow s]
      simp
    · intro t _ hts
      rw [N.reactionVector_outflow t]
      simp [Pi.single_eq_of_ne (Ne.symm hts)]
    · simp
  rw [hin, hout] at hk
  have hk' : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) +
      (α (Sum.inr (Sum.inl s)) - α (Sum.inr (Sum.inr s))) = 0 := by
    simpa [reactionVector_apply, sub_eq_add_neg] using hk
  linarith

private theorem internal_balance_same_sign (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : S) :
    SignType.sign (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) =
      SignType.sign (σ s) := by
  rcases lt_trichotomy (σ s) 0 with hsneg | hszero | hspos
  · have ho := outflow_neg_of_sigma_neg N W hsneg
    have hi := inflow_nonneg_of_sigma_neg N W hsneg
    have hb := internal_balance_eq_flow_difference N W s
    have hbalneg : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) < 0 := by linarith
    rw [sign_neg hbalneg, sign_neg hsneg]
  · have hf := flow_zero_of_sigma_zero N W hszero
    have hb := internal_balance_eq_flow_difference N W s
    rw [hf.1, hf.2] at hb
    have hbalzero : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) = 0 := by linarith
    rw [hbalzero, hszero, sign_zero]
  · have ho := outflow_pos_of_sigma_pos N W hspos
    have hi := inflow_nonpos_of_sigma_pos N W hspos
    have hb := internal_balance_eq_flow_difference N W s
    have hbalpos : 0 < (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) := by linarith
    rw [sign_pos hbalpos, sign_pos hspos]
theorem exists_internal_term_same_sign (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    ∃ r : N.R,
      0 < (α (Sum.inl r) * N.reactionVector r s) * σ s := by
  have hsign := internal_balance_same_sign N W s
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · have hsumneg : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) < 0 := by
      apply sign_eq_neg_one_iff.mp
      rw [hsign, sign_neg hsneg]
    have hex : ∃ r : N.R, α (Sum.inl r) * N.reactionVector r s < 0 := by
      by_contra hn
      push Not at hn
      have hnn : 0 ≤ ∑ r : N.R, α (Sum.inl r) * N.reactionVector r s :=
        Finset.sum_nonneg fun r _ => hn r
      linarith
    rcases hex with ⟨r, hr⟩
    exact ⟨r, mul_pos_of_neg_of_neg hr hsneg⟩
  · have hsumpos : 0 < (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) := by
      apply sign_eq_one_iff.mp
      rw [hsign, sign_pos hspos]
    have hex : ∃ r : N.R, 0 < α (Sum.inl r) * N.reactionVector r s := by
      by_contra hn
      push Not at hn
      have hnp : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) ≤ 0 :=
        Finset.sum_nonpos fun r _ => hn r
      linarith
    rcases hex with ⟨r, hr⟩
    exact ⟨r, mul_pos hr hspos⟩

private theorem original_inflow_term_nonpos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {r : N.R} {t s : S} (hr : N.reaction r = inflowReaction t) :
    (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0 := by
  by_cases hst : s = t
  · subst s
    have hrv : N.reactionVector r t = 1 := by
      rw [reactionVector_apply, hr]
      simp [inflowReaction, singletonComplex_apply]
    rw [hrv]
    simp only [mul_one]
    rcases lt_trichotomy (α (Sum.inl r)) 0 with ha | ha | ha
    · obtain ⟨u, hu⟩ := W.negative_reaction (Sum.inl r) ha
      rcases hu with ⟨hsign, hdirne⟩
      have hut : u = t := by
        by_contra hne
        apply hdirne
        simp [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          inflowReaction, singletonComplex_apply, hne]
      subst u
      have hspos : 0 < σ t := by
        apply sign_eq_one_iff.mp
        simpa [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          inflowReaction, singletonComplex_apply] using hsign
      exact (mul_nonpos_of_nonpos_of_nonneg ha.le hspos.le)
    · simp [ha]
    · obtain ⟨u, hu⟩ := W.positive_reaction (Sum.inl r) ha
      rcases hu with ⟨hsign, hdirne⟩
      have hut : u = t := by
        by_contra hne
        apply hdirne
        simp [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          inflowReaction, singletonComplex_apply, hne]
      subst u
      have hsneg : σ t < 0 := by
        apply sign_eq_neg_one_iff.mp
        simpa [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          inflowReaction, singletonComplex_apply] using hsign
      exact (mul_nonpos_of_nonneg_of_nonpos ha.le hsneg.le)
  · have hrv : N.reactionVector r s = 0 := by
      rw [reactionVector_apply, hr]
      simp [inflowReaction, singletonComplex_apply, hst]
    rw [hrv]
    simp

private theorem original_outflow_term_nonpos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {r : N.R} {t s : S} (hr : N.reaction r = outflowReaction t) :
    (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0 := by
  by_cases hst : s = t
  · subst s
    have hrv : N.reactionVector r t = -1 := by
      rw [reactionVector_apply, hr]
      simp [outflowReaction, singletonComplex_apply]
    rw [hrv]
    rcases lt_trichotomy (α (Sum.inl r)) 0 with ha | ha | ha
    · obtain ⟨u, hu⟩ := W.negative_reaction (Sum.inl r) ha
      rcases hu with ⟨hsign, hdirne⟩
      have hut : u = t := by
        by_contra hne
        apply hdirne
        simp [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          outflowReaction, singletonComplex_apply, hne]
      subst u
      have hsneg : σ t < 0 := by
        apply sign_eq_neg_one_iff.mp
        simpa [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          outflowReaction, singletonComplex_apply] using hsign
      nlinarith
    · simp [ha]
    · obtain ⟨u, hu⟩ := W.positive_reaction (Sum.inl r) ha
      rcases hu with ⟨hsign, hdirne⟩
      have hut : u = t := by
        by_contra hne
        apply hdirne
        simp [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          outflowReaction, singletonComplex_apply, hne]
      subst u
      have hspos : 0 < σ t := by
        apply sign_eq_one_iff.mp
        simpa [reactionDirectionSign, fullyOpen_reaction_inl, hr,
          outflowReaction, singletonComplex_apply] using hsign
      nlinarith
  · have hrv : N.reactionVector r s = 0 := by
      rw [reactionVector_apply, hr]
      simp [outflowReaction, singletonComplex_apply, hst]
    rw [hrv]
    simp

theorem original_flow_term_nonpos (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {r : N.R} (hr : N.IsFlowChannel r) (s : S) :
    (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0 := by
  rcases hflow r hr with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact original_inflow_term_nonpos N W ht
  · exact original_outflow_term_nonpos N W ht


/-- Under the zero-complex side condition, the same-sign contribution selected from a fully-open
strong-concordance witness can be chosen from a genuine internal reaction of the original network.
This is exactly where `ZeroComplexReactionsAreFlows` enters the repaired true-SR argument. -/
theorem exists_true_internal_term_same_sign (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    ∃ r : N.R, ¬ N.IsFlowChannel r ∧
      0 < (α (Sum.inl r) * N.reactionVector r s) * σ s := by
  obtain ⟨r, hrpos⟩ := exists_internal_term_same_sign N W hs
  refine ⟨r, ?_, hrpos⟩
  intro hrflow
  have hnonpos := original_flow_term_nonpos N hflow W hrflow s
  linarith

/-- **Sign of the degradation coefficient.**  In the fully open extension the coefficient that
the witness assigns to the degradation reaction `s → 0` carries exactly the sign of `σ s`.

This is the numerical foothold of the Shinar--Feinberg source argument.  The witness is stated
purely in terms of signs, so it looks as though no magnitudes are available; but it pins the
sign of one specific coordinate of `α`, and the kernel relation `InKerL α` then converts that
into a *strict* inequality among the internal terms.  The magnitudes that eventually appear in
the cyclic gain inequality are the `|α R|` themselves, not magnitudes of `σ`. -/
theorem outflow_coeff_mul_sigma_pos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    0 < α (Sum.inr (Sum.inr s)) * σ s := by
  have hdir : ∀ t : S,
      N.fullyOpen.reactionDirectionSign (Sum.inr (Sum.inr s)) t =
        if t = s then (1 : ℝ) else 0 := by
    intro t
    by_cases ht : t = s
    · subst t
      simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply]
    · simp [reactionDirectionSign, fullyOpen_reaction_outflow, outflowReaction,
        singletonComplex_apply, ht]
  -- Any species witnessing `Promotes` or `Opposes` for a degradation reaction must be `s`
  -- itself, since the direction sign is supported at `s` alone.
  have hforce : ∀ t : S,
      N.fullyOpen.reactionDirectionSign (Sum.inr (Sum.inr s)) t ≠ 0 → t = s := by
    intro t ht
    by_contra hne
    exact ht (by simpa [hdir t, hne] using rfl)
  rcases lt_trichotomy (α (Sum.inr (Sum.inr s))) 0 with ha | ha | ha
  · obtain ⟨u, hsign, hdirne⟩ := W.negative_reaction (Sum.inr (Sum.inr s)) ha
    rw [hforce u hdirne] at hsign
    have hneg : σ s < 0 := by
      apply sign_eq_neg_one_iff.mp
      simpa [hdir s] using hsign
    nlinarith
  · exfalso
    rcases W.zero_reaction (Sum.inr (Sum.inr s)) ha with hzero | ⟨u, v, hu, hv⟩
    · exact hs (hzero s (by
        simp [fullyOpen_reaction_outflow, outflowReaction, singletonComplex_apply]))
    · rw [hforce u hu.2] at hu
      rw [hforce v hv.2] at hv
      have h1 : SignType.sign (σ s) = 1 := by simpa [hdir s] using hu.1
      have h2 : SignType.sign (σ s) = -1 := by simpa [hdir s] using hv.1
      rw [h1] at h2
      exact absurd h2 (by decide)
  · obtain ⟨u, hsign, hdirne⟩ := W.positive_reaction (Sum.inr (Sum.inr s)) ha
    rw [hforce u hdirne] at hsign
    have hpos : 0 < σ s := by
      apply sign_eq_one_iff.mp
      simpa [hdir s] using hsign
    nlinarith

/-- **The degradation coefficient is the net internal-plus-synthesis flux at a species.**
Splitting `InKerL α` for the fully open extension over the three kinds of reaction isolates
the coefficient of `s → 0`.  This is the kernel bookkeeping behind Shinar--Feinberg (14). -/
theorem outflow_coeff_eq_internal_add_inflow (N : Network S)
    {α : N.fullyOpen.R → ℝ} (hα : N.fullyOpen.InKerL α) (s : S) :
    α (Sum.inr (Sum.inr s)) =
      (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) + α (Sum.inr (Sum.inl s)) := by
  have h : ∑ q : N.R ⊕ (S ⊕ S), α q * N.fullyOpen.reactionVector q s = 0 :=
    N.fullyOpen.inKerL_apply hα s
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have hin : ∀ t : S,
      α (Sum.inr (Sum.inl t)) * N.fullyOpen.reactionVector (Sum.inr (Sum.inl t)) s =
        if t = s then α (Sum.inr (Sum.inl t)) else 0 := by
    intro t
    rw [N.reactionVector_inflow t]
    by_cases ht : t = s <;> simp [Pi.single_apply, ht]
  have hout : ∀ t : S,
      α (Sum.inr (Sum.inr t)) * N.fullyOpen.reactionVector (Sum.inr (Sum.inr t)) s =
        if t = s then -α (Sum.inr (Sum.inr t)) else 0 := by
    intro t
    rw [N.reactionVector_outflow t]
    by_cases ht : t = s <;> simp [Pi.single_apply, ht]
  have hinl : ∀ r : N.R,
      α (Sum.inl r) * N.fullyOpen.reactionVector (Sum.inl r) s =
        α (Sum.inl r) * N.reactionVector r s := by
    intro r
    congr 1
  simp only [hinl, hin, hout, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  linarith

/-- **The Shinar--Feinberg source foothold, aggregate form.**  At every signed species the net
internal-plus-synthesis flux agrees in sign with `σ s`, strictly.  This is the inequality that
the block decomposition of the causal source later localizes to a single cyclic gain.  The
synthesis term is in fact always nonpositive and is removed in `internal_flux_mul_sigma_pos`
below; `ZeroComplexReactionsAreFlows` is needed for a different reason, namely reactions of the
*true* chemistry whose reactant complex is the zero complex (see
`CRNT/Examples/TrueSRCounterexample` for the network that fails without it). -/
theorem internal_add_inflow_mul_sigma_pos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    0 < ((∑ r : N.R, α (Sum.inl r) * N.reactionVector r s)
      + α (Sum.inr (Sum.inl s))) * σ s := by
  have hkey := N.outflow_coeff_mul_sigma_pos W hs
  rwa [N.outflow_coeff_eq_internal_add_inflow W.mem_kerL s] at hkey

/-- The synthesis coefficient always opposes `σ s`, so its term is nonpositive.  The direction
sign of `0 → s` is `-1` at `s` and zero elsewhere, so any species witnessing `Promotes` or
`Opposes` must be `s` itself, and either alternative makes the product negative. -/
theorem inflow_coeff_mul_sigma_nonpos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : S) :
    α (Sum.inr (Sum.inl s)) * σ s ≤ 0 := by
  have hdir : ∀ t : S,
      N.fullyOpen.reactionDirectionSign (Sum.inr (Sum.inl s)) t =
        if t = s then (-1 : ℝ) else 0 := by
    intro t
    by_cases ht : t = s
    · subst t
      simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
        singletonComplex_apply]
    · simp [reactionDirectionSign, fullyOpen_reaction_inflow, inflowReaction,
        singletonComplex_apply, ht]
  have hforce : ∀ t : S,
      N.fullyOpen.reactionDirectionSign (Sum.inr (Sum.inl s)) t ≠ 0 → t = s := by
    intro t ht
    by_contra hne
    exact ht (by simpa [hdir t, hne] using rfl)
  rcases lt_trichotomy (α (Sum.inr (Sum.inl s))) 0 with ha | ha | ha
  · obtain ⟨u, hsign, hdirne⟩ := W.negative_reaction (Sum.inr (Sum.inl s)) ha
    rw [hforce u hdirne] at hsign
    have hpos : 0 < σ s := by
      apply sign_eq_one_iff.mp
      simpa [hdir s] using hsign
    nlinarith
  · simp [ha]
  · obtain ⟨u, hsign, hdirne⟩ := W.positive_reaction (Sum.inr (Sum.inl s)) ha
    rw [hforce u hdirne] at hsign
    have hneg : σ s < 0 := by
      apply sign_eq_neg_one_iff.mp
      simpa [hdir s] using hsign
    nlinarith

/-- **Shinar--Feinberg (15) for strong concordance.**  At every signed species the net internal
flux strictly agrees in sign with `σ s`.  The synthesis term present in
`internal_add_inflow_mul_sigma_pos` drops out because it is always nonpositive, so this is the
clean form: the true chemistry alone must account for the sign of every signed species.

This is the inequality that the block decomposition of the causal source later localizes to a
single cyclic gain, with the gain magnitudes being the `|α R|`. -/
theorem internal_flux_mul_sigma_pos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    0 < (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) * σ s := by
  have hsum := N.internal_add_inflow_mul_sigma_pos W hs
  have hin := N.inflow_coeff_mul_sigma_nonpos W s
  nlinarith [hsum, hin]

/-- **Restrict the strict source inequality to a reaction subset.**

If every reaction outside `A` contributes nonpositively after multiplication by the species
sign, the global kernel inequality remains strict when summed only over `A`.  This packages the
finite-source restriction step for the later graph argument. -/
theorem internal_flux_mul_sigma_pos_on_finset (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0)
    (A : Finset N.R)
    (hout : ∀ r ∈ Finset.univ \ A,
      (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0) :
    0 < ∑ r ∈ A, (α (Sum.inl r) * N.reactionVector r s) * σ s := by
  apply CRNT.sum_subset_pos_of_nonpos_outside _ A hout
  have hglobal := N.internal_flux_mul_sigma_pos W hs
  rw [← Finset.sum_mul]
  exact hglobal

/-- The internal original channels alone have strictly positive signed flux at every active
species. Flow-channel terms can be dropped because strong concordance makes each of them
nonpositive. This aggregate form is useful when parallel and reverse channels are grouped by
their true-reaction class. -/
noncomputable def nonflowOriginalChannels (N : Network S) : Finset N.R := by
  classical
  exact Finset.univ.filter (fun r => ¬ N.IsFlowChannel r)

theorem internal_flux_mul_sigma_pos_on_nonflow_channels (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    0 < ∑ r ∈ N.nonflowOriginalChannels,
      (α (Sum.inl r) * N.reactionVector r s) * σ s := by
  classical
  let I : Finset N.R := Finset.univ.filter (fun r => ¬ N.IsFlowChannel r)
  apply N.internal_flux_mul_sigma_pos_on_finset W hs I
  intro r hr
  have hrnot : r ∉ I := (Finset.mem_sdiff.mp hr).2
  have hnotnot : ¬¬ N.IsFlowChannel r := by simpa [I] using hrnot
  exact N.original_flow_term_nonpos hflow W (Classical.not_not.mp hnotnot) s

/-- **The SR edge label and the kernel term agree only under reactant/product separation.**

The Shinar--Feinberg source inequalities are stated with the *edge* labels of the SR graph,
namely the stoichiometric coefficient of the species in the labelling complex, whereas the
kernel relation `InKerL α` supplies the *net* coefficient `target s - source s`.  Those two
numbers coincide, up to sign, exactly when the species does not occur on both sides of the
reaction.  The published proof makes that a standing assumption ("a species can appear on only
one side of a reaction"); `ReactantProductSeparated` is its formal counterpart.

This lemma records the identification, and so pins down precisely where the separation
condition enters the argument: without it the numbers that the SR graph labels the edges with
are not the numbers the kernel relation constrains, and the cyclic gain inequality derived from
`internal_flux_mul_sigma_pos` is about the net coefficients rather than the edge labels. -/
theorem abs_reactionVector_eq_edge_label (N : Network S)
    (hsep : N.ReactantProductSeparated) (r : N.R) (s : S) :
    |N.reactionVector r s| =
      if (N.reaction r).source s ≠ 0 then ((N.reaction r).source s : ℝ)
      else ((N.reaction r).target s : ℝ) := by
  rw [reactionVector_apply]
  by_cases hsrc : (N.reaction r).source s ≠ 0
  · have htgt : (N.reaction r).target s = 0 := hsep r s hsrc
    rw [if_pos hsrc, htgt]
    have : (0 : ℝ) < ((N.reaction r).source s : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hsrc
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos this]
  · rw [if_neg hsrc]
    have hz : (N.reaction r).source s = 0 := by
      by_contra h
      exact hsrc h
    rw [hz, Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]

/-- **Degree-two localization of the source inequality.**

If at a signed species `s` only two reactions of the true chemistry carry a nonzero flux term,
one of them causal for the sign of `s` and the other opposing it, then the opposing term is
strictly dominated.  In Shinar--Feinberg terms this is the collapse of the source inequality
(25) at a species of an end species-block, where exactly two of the block's reactions meet `s`;
iterating it around a directed causal cycle is what produces the cyclic gain.

The inequality is stated with the net coefficients `|reactionVector r s|`.  Under
`ReactantProductSeparated` those are the SR-graph edge labels, by
`abs_reactionVector_eq_edge_label`. -/
theorem gain_of_two_term_flux (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0)
    {r₁ r₂ : N.R} (hne : r₁ ≠ r₂)
    (hrest : ∀ r : N.R, r ≠ r₁ → r ≠ r₂ → α (Sum.inl r) * N.reactionVector r s = 0)
    (hcausal : 0 < (α (Sum.inl r₁) * N.reactionVector r₁ s) * σ s)
    (hopp : (α (Sum.inl r₂) * N.reactionVector r₂ s) * σ s < 0) :
    |α (Sum.inl r₂)| * |N.reactionVector r₂ s| <
      |α (Sum.inl r₁)| * |N.reactionVector r₁ s| := by
  classical
  set x := α (Sum.inl r₁) * N.reactionVector r₁ s with hx
  set y := α (Sum.inl r₂) * N.reactionVector r₂ s with hy
  -- The full internal flux at `s` reduces to the two surviving terms.
  have hsum : (∑ r : N.R, α (Sum.inl r) * N.reactionVector r s) = x + y := by
    rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset N.R))]
    · rw [Finset.sum_pair hne]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact hrest r hr.1 hr.2
  have htot : 0 < (x + y) * σ s := by
    have := N.internal_flux_mul_sigma_pos W hs
    rwa [hsum] at this
  -- Compare absolute values through `σ s`.
  have habs : |σ s| > 0 := abs_pos.mpr hs
  have hxabs : |x| * |σ s| = x * σ s := by
    rw [← abs_mul]
    exact abs_of_pos hcausal
  have hyabs : |y| * |σ s| = -(y * σ s) := by
    rw [← abs_mul]
    exact abs_of_neg hopp
  have hlt : |y| * |σ s| < |x| * |σ s| := by
    rw [hxabs, hyabs]
    nlinarith [htot]
  have : |y| < |x| := lt_of_mul_lt_mul_right (by linarith [hlt]) (le_of_lt habs)
  rw [hx, hy, abs_mul, abs_mul] at this
  exact this

/-- **Degree-two gain with sign-controlled off-block terms.**

The source-block inequalities do not require every reaction outside the selected block to vanish.
They only require that each such flux contribution oppose the sign of the species. Summing those
nonpositive contributions leaves the same strict comparison between the causal and opposing
cycle terms as in `gain_of_two_term_flux`.

This is the form used by the Shinar--Feinberg end-block argument: reactions outside an end block
can meet its separating species, but their contributions strengthen the source inequality after
the block terms are removed. -/
theorem gain_of_two_term_flux_of_nonpos_rest (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0)
    {r₁ r₂ : N.R} (hne : r₁ ≠ r₂)
    (hrest : ∀ r : N.R, r ≠ r₁ → r ≠ r₂ →
      (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0)
    (hcausal : 0 < (α (Sum.inl r₁) * N.reactionVector r₁ s) * σ s)
    (hopp : (α (Sum.inl r₂) * N.reactionVector r₂ s) * σ s < 0) :
    |α (Sum.inl r₂)| * |N.reactionVector r₂ s| <
      |α (Sum.inl r₁)| * |N.reactionVector r₁ s| := by
  classical
  set x := α (Sum.inl r₁) * N.reactionVector r₁ s with hx
  set y := α (Sum.inl r₂) * N.reactionVector r₂ s with hy
  let pair : Finset N.R := {r₁, r₂}
  have hout : ∀ r ∈ Finset.univ \ pair,
      (α (Sum.inl r) * N.reactionVector r s) * σ s ≤ 0 := by
    intro r hr
    have hrPair : r ∉ pair := (Finset.mem_sdiff.mp hr).2
    have hr1 : r ≠ r₁ := by
      intro heq
      apply hrPair
      simp [heq, pair]
    have hr2 : r ≠ r₂ := by
      intro heq
      apply hrPair
      simp [heq, pair]
    exact hrest r hr1 hr2
  have hpairPos := N.internal_flux_mul_sigma_pos_on_finset W hs pair hout
  have hpairEq :
      (∑ r ∈ pair, (α (Sum.inl r) * N.reactionVector r s) * σ s) =
        (x + y) * σ s := by
    simp only [pair, Finset.sum_pair hne]
    rw [hx, hy]
    ring
  have hxy : 0 < (x + y) * σ s := by
    rw [← hpairEq]
    exact hpairPos
  have hxpos : 0 < x * σ s := by simpa [hx] using hcausal
  have hyneg : y * σ s < 0 := by simpa [hy] using hopp
  have habs : |σ s| > 0 := abs_pos.mpr hs
  have hxabs : |x| * |σ s| = x * σ s := by
    rw [← abs_mul]
    exact abs_of_pos hxpos
  have hyabs : |y| * |σ s| = -(y * σ s) := by
    rw [← abs_mul]
    exact abs_of_neg hyneg
  have hlt : |y| * |σ s| < |x| * |σ s| := by
    rw [hxabs, hyabs]
    nlinarith [hxy]
  have : |y| < |x| := lt_of_mul_lt_mul_right (by linarith [hlt]) (le_of_lt habs)
  rw [hx, hy, abs_mul, abs_mul] at this
  exact this

/-- **The SR edge label is the net coefficient, under separation.**  For every true-SR edge the
stoichiometric label it carries equals the absolute net coefficient of its species in the
representative reaction.  This is the form in which `abs_reactionVector_eq_edge_label` is
actually used: it converts the kernel-side inequalities of
`gain_of_two_term_flux` into statements about `TrueSREdge.coeff`, which is what
`TrueSRCycle.SCycle` and `TrueSRCycle.no_strict_gain` speak about.

Separation is used in the product-endpoint branch: the label is nonzero there, so the species
cannot also occur in the reactant complex. -/
theorem edge_coeff_eq_abs_reactionVector (N : Network S)
    (hsep : N.ReactantProductSeparated) (e : N.TrueSREdge) :
    (e.coeff : ℝ) = |N.reactionVector e.representative e.species| := by
  have hocc : e.endpoint e.species ≠ 0 := e.occurs
  rcases e.endpoint_is_source_or_target with hsrc | htgt
  · -- The edge is labelled by the reactant complex.
    have hs : (N.reaction e.representative).source e.species ≠ 0 := by
      rw [← hsrc]; exact hocc
    rw [N.abs_reactionVector_eq_edge_label hsep, if_pos hs, TrueSREdge.coeff, hsrc]
  · -- The edge is labelled by the product complex; separation forces the reactant slot empty.
    have ht : (N.reaction e.representative).target e.species ≠ 0 := by
      rw [← htgt]; exact hocc
    have hs : (N.reaction e.representative).source e.species = 0 := by
      by_contra h
      exact ht (hsep e.representative e.species h)
    rw [N.abs_reactionVector_eq_edge_label hsep, if_neg (by simp [hs]),
      TrueSREdge.coeff, htgt]

/-- Reactant/product separation makes an incidence edge's endpoint unique once its concrete
reaction representative and species are fixed. -/
theorem trueSREdge_endpoint_eq_of_same_representative_and_species (N : Network S)
    (hsep : N.ReactantProductSeparated) (e f : N.TrueSREdge)
    (hrep : e.representative = f.representative) (hsp : e.species = f.species) :
    e.endpoint = f.endpoint := by
  rcases e.endpoint_is_source_or_target with heSrc | heTgt <;>
    rcases f.endpoint_is_source_or_target with hfSrc | hfTgt
  · rw [heSrc, hfSrc, hrep]
  · have hsrc : (N.reaction e.representative).source e.species ≠ 0 := by
      rw [← heSrc]
      exact e.occurs
    have htgt : (N.reaction e.representative).target e.species ≠ 0 := by
      have h := f.occurs
      rw [hfTgt, ← hrep, ← hsp] at h
      exact h
    exfalso
    exact htgt (hsep e.representative e.species hsrc)
  · have hsrc : (N.reaction e.representative).source e.species ≠ 0 := by
      have h := f.occurs
      rw [hfSrc, ← hrep, ← hsp] at h
      exact h
    have htgt : (N.reaction e.representative).target e.species ≠ 0 := by
      rw [← heTgt]
      exact e.occurs
    exfalso
    exact htgt (hsep e.representative e.species hsrc)
  · rw [heTgt, hfTgt, hrep]

/-- Under separation, a true-reaction class has only one endpoint label at a given species,
even when its edges come from different parallel or reversed channels. -/
theorem trueSREdge_endpoint_eq_of_same_class_and_species (N : Network S)
    (hsep : N.ReactantProductSeparated) (e f : N.TrueSREdge)
    (hreaction : e.reaction = f.reaction) (hspecies : e.species = f.species) :
    e.endpoint = f.endpoint := by
  have hclass : N.trueReaction e.representative = N.trueReaction f.representative :=
    e.representative_class.trans (hreaction.trans f.representative_class.symm)
  have hsame : N.SameTrueReaction e.representative f.representative := Quotient.exact hclass
  rcases hsame with hsame | hrev
  · rcases e.endpoint_is_source_or_target with heSrc | heTgt <;>
      rcases f.endpoint_is_source_or_target with hfSrc | hfTgt
    · rw [heSrc, hfSrc, hsame.1]
    · exfalso
      have hsrc : (N.reaction e.representative).source e.species ≠ 0 := by
        rw [← heSrc]
        exact e.occurs
      have htgtE : (N.reaction e.representative).target e.species = 0 :=
        hsep e.representative e.species hsrc
      have htgtF : (N.reaction f.representative).target f.species ≠ 0 := by
        rw [← hfTgt]
        exact f.occurs
      apply htgtF
      calc
        (N.reaction f.representative).target f.species =
            (N.reaction e.representative).target e.species := by
          rw [← hspecies]
          exact (congrFun hsame.2 e.species).symm
        _ = 0 := htgtE
    · exfalso
      have hsrcF : (N.reaction f.representative).source f.species ≠ 0 := by
        rw [← hfSrc]
        exact f.occurs
      have htgtF : (N.reaction f.representative).target f.species = 0 :=
        hsep f.representative f.species hsrcF
      have htgtE : (N.reaction e.representative).target e.species ≠ 0 := by
        rw [← heTgt]
        exact e.occurs
      apply htgtE
      calc
        (N.reaction e.representative).target e.species =
            (N.reaction f.representative).target f.species := by
          rw [← hspecies]
          exact congrFun hsame.2 e.species
        _ = 0 := by simpa [hspecies] using htgtF
    · rw [heTgt, hfTgt, hsame.2]
  · rcases e.endpoint_is_source_or_target with heSrc | heTgt <;>
      rcases f.endpoint_is_source_or_target with hfSrc | hfTgt
    · exfalso
      have hsrcE : (N.reaction e.representative).source e.species ≠ 0 := by
        rw [← heSrc]
        exact e.occurs
      have htgtE : (N.reaction e.representative).target e.species = 0 :=
        hsep e.representative e.species hsrcE
      have hsrcF : (N.reaction f.representative).source f.species ≠ 0 := by
        rw [← hfSrc]
        exact f.occurs
      apply hsrcF
      calc
        (N.reaction f.representative).source f.species =
            (N.reaction e.representative).target e.species := by
          rw [← hspecies]
          exact (congrFun hrev.2 e.species).symm
        _ = 0 := htgtE
    · rw [heSrc, hfTgt, hrev.1]
    · rw [heTgt, hfSrc, hrev.2]
    · exfalso
      have htgtF : (N.reaction f.representative).target f.species ≠ 0 := by
        rw [← hfTgt]
        exact f.occurs
      have hsrcF : (N.reaction f.representative).source f.species = 0 := by
        by_contra hne
        exact htgtF (hsep f.representative f.species hne)
      have htgtE : (N.reaction e.representative).target e.species ≠ 0 := by
        rw [← heTgt]
        exact e.occurs
      apply htgtE
      calc
        (N.reaction e.representative).target e.species =
            (N.reaction f.representative).source f.species := by
          rw [← hspecies]
          exact congrFun hrev.2 e.species
        _ = 0 := hsrcF

theorem exists_internal_opposite_species (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {r : N.R}
    (hr : α (Sum.inl r) ≠ 0) :
    ∃ t : S, (α (Sum.inl r) * N.reactionVector r t) * σ t < 0 := by
  rcases lt_or_gt_of_ne hr with haNeg | haPos
  · obtain ⟨t, ht⟩ := W.negative_reaction (Sum.inl r) haNeg
    change N.Opposes r σ t at ht
    rcases ht with ⟨hsign, hdirne⟩
    have hdir : N.reactionDirectionSign r t = - N.reactionVector r t := by
      simp [reactionDirectionSign, reactionVector_apply]
    have hvne : N.reactionVector r t ≠ 0 := by
      intro hv
      apply hdirne
      rw [hdir, hv, neg_zero]
    rcases lt_or_gt_of_ne hvne with hvneg | hvpos
    · have hdirpos : 0 < N.reactionDirectionSign r t := by rw [hdir]; linarith
      have hsneg : σ t < 0 := by
        apply sign_eq_neg_one_iff.mp
        simpa [sign_pos hdirpos] using hsign
      have hatv : 0 < α (Sum.inl r) * N.reactionVector r t :=
        mul_pos_of_neg_of_neg haNeg hvneg
      exact ⟨t, mul_neg_of_pos_of_neg hatv hsneg⟩
    · have hdirneg : N.reactionDirectionSign r t < 0 := by rw [hdir]; linarith
      have hspos : 0 < σ t := by
        apply sign_eq_one_iff.mp
        simpa [sign_neg hdirneg] using hsign
      have hatv : α (Sum.inl r) * N.reactionVector r t < 0 :=
        mul_neg_of_neg_of_pos haNeg hvpos
      exact ⟨t, mul_neg_of_neg_of_pos hatv hspos⟩
  · obtain ⟨t, ht⟩ := W.positive_reaction (Sum.inl r) haPos
    change N.Promotes r σ t at ht
    rcases ht with ⟨hsign, hdirne⟩
    have hdir : N.reactionDirectionSign r t = - N.reactionVector r t := by
      simp [reactionDirectionSign, reactionVector_apply]
    have hvne : N.reactionVector r t ≠ 0 := by
      intro hv
      apply hdirne
      rw [hdir, hv, neg_zero]
    rcases lt_or_gt_of_ne hvne with hvneg | hvpos
    · have hdirpos : 0 < N.reactionDirectionSign r t := by rw [hdir]; linarith
      have hspos : 0 < σ t := by
        apply sign_eq_one_iff.mp
        simpa [sign_pos hdirpos] using hsign
      have hatv : α (Sum.inl r) * N.reactionVector r t < 0 :=
        mul_neg_of_pos_of_neg haPos hvneg
      exact ⟨t, mul_neg_of_neg_of_pos hatv hspos⟩
    · have hdirneg : N.reactionDirectionSign r t < 0 := by rw [hdir]; linarith
      have hsneg : σ t < 0 := by
        apply sign_eq_neg_one_iff.mp
        simpa [sign_neg hdirneg] using hsign
      have hatv : 0 < α (Sum.inl r) * N.reactionVector r t := mul_pos haPos hvpos
      exact ⟨t, mul_neg_of_pos_of_neg hatv hsneg⟩

private theorem exists_causal_unit_predecessor (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    ∃ (r : N.R) (t : S),
      0 < (α (Sum.inl r) * N.reactionVector r s) * σ s ∧
      (α (Sum.inl r) * N.reactionVector r t) * σ t < 0 := by
  obtain ⟨r, hrs⟩ := exists_internal_term_same_sign N W hs
  have har : α (Sum.inl r) ≠ 0 := by
    intro h
    simp [h] at hrs
  obtain ⟨t, hrt⟩ := exists_internal_opposite_species N W har
  exact ⟨r, t, hrs, hrt⟩
private theorem exists_causal_unit_predecessor_ne (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    ∃ (r : N.R) (t : S), t ≠ s ∧ σ t ≠ 0 ∧
      0 < (α (Sum.inl r) * N.reactionVector r s) * σ s ∧
      (α (Sum.inl r) * N.reactionVector r t) * σ t < 0 := by
  obtain ⟨r, t, hrs, hrt⟩ := exists_causal_unit_predecessor N W hs
  have htσ : σ t ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hrt
    exact (lt_irrefl 0) hrt
  have hts : t ≠ s := by
    intro h
    subst t
    linarith
  exact ⟨r, t, hts, htσ, hrs, hrt⟩

/-- Canonical labeled true-SR edge selected by the sign of a nonzero reaction-vector coordinate.
The source endpoint is used for positive reactant-minus-product direction and the target endpoint for
negative direction.  This choice makes c-pair parity track sign changes in the causal orbit. -/
noncomputable def trueSREdgeOfReactionVectorNe (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) : N.TrueSREdge := by
  have hdir : N.reactionDirectionSign r s ≠ 0 := by
    have heq : N.reactionDirectionSign r s = - N.reactionVector r s := by
      simp [reactionDirectionSign, reactionVector_apply]
    rw [heq]
    exact neg_ne_zero.mpr hrs
  by_cases hp : 0 < N.reactionDirectionSign r s
  · refine {
      species := s
      reaction := N.trueReaction r
      internal := ?_
      endpoint := (N.reaction r).source
      representative := r
      representative_class := rfl
      endpoint_is_source_or_target := Or.inl rfl
      occurs := ?_ }
    · exact hrint
    · intro hz
      have hle : N.reactionDirectionSign r s ≤ 0 := by
        simp [reactionDirectionSign, hz]
      linarith
  · have hn : N.reactionDirectionSign r s < 0 := lt_of_le_of_ne (not_lt.mp hp) (hdir)
    refine {
      species := s
      reaction := N.trueReaction r
      internal := ?_
      endpoint := (N.reaction r).target
      representative := r
      representative_class := rfl
      endpoint_is_source_or_target := Or.inr rfl
      occurs := ?_ }
    · exact hrint
    · intro hz
      have hge : 0 ≤ N.reactionDirectionSign r s := by
        simp [reactionDirectionSign, hz]
      linarith

@[simp] theorem trueSREdgeOfReactionVectorNe_species (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) :
    (N.trueSREdgeOfReactionVectorNe r hrint s hrs).species = s := by
  unfold trueSREdgeOfReactionVectorNe
  split <;> rfl

@[simp] theorem trueSREdgeOfReactionVectorNe_reaction (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) :
    (N.trueSREdgeOfReactionVectorNe r hrint s hrs).reaction = N.trueReaction r := by
  unfold trueSREdgeOfReactionVectorNe
  split <;> rfl

@[simp] theorem trueSREdgeOfReactionVectorNe_rep (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) :
    (N.trueSREdgeOfReactionVectorNe r hrint s hrs).representative = r := by
  unfold trueSREdgeOfReactionVectorNe
  split <;> rfl

/-- **The SR edge label dominates the net coefficient, and the gap is exactly non-separation.**

For the edges the causal construction produces the label is the reactant coefficient when the
species is net-consumed and the product coefficient when it is net-produced, so in both cases it
is at least the absolute net coefficient, with equality precisely when the species does not
occur on the other side of the reaction.

This settles the direction of the mismatch discussed in
`CRNT/Examples/TrueSRCounterexample.lean`, and it is the reason the true-SR argument cannot be
carried out in net coefficients alone: the strict cyclic gain derived from `InKerL α` lives in
`|reactionVector|`, the `SCycle` identity lives in `coeff`, and since `coeff ≥ |reactionVector|`
on *both* the left and the right edges of a cycle, neither inequality transfers to the other
side.  Multiplying the gain around the cycle gives `∏ L_rv < ∏ R_rv`, which together with
`∏ L_coeff = ∏ R_coeff` and `coeff ≥ rv` throughout yields no contradiction.  Equality — that
is, `ReactantProductSeparated` — is what collapses the two into one quantity. -/
theorem abs_reactionVector_le_trueSREdge_coeff (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) :
    |N.reactionVector r s| ≤
      ((N.trueSREdgeOfReactionVectorNe r hrint s hrs).coeff : ℝ) := by
  have heq : N.reactionDirectionSign r s = - N.reactionVector r s := by
    simp [reactionDirectionSign, reactionVector_apply]
  unfold trueSREdgeOfReactionVectorNe TrueSREdge.coeff
  split
  · -- net-consumed: the label is the reactant coefficient
    rename_i hp
    have hneg : N.reactionVector r s < 0 := by
      rw [heq] at hp; linarith
    rw [abs_of_neg hneg, reactionVector_apply]
    have : (0 : ℝ) ≤ ((N.reaction r).target s : ℝ) := by positivity
    push_cast
    linarith
  · -- net-produced: the label is the product coefficient
    rename_i hp
    have hpos : 0 < N.reactionVector r s := by
      rw [heq] at hp
      rcases lt_trichotomy (N.reactionVector r s) 0 with h | h | h
      · exact absurd (by linarith : (0:ℝ) < -N.reactionVector r s) hp
      · exact absurd h hrs
      · exact h
    rw [abs_of_pos hpos, reactionVector_apply]
    have : (0 : ℝ) ≤ ((N.reaction r).source s : ℝ) := by positivity
    push_cast
    linarith

/-- Under separation the net coefficient of an edge is its label, so the two s-cycle conditions
coincide.  This shows the `SCycleNet` variant is a conservative reading of the published
s-cycle condition: it agrees with `SCycle` on exactly the networks Shinar--Feinberg consider. -/
theorem netCoeff_eq_coeff_of_separated (N : Network S)
    (hsep : N.ReactantProductSeparated) (e : N.TrueSREdge) :
    e.netCoeff = (e.coeff : ℝ) := by
  have h := N.edge_coeff_eq_abs_reactionVector hsep e
  have hrv : N.reactionVector e.representative e.species =
      ((N.reaction e.representative).target e.species : ℝ)
        - ((N.reaction e.representative).source e.species : ℝ) := reactionVector_apply ..
  rw [TrueSREdge.netCoeff, ← hrv, ← h]

/-- The two s-cycle conditions agree under reactant/product separation. -/
theorem TrueSRCycle.sCycleNet_iff_sCycle_of_separated (N : Network S)
    (hsep : N.ReactantProductSeparated) {n : ℕ} (C : N.TrueSRCycle n) :
    C.SCycleNet ↔ C.SCycle := by
  unfold TrueSRCycle.SCycleNet TrueSRCycle.SCycle
  rw [Finset.prod_congr rfl (fun i _ => N.netCoeff_eq_coeff_of_separated hsep (C.leftEdge i)),
    Finset.prod_congr rfl (fun i _ => N.netCoeff_eq_coeff_of_separated hsep (C.rightEdge i))]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem trueSREdge_sameEndpoint_iff_direction_mul_pos (N : Network S) (r : N.R) (hr : ¬ N.IsFlowChannel r) (s t : S)
    (hs : N.reactionVector r s ≠ 0) (ht : N.reactionVector r t ≠ 0) :
    (N.trueSREdgeOfReactionVectorNe r hr s hs).endpoint =
      (N.trueSREdgeOfReactionVectorNe r hr t ht).endpoint ↔
      0 < N.reactionDirectionSign r s * N.reactionDirectionSign r t := by
  have hds : N.reactionDirectionSign r s ≠ 0 := by
    rw [show N.reactionDirectionSign r s = - N.reactionVector r s by
      simp [reactionDirectionSign, reactionVector_apply]]
    exact neg_ne_zero.mpr hs
  have hdt : N.reactionDirectionSign r t ≠ 0 := by
    rw [show N.reactionDirectionSign r t = - N.reactionVector r t by
      simp [reactionDirectionSign, reactionVector_apply]]
    exact neg_ne_zero.mpr ht
  have hst : (N.reaction r).source ≠ (N.reaction r).target := by
    intro h
    apply hs
    simp [reactionVector_apply, h]
  by_cases hsp : 0 < N.reactionDirectionSign r s
  · by_cases htp : 0 < N.reactionDirectionSign r t
    · simp [trueSREdgeOfReactionVectorNe, hsp, htp, mul_pos hsp htp]
    · have htn : N.reactionDirectionSign r t < 0 := lt_of_le_of_ne (not_lt.mp htp) hdt
      simp [trueSREdgeOfReactionVectorNe, hsp, htp, hst,
        not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsp.le htn.le)]
  · have hsn : N.reactionDirectionSign r s < 0 := lt_of_le_of_ne (not_lt.mp hsp) hds
    by_cases htp : 0 < N.reactionDirectionSign r t
    · simp [trueSREdgeOfReactionVectorNe, hsp, htp, Ne.symm hst,
        not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hsn.le htp.le)]
    · have htn : N.reactionDirectionSign r t < 0 := lt_of_le_of_ne (not_lt.mp htp) hdt
      simp [trueSREdgeOfReactionVectorNe, hsp, htp, mul_pos_of_neg_of_neg hsn htn]

@[simp] theorem trueSREdge_endpoint_source_iff (N : Network S)
    (r : N.R) (hrint : ¬ N.IsFlowChannel r) (s : S)
    (hrs : N.reactionVector r s ≠ 0) :
    (N.trueSREdgeOfReactionVectorNe r hrint s hrs).endpoint = (N.reaction r).source ↔
      0 < N.reactionDirectionSign r s := by
  unfold trueSREdgeOfReactionVectorNe
  split_ifs with h
  · simp [h]
  · simp only
    constructor
    · intro heq
      have hst : (N.reaction r).source s = (N.reaction r).target s := (congrFun heq s).symm
      exfalso
      apply hrs
      simp [reactionVector_apply, hst]
    · exact fun hp => (h hp).elim



end Network
end CRNT
