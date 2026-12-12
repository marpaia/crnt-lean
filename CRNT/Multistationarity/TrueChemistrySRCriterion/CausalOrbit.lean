import CRNT.Multistationarity.TrueChemistrySRCriterion.SignCausality

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]
open scoped BigOperators

/-! ### Finite causal orbit

Choosing one same-sign internal contribution at each active species and one opposite-sign
species at each active reaction gives an alternating self-map.  Finiteness forces a periodic
active species; its minimal period is even and at least four.  This is the simple-cycle seed
needed before translating the causal orbit to labeled true-SR edges. -/

private abbrev ActiveSpecies (σ : S → ℝ) := {s : S // σ s ≠ 0}

/-- Active original reactions that are genuine internal true-chemistry channels. -/
abbrev ActiveTrueInternalReaction (N : Network S) (α : N.fullyOpen.R → ℝ) :=
  {r : N.R // α (Sum.inl r) ≠ 0 ∧ ¬ N.IsFlowChannel r}

/-- Choose a genuine internal reaction contributing with the same sign as an active species. -/
noncomputable def trueInternalCauseReaction (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    N.ActiveTrueInternalReaction α := by
  let hex := N.exists_true_internal_term_same_sign hflow W s.2
  exact ⟨Classical.choose hex,
    ⟨by
      intro hz
      have hp := (Classical.choose_spec hex).2
      rw [hz, zero_mul, zero_mul] at hp
      linarith,
    (Classical.choose_spec hex).1⟩⟩

/-- The selected true-internal causal reaction has a strictly same-sign contribution. -/
theorem trueInternalCauseReaction_pos (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    0 < (α (Sum.inl (N.trueInternalCauseReaction hflow W s).1) *
      N.reactionVector (N.trueInternalCauseReaction hflow W s).1 s.1) * σ s.1 := by
  unfold trueInternalCauseReaction
  simp only
  exact (Classical.choose_spec (N.exists_true_internal_term_same_sign hflow W s.2)).2

/-- Every reaction chosen as a causal cause carries a nonzero witness coefficient, so its
absolute value is a legitimate positive weight.  This is the `a` of the cyclic gain: the weights
in the Shinar--Feinberg source inequalities are the `|α R|`, and the causal selection guarantees
they are strictly positive along a causal cycle. -/
theorem abs_alpha_trueInternalCauseReaction_pos (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    0 < |α (Sum.inl (N.trueInternalCauseReaction hflow W s).1)| := by
  have hp := N.trueInternalCauseReaction_pos hflow W s
  have hne : α (Sum.inl (N.trueInternalCauseReaction hflow W s).1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_mul] at hp
    exact lt_irrefl 0 hp
  exact abs_pos.mpr hne

private abbrev ActiveReaction (N : Network S) (α : N.fullyOpen.R → ℝ) :=
  {r : N.R // α (Sum.inl r) ≠ 0}

private noncomputable def causeReaction (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    ActiveReaction N α :=
  let hex := exists_internal_term_same_sign N W s.2
  ⟨Classical.choose hex, fun h => by
    have hp := Classical.choose_spec hex
    rw [h, zero_mul, zero_mul] at hp
    linarith⟩

private theorem causeReaction_pos (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    0 < (α (Sum.inl (causeReaction N W s).1) *
      N.reactionVector (causeReaction N W s).1 s.1) * σ s.1 := by
  unfold causeReaction
  simp only
  exact Classical.choose_spec (exists_internal_term_same_sign N W s.2)

private noncomputable def oppositeSpecies (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (r : ActiveReaction N α) :
    ActiveSpecies σ :=
  let hex := exists_internal_opposite_species N W r.2
  ⟨Classical.choose hex, fun h => by
    have hn := Classical.choose_spec hex
    rw [h, mul_zero] at hn
    linarith⟩

private theorem oppositeSpecies_neg (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (r : ActiveReaction N α) :
    (α (Sum.inl r.1) * N.reactionVector r.1 (oppositeSpecies N W r).1) *
      σ (oppositeSpecies N W r).1 < 0 := by
  unfold oppositeSpecies
  simp only
  exact Classical.choose_spec (exists_internal_opposite_species N W r.2)


/-- Opposite-sign species selected from a genuine internal causal reaction. -/
noncomputable def trueInternalOppositeSpecies (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (r : N.ActiveTrueInternalReaction α) : ActiveSpecies σ :=
  N.oppositeSpecies W ⟨r.1, r.2.1⟩

/-- The selected opposite species has a strictly opposite-sign contribution. -/
theorem trueInternalOppositeSpecies_neg (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (r : N.ActiveTrueInternalReaction α) :
    (α (Sum.inl r.1) * N.reactionVector r.1 (N.trueInternalOppositeSpecies W r).1) *
      σ (N.trueInternalOppositeSpecies W r).1 < 0 := by
  exact N.oppositeSpecies_neg W ⟨r.1, r.2.1⟩

/-- Species-to-species causal step using only genuine internal true-chemistry reactions. -/
noncomputable def trueInternalCausalSpeciesStep (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) : ActiveSpecies σ → ActiveSpecies σ :=
  fun s => N.trueInternalOppositeSpecies W (N.trueInternalCauseReaction hflow W s)

/-- A true-internal causal species step never fixes an active species. -/
theorem trueInternalCausalSpeciesStep_ne (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    N.trueInternalCausalSpeciesStep hflow W s ≠ s := by
  intro h
  have hp := N.trueInternalCauseReaction_pos hflow W s
  have hn := N.trueInternalOppositeSpecies_neg W (N.trueInternalCauseReaction hflow W s)
  have hv := congrArg Subtype.val h
  have hv' : (N.trueInternalOppositeSpecies W (N.trueInternalCauseReaction hflow W s) : S) = s := by
    simpa [trueInternalCausalSpeciesStep] using hv
  rw [hv'] at hn
  linarith

/-- An edge of the full internal sign-causality graph: an internal reaction contributes with
the sign of `s` and with the opposite sign at `t`. Keeping all such edges is essential when
choosing a source component; a source of one arbitrary choice function need not be a source in
the full graph. -/
def TrueInternalCausalEdge (N : Network S) (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s t : ActiveSpecies σ) : Prop :=
  ∃ r : N.ActiveTrueInternalReaction α,
    0 < (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 ∧
    (α (Sum.inl r.1) * N.reactionVector r.1 t.1) * σ t.1 < 0

/-- Vertices of the bipartite sign-causality graph for a witness: active species and active
internal reactions. -/
abbrev TrueInternalSignCausalVertex (N : Network S)
    (α : N.fullyOpen.R → ℝ) (σ : S → ℝ) :=
  ActiveSpecies σ ⊕ N.ActiveTrueInternalReaction α

/-- The directed bipartite sign-causality graph. An edge from a species to a reaction records
a negative signed flux term; an edge from a reaction to a species records a positive one. -/
def TrueInternalSignCausalEdge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (u v : N.TrueInternalSignCausalVertex α σ) : Prop :=
  match u, v with
  | Sum.inl s, Sum.inr r =>
      (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 < 0
  | Sum.inr r, Sum.inl s =>
      0 < (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The true-reaction class of an active internal channel, retaining the proof that the class is
internal. -/
noncomputable def trueInternalReactionClass (N : Network S)
    {α : N.fullyOpen.R → ℝ}
    (r : N.ActiveTrueInternalReaction α) : N.InternalTrueReaction :=
  ⟨N.trueReaction r.1, r.2.2⟩

/-- Internal true-reaction classes represented by at least one active original channel. -/
abbrev ActiveTrueInternalReactionClass (N : Network S)
    (α : N.fullyOpen.R → ℝ) :=
  {ρ : N.InternalTrueReaction //
    ∃ r : N.ActiveTrueInternalReaction α, N.trueInternalReactionClass r = ρ}

/-- Vertices of the quotient sign-causality graph: active species and active true-reaction
classes. -/
abbrev TrueInternalQuotientVertex (N : Network S)
    (α : N.fullyOpen.R → ℝ) (σ : S → ℝ) :=
  ActiveSpecies σ ⊕ N.ActiveTrueInternalReactionClass α

/-- Collapsing parallel and reverse channels into one reaction vertex retains an edge whenever
some active representative supplies the corresponding signed-flux term. -/
def TrueInternalQuotientCausalEdge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (u v : N.TrueInternalQuotientVertex α σ) : Prop :=
  match u, v with
  | Sum.inl s, Sum.inr ρ =>
      ∃ r : N.ActiveTrueInternalReaction α,
        N.trueInternalReactionClass r = ρ.1 ∧
        (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 < 0
  | Sum.inr ρ, Sum.inl s =>
      ∃ r : N.ActiveTrueInternalReaction α,
        N.trueInternalReactionClass r = ρ.1 ∧
        0 < (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- Map one active channel reaction vertex into its quotient true-reaction class. -/
noncomputable def activeTrueInternalReactionClassVertex (N : Network S)
    {α : N.fullyOpen.R → ℝ}
    (r : N.ActiveTrueInternalReaction α) : N.ActiveTrueInternalReactionClass α :=
  ⟨N.trueInternalReactionClass r, ⟨r, rfl⟩⟩

/-- Lift a quotient source back to the original-channel sign-causality graph. -/
noncomputable def liftTrueInternalQuotientSource (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalQuotientVertex α σ)) :
    Finset (N.TrueInternalSignCausalVertex α σ) := by
  classical
  exact Finset.univ.filter (fun v =>
    match v with
    | Sum.inl s => Sum.inl s ∈ T
    | Sum.inr r => Sum.inr (N.activeTrueInternalReactionClassVertex r) ∈ T)

@[simp] theorem mem_liftTrueInternalQuotientSource_species (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalQuotientVertex α σ)) (s : ActiveSpecies σ) :
    Sum.inl s ∈ N.liftTrueInternalQuotientSource T ↔ Sum.inl s ∈ T := by
  simp [liftTrueInternalQuotientSource]

@[simp] theorem mem_liftTrueInternalQuotientSource_reaction (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalQuotientVertex α σ))
    (r : N.ActiveTrueInternalReaction α) :
    Sum.inr r ∈ N.liftTrueInternalQuotientSource T ↔
      Sum.inr (N.activeTrueInternalReactionClassVertex r) ∈ T := by
  simp [liftTrueInternalQuotientSource]

/-- The chosen causal species step is one edge in the full sign-causality graph. -/
theorem trueInternalCausalEdge_step (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    N.TrueInternalCausalEdge hflow W s (N.trueInternalCausalSpeciesStep hflow W s) := by
  exact ⟨N.trueInternalCauseReaction hflow W s,
    N.trueInternalCauseReaction_pos hflow W s,
    N.trueInternalOppositeSpecies_neg W (N.trueInternalCauseReaction hflow W s)⟩

theorem signProduct_causal_iff {a b c x y : ℝ}
    (hp : 0 < (a*b)*x) (hn : (a*c)*y < 0) :
    (0 < b*c ↔ x*y < 0) := by
  have hp' : 0 < a * (b*x) := by simpa [mul_assoc] using hp
  have hn' : a * (c*y) < 0 := by simpa [mul_assoc] using hn
  have hh : (a * (b*x)) * (a * (c*y)) < 0 := mul_neg_of_pos_of_neg hp' hn'
  have ha2 : 0 ≤ a^2 := sq_nonneg a
  have hq : (b*c) * (x*y) < 0 := by nlinarith [hh]
  rcases mul_neg_iff.mp hq with h | h
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · constructor <;> intro hz <;> linarith [h.1, h.2]

/-- Left labeled true-SR edge of one genuine internal causal step. -/
noncomputable def trueInternalCausalLeftEdge (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) : N.TrueSREdge := by
  let r := N.trueInternalCauseReaction hflow W s
  apply N.trueSREdgeOfReactionVectorNe r.1 r.2.2 s.1
  intro hz
  have hp := N.trueInternalCauseReaction_pos hflow W s
  rw [hz, mul_zero, zero_mul] at hp
  exact lt_irrefl 0 hp

/-- Right labeled true-SR edge of one genuine internal causal step. -/
noncomputable def trueInternalCausalRightEdge (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) : N.TrueSREdge := by
  let r := N.trueInternalCauseReaction hflow W s
  let t := N.trueInternalOppositeSpecies W r
  apply N.trueSREdgeOfReactionVectorNe r.1 r.2.2 t.1
  intro hz
  have hn := N.trueInternalOppositeSpecies_neg W r
  rw [hz, mul_zero, zero_mul] at hn
  exact lt_irrefl 0 hn

@[simp] theorem trueInternalCausalLeftEdge_species (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    (N.trueInternalCausalLeftEdge hflow W s).species = s.1 := by
  unfold trueInternalCausalLeftEdge
  simp

@[simp] theorem trueInternalCausalRightEdge_species (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    (N.trueInternalCausalRightEdge hflow W s).species =
      (N.trueInternalCausalSpeciesStep hflow W s).1 := by
  unfold trueInternalCausalRightEdge trueInternalCausalSpeciesStep
  simp

@[simp] theorem trueInternalCausalEdges_reaction (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    (N.trueInternalCausalLeftEdge hflow W s).reaction =
      (N.trueInternalCausalRightEdge hflow W s).reaction := by
  unfold trueInternalCausalLeftEdge trueInternalCausalRightEdge
  simp

theorem trueInternalCausalEdges_cPair_iff_signChange (N : Network S) (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : {s : S // σ s ≠ 0}) :
    (N.trueInternalCausalLeftEdge hflow W s).CPair
      (N.trueInternalCausalRightEdge hflow W s) ↔
      σ s.1 * σ (N.trueInternalCausalSpeciesStep hflow W s).1 < 0 := by
  let r := N.trueInternalCauseReaction hflow W s
  let t := N.trueInternalOppositeSpecies W r
  have hrs : N.reactionVector r.1 s.1 ≠ 0 := by
    intro hz
    have hp := N.trueInternalCauseReaction_pos hflow W s
    rw [hz, mul_zero, zero_mul] at hp
    exact lt_irrefl 0 hp
  have hrt : N.reactionVector r.1 t.1 ≠ 0 := by
    intro hz
    have hn := N.trueInternalOppositeSpecies_neg W r
    rw [hz, mul_zero, zero_mul] at hn
    exact lt_irrefl 0 hn
  have hp := N.trueInternalCauseReaction_pos hflow W s
  have hn := N.trueInternalOppositeSpecies_neg W r
  have hsign := signProduct_causal_iff hp hn
  have hdir : N.reactionDirectionSign r.1 s.1 * N.reactionDirectionSign r.1 t.1 =
      N.reactionVector r.1 s.1 * N.reactionVector r.1 t.1 := by
    simp [reactionDirectionSign, reactionVector_apply]
    ring
  unfold TrueSREdge.CPair
  rw [and_iff_right (N.trueInternalCausalEdges_reaction hflow W s)]
  unfold trueInternalCausalLeftEdge trueInternalCausalRightEdge
  rw [N.trueSREdge_sameEndpoint_iff_direction_mul_pos r.1 r.2.2 s.1 t.1 hrs hrt]
  rw [hdir]
  simpa [r, t, trueInternalCausalSpeciesStep] using hsign

private theorem opposite_cause_ne (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    oppositeSpecies N W (causeReaction N W s) ≠ s := by
  intro h
  have hp := causeReaction_pos N W s
  have hn := oppositeSpecies_neg N W (causeReaction N W s)
  have hv := congrArg Subtype.val h
  rw [hv] at hn
  linarith

private noncomputable def causalStep (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ActiveSpecies σ ⊕ ActiveReaction N α → ActiveSpecies σ ⊕ ActiveReaction N α
  | Sum.inl s => Sum.inr (causeReaction N W s)
  | Sum.inr r => Sum.inl (oppositeSpecies N W r)

@[simp] private theorem causalStep_species (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    causalStep N W (Sum.inl s) = Sum.inr (causeReaction N W s) := rfl

@[simp] private theorem causalStep_reaction (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (r : ActiveReaction N α) :
    causalStep N W (Sum.inr r) = Sum.inl (oppositeSpecies N W r) := rfl

private theorem causalStep_sq_species_ne (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) :
    (causalStep N W)^[2] (Sum.inl s) ≠ Sum.inl s := by
  simp [Function.iterate_succ_apply, opposite_cause_ne N W s]

theorem exists_periodic_point_finite {A : Type*} [Fintype A] [Nonempty A]
    (f : A → A) : ∃ x : A, x ∈ Function.periodicPts f := by
  classical
  let x0 : A := Classical.choice inferInstance
  obtain ⟨m, n, hmn, hne⟩ : ∃ m n : ℕ, f^[m] x0 = f^[n] x0 ∧ m ≠ n := by
    simpa [Function.Injective] using not_injective_infinite_finite (fun k : ℕ => f^[k] x0)
  rcases lt_or_gt_of_ne hne with hmnlt | hmnlt
  · let y := f^[m] x0
    have hper : Function.IsPeriodicPt f (n - m) y := by
      unfold Function.IsPeriodicPt Function.IsFixedPt y
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmnlt.le]
      exact hmn.symm
    exact ⟨y, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hmnlt) hper⟩
  · let y := f^[n] x0
    have hper : Function.IsPeriodicPt f (m - n) y := by
      unfold Function.IsPeriodicPt Function.IsFixedPt y
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmnlt.le]
      exact hmn
    exact ⟨y, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hmnlt) hper⟩


/-- The repaired causal graph has a periodic active-species orbit of length at least two.  The
remaining true-SR step is to quotient any repeated true-reaction vertex and extract a simple cycle. -/
theorem exists_periodic_trueInternalCausalSpecies (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ s : ActiveSpecies σ,
      s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W) ∧
      2 ≤ Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s := by
  classical
  letI : Nonempty (ActiveSpecies σ) := by
    by_contra h
    have hall : ∀ s : S, σ s = 0 := by
      intro s
      by_contra hs
      exact h ⟨⟨s, hs⟩⟩
    apply W.sigma_ne
    funext s
    exact hall s
  obtain ⟨s, hsper⟩ := exists_periodic_point_finite (N.trueInternalCausalSpeciesStep hflow W)
  refine ⟨s, hsper, ?_⟩
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts hsper
  have hne1 : Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s ≠ 1 := by
    intro h1
    have hfix := Function.iterate_minimalPeriod
      (f := N.trueInternalCausalSpeciesStep hflow W) (x := s)
    rw [h1, Function.iterate_one] at hfix
    exact N.trueInternalCausalSpeciesStep_ne hflow W s hfix
  omega

private theorem activeSpecies_nonempty (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) : Nonempty (ActiveSpecies σ) := by
  by_contra h
  have hall : ∀ s : S, σ s = 0 := by
    intro s
    by_contra hs
    exact h ⟨⟨s, hs⟩⟩
  apply W.sigma_ne
  funext s
  exact hall s

/-- A finite nonempty source strongly connected component exists in the full bipartite
sign-causality graph. This preserves reaction vertices, which is necessary for the source-block
decomposition. -/
theorem exists_trueInternalSignCausalSource (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ T : Finset (N.TrueInternalSignCausalVertex α σ), T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ T,
        Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b) ∧
      (∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T) := by
  classical
  letI : Nonempty (ActiveSpecies σ) := N.activeSpecies_nonempty W
  letI : Nonempty (N.TrueInternalSignCausalVertex α σ) :=
    ⟨Sum.inl (Classical.choice inferInstance)⟩
  exact CRNT.exists_finite_source (N.TrueInternalSignCausalEdge W)

/-- Original reaction channels whose active true-internal reaction vertex lies in a chosen
bipartite source. -/
noncomputable def trueInternalSignSourceReactions (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalSignCausalVertex α σ)) : Finset N.R := by
  classical
  exact Finset.univ.filter (fun r =>
    ∃ r' : N.ActiveTrueInternalReaction α, r'.1 = r ∧ Sum.inr r' ∈ T)

/-- At a species vertex of a sign-causality source, the strict flux inequality remains strict
when restricted to reaction vertices in that source. Positive terms outside the source would
be incoming graph edges, while flow-channel terms are nonpositive by strong concordance. -/
theorem internal_flux_mul_sigma_pos_on_trueInternalSignSourceReactions
    (N : Network S) (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    {s : ActiveSpecies σ} (hs : Sum.inl s ∈ T) :
    0 < ∑ r ∈ N.trueInternalSignSourceReactions (α := α) (σ := σ) T,
      (α (Sum.inl r) * N.reactionVector r s.1) * σ s.1 := by
  apply N.internal_flux_mul_sigma_pos_on_finset W s.2 _ ?_
  intro r hr
  have hrA : r ∉ N.trueInternalSignSourceReactions (α := α) (σ := σ) T :=
    (Finset.mem_sdiff.mp hr).2
  simp only [trueInternalSignSourceReactions, Finset.mem_filter,
    Finset.mem_univ, true_and] at hrA
  by_cases hrflow : N.IsFlowChannel r
  · exact original_flow_term_nonpos N hflow W hrflow s.1
  · by_cases hα : α (Sum.inl r) = 0
    · simp [hα]
    · let r' : N.ActiveTrueInternalReaction α := ⟨r, ⟨hα, hrflow⟩⟩
      by_contra hnot
      have hpos : 0 < (α (Sum.inl r) * N.reactionVector r s.1) * σ s.1 :=
        lt_of_not_ge hnot
      have hedge : N.TrueInternalSignCausalEdge W (Sum.inr r') (Sum.inl s) := by
        exact hpos
      have hin : Sum.inr r' ∈ T := hsource _ _ hedge hs
      exact hrA ⟨r', rfl, hin⟩

/-- Every nonempty sign-causality source contains both a species vertex and a reaction vertex.
The witness supplies a causal unit at either endpoint, and source closure keeps its neighboring
vertex inside the component. -/
theorem trueInternalSignSource_has_both_vertex_kinds (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hne : T.Nonempty)
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T) :
    (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T) := by
  classical
  obtain ⟨v, hv⟩ := hne
  rcases v with s | r
  · constructor
    · exact ⟨s, hv⟩
    · let r := N.trueInternalCauseReaction hflow W s
      have hp := N.trueInternalCauseReaction_pos hflow W s
      have hedge : N.TrueInternalSignCausalEdge W (Sum.inr r) (Sum.inl s) := hp
      exact ⟨r, hsource _ _ hedge hv⟩
  · constructor
    · let s := N.trueInternalOppositeSpecies W r
      have hn := N.trueInternalOppositeSpecies_neg W r
      have hedge : N.TrueInternalSignCausalEdge W (Sum.inl s) (Sum.inr r) := hn
      exact ⟨s, hsource _ _ hedge hv⟩
    · exact ⟨r, hv⟩

/-- Package the finite sign-causality source together with its nonempty species and reaction
parts and the strict localized source inequalities. -/
theorem exists_trueInternalSignCausalSource_data (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ T : Finset (N.TrueInternalSignCausalVertex α σ),
      T.Nonempty ∧
      (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T) ∧
      (∀ a ∈ T, ∀ b ∈ T,
        Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b) ∧
      (∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T) ∧
      (∀ s : ActiveSpecies σ, Sum.inl s ∈ T →
        0 < ∑ r ∈ N.trueInternalSignSourceReactions (α := α) (σ := σ) T,
          (α (Sum.inl r) * N.reactionVector r s.1) * σ s.1) := by
  obtain ⟨T, hne, hscc, hsource⟩ := N.exists_trueInternalSignCausalSource W
  have hparts := N.trueInternalSignSource_has_both_vertex_kinds
    hflow W T hne hsource
  refine ⟨T, hne, hparts.1, hparts.2, hscc, hsource, ?_⟩
  intro s hs
  exact N.internal_flux_mul_sigma_pos_on_trueInternalSignSourceReactions
    hflow W T hsource hs

/-- A finite source can be formed after quotienting parallel and reverse channels into their
true-reaction classes. Lifting that source to every active representative preserves predecessor
closure, so the already-established strict source inequalities remain available. -/
theorem exists_trueInternalQuotientSignCausalSource_data (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ T : Finset (N.TrueInternalQuotientVertex α σ),
      T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ T,
        Relation.ReflTransGen (N.TrueInternalQuotientCausalEdge W) a b) ∧
      (∀ a b, N.TrueInternalQuotientCausalEdge W a b → b ∈ T → a ∈ T) ∧
      (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T) ∧
      (∀ s : ActiveSpecies σ, Sum.inl s ∈ T →
        0 < ∑ r ∈ N.trueInternalSignSourceReactions
            (α := α) (σ := σ) (N.liftTrueInternalQuotientSource T),
          (α (Sum.inl r) * N.reactionVector r s.1) * σ s.1) := by
  classical
  letI : Nonempty (ActiveSpecies σ) := N.activeSpecies_nonempty W
  letI : Nonempty (N.TrueInternalQuotientVertex α σ) :=
    ⟨Sum.inl (Classical.choice inferInstance)⟩
  obtain ⟨T, hne, hscc, hsource⟩ :=
    CRNT.exists_finite_source (N.TrueInternalQuotientCausalEdge W)
  let U := N.liftTrueInternalQuotientSource T
  have hUne : U.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    cases v with
    | inl s => exact ⟨Sum.inl s, (N.mem_liftTrueInternalQuotientSource_species T s).2 hv⟩
    | inr q =>
        obtain ⟨r, hr⟩ := q.2
        have hq : N.activeTrueInternalReactionClassVertex r = q := Subtype.ext hr
        exact ⟨Sum.inr r, (N.mem_liftTrueInternalQuotientSource_reaction T r).2
          (by simpa [hq] using hv)⟩
  have hUsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ U → a ∈ U := by
    intro a b hab hb
    cases a with
    | inl s =>
        cases b with
        | inl t => simp [TrueInternalSignCausalEdge] at hab
        | inr r =>
            have htarget : Sum.inr (N.activeTrueInternalReactionClassVertex r) ∈ T :=
              (N.mem_liftTrueInternalQuotientSource_reaction T r).1 hb
            have hqedge : N.TrueInternalQuotientCausalEdge W (Sum.inl s)
                (Sum.inr (N.activeTrueInternalReactionClassVertex r)) := by
              exact ⟨r, rfl, hab⟩
            have hsT := hsource _ _ hqedge htarget
            exact (N.mem_liftTrueInternalQuotientSource_species T s).2 hsT
    | inr r =>
        cases b with
        | inl s =>
            have htarget : Sum.inl s ∈ T :=
              (N.mem_liftTrueInternalQuotientSource_species T s).1 hb
            have hqedge : N.TrueInternalQuotientCausalEdge W
                (Sum.inr (N.activeTrueInternalReactionClassVertex r)) (Sum.inl s) := by
              exact ⟨r, rfl, hab⟩
            have hrT := hsource _ _ hqedge htarget
            exact (N.mem_liftTrueInternalQuotientSource_reaction T r).2 hrT
        | inr q => simp [TrueInternalSignCausalEdge] at hab
  have hparts := N.trueInternalSignSource_has_both_vertex_kinds hflow W U hUne hUsource
  have hspecies : ∃ s : ActiveSpecies σ, Sum.inl s ∈ T := by
    obtain ⟨s, hs⟩ := hparts.1
    exact ⟨s, (N.mem_liftTrueInternalQuotientSource_species T s).1 hs⟩
  have hreaction : ∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T := by
    obtain ⟨r, hr⟩ := hparts.2
    exact ⟨N.activeTrueInternalReactionClassVertex r,
      (N.mem_liftTrueInternalQuotientSource_reaction T r).1 hr⟩
  refine ⟨T, hne, hscc, hsource, hspecies, hreaction, ?_⟩
  intro s hs
  exact N.internal_flux_mul_sigma_pos_on_trueInternalSignSourceReactions
    hflow W U hUsource ((N.mem_liftTrueInternalQuotientSource_species T s).2 hs)

theorem exists_first_step_of_reflTransGen {V : Type*} {E : V → V → Prop}
    {a b : V} (h : Relation.ReflTransGen E a b) (hne : a ≠ b) :
    ∃ c, E a c ∧ Relation.ReflTransGen E c b := by
  rcases Relation.ReflTransGen.cases_head h with hab | ⟨c, hac, hcb⟩
  · exact (hne hab).elim
  · exact ⟨c, hac, hcb⟩

private theorem trueInternalQuotientCausalEdge_irrefl (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (v : N.TrueInternalQuotientVertex α σ) :
    ¬ N.TrueInternalQuotientCausalEdge W v v := by
  cases v <;> exact id

private def trueInternalQuotientVertexIsSpecies (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} :
    N.TrueInternalQuotientVertex α σ → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private theorem trueInternalQuotientCausalEdge_flips_kind (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {a b : N.TrueInternalQuotientVertex α σ}
    (h : N.TrueInternalQuotientCausalEdge W a b) :
    N.trueInternalQuotientVertexIsSpecies b = !N.trueInternalQuotientVertexIsSpecies a := by
  cases a <;> cases b <;> simp_all [TrueInternalQuotientCausalEdge,
    trueInternalQuotientVertexIsSpecies]

private theorem exists_trueInternalQuotientSource_successor (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalQuotientVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalQuotientCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalQuotientCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T))
    (v : N.TrueInternalQuotientVertex α σ) (hv : v ∈ T) :
    ∃ w, w ∈ T ∧ N.TrueInternalQuotientCausalEdge W v w := by
  let target : N.TrueInternalQuotientVertex α σ :=
    match v with
    | Sum.inl _ => Sum.inr hparts.2.choose
    | Sum.inr _ => Sum.inl hparts.1.choose
  have htarget : target ∈ T := by
    cases v with
    | inl s => exact hparts.2.choose_spec
    | inr r => exact hparts.1.choose_spec
  have hvne : v ≠ target := by cases v <;> simp [target]
  obtain ⟨w, hvw, hwt⟩ := exists_first_step_of_reflTransGen
    (hscc v hv target htarget) hvne
  exact ⟨w, CRNT.source_closed_under_predecessors hsource hwt htarget, hvw⟩

private noncomputable def trueInternalQuotientSourceStep (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalQuotientVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalQuotientCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalQuotientCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T)) :
    {v : N.TrueInternalQuotientVertex α σ // v ∈ T} →
      {v : N.TrueInternalQuotientVertex α σ // v ∈ T} := by
  classical
  intro v
  let hout := N.exists_trueInternalQuotientSource_successor
    W T hscc hsource hparts v.1 v.2
  exact ⟨Classical.choose hout, (Classical.choose_spec hout).1⟩

private theorem trueInternalQuotientSourceStep_edge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalQuotientVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalQuotientCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalQuotientCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T))
    (v : {v : N.TrueInternalQuotientVertex α σ // v ∈ T}) :
    N.TrueInternalQuotientCausalEdge W v.1
      (N.trueInternalQuotientSourceStep W T hscc hsource hparts v).1 := by
  exact (Classical.choose_spec
    (N.exists_trueInternalQuotientSource_successor W T hscc hsource hparts v.1 v.2)).2

/-- The quotient source has a simple directed cycle, so no true-reaction class repeats along
that cycle. This addresses the channel-versus-class distinction before applying SR-cycle facts. -/
theorem exists_simple_directed_cycle_in_trueInternalQuotientSource (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalQuotientVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalQuotientCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalQuotientCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReactionClass α, Sum.inr r ∈ T)) :
    ∃ p : ℕ, 2 ≤ p ∧ Even p ∧
      ∃ c : Fin p → N.TrueInternalQuotientVertex α σ,
        Function.Injective c ∧ (∀ i, c i ∈ T) ∧
        (∀ i, N.TrueInternalQuotientCausalEdge W (c i) (c (finRotate p i))) := by
  classical
  let f := N.trueInternalQuotientSourceStep W T hscc hsource hparts
  letI : Nonempty {v : N.TrueInternalQuotientVertex α σ // v ∈ T} :=
    ⟨⟨Sum.inl hparts.1.choose, hparts.1.choose_spec⟩⟩
  obtain ⟨x, hxper⟩ := exists_periodic_point_finite f
  let p := Function.minimalPeriod f x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hxper
  have hkind : ∀ k : ℕ,
      N.trueInternalQuotientVertexIsSpecies (f^[k] x).1 =
        if k % 2 = 0 then N.trueInternalQuotientVertexIsSpecies x.1
        else !N.trueInternalQuotientVertexIsSpecies x.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hflip := N.trueInternalQuotientCausalEdge_flips_kind W
          (N.trueInternalQuotientSourceStep_edge W T hscc hsource hparts (f^[k] x))
        change N.trueInternalQuotientVertexIsSpecies (f (f^[k] x)).1 =
          !N.trueInternalQuotientVertexIsSpecies (f^[k] x).1 at hflip
        rw [Function.iterate_succ_apply']
        by_cases heven : k % 2 = 0
        · have hnext : (k + 1) % 2 = 1 := by omega
          simp [heven, hnext, ih, hflip]
        · have hnext : (k + 1) % 2 = 0 := by omega
          simp [heven, hnext, ih, hflip]
  have hperiodfix : f^[p] x = x := by simpa [p] using
    (Function.iterate_minimalPeriod (f := f) (x := x))
  have htagfix : N.trueInternalQuotientVertexIsSpecies (f^[p] x).1 =
      N.trueInternalQuotientVertexIsSpecies x.1 := congrArg
        (fun z : {v : N.TrueInternalQuotientVertex α σ // v ∈ T} =>
          N.trueInternalQuotientVertexIsSpecies z.1) hperiodfix
  have hpeven : Even p := by
    by_contra hnot
    have hmod : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
    have hbad : N.trueInternalQuotientVertexIsSpecies x.1 =
        !N.trueInternalQuotientVertexIsSpecies x.1 := by
      calc
        N.trueInternalQuotientVertexIsSpecies x.1 =
            N.trueInternalQuotientVertexIsSpecies (f^[p] x).1 := htagfix.symm
        _ = !N.trueInternalQuotientVertexIsSpecies x.1 := by
          rw [hkind p]
          simp [hmod]
    cases htag : N.trueInternalQuotientVertexIsSpecies x.1 <;> simp [htag] at hbad
  have hpne : p ≠ 1 := by
    intro hp1
    have hfix := Function.iterate_minimalPeriod (f := f) (x := x)
    have hp1' : Function.minimalPeriod f x = 1 := by simpa [p] using hp1
    rw [hp1', Function.iterate_one] at hfix
    have hstep := N.trueInternalQuotientSourceStep_edge W T hscc hsource hparts x
    change N.TrueInternalQuotientCausalEdge W x.1 (f x).1 at hstep
    exact N.trueInternalQuotientCausalEdge_irrefl W x.1
      (by simpa [hfix] using hstep)
  have hp2 : 2 ≤ p := by omega
  refine ⟨p, hp2, hpeven, fun i => (f^[i.1] x).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : (f^[i.1] x) = (f^[j.1] x) := Subtype.ext hij
    have hij' := Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2
    exact Fin.ext (hij'.mp hsub)
  · intro i
    exact (f^[i.1] x).2
  · intro i
    letI : NeZero p := ⟨by omega⟩
    have hrot : (finRotate p i).1 = (i.1 + 1) % p := by
      rw [finRotate_apply]
      simp [Fin.add_def]
    have hed := N.trueInternalQuotientSourceStep_edge W T hscc hsource hparts
      (f^[i.1] x)
    change N.TrueInternalQuotientCausalEdge W (f^[i.1] x).1
      (f (f^[i.1] x)).1 at hed
    have hnext : f (f^[i.1] x) = f^[((i.1 + 1) % p)] x := by
      calc
        f (f^[i.1] x) = f^[i.1 + 1] x := by
          simpa [Nat.succ_eq_add_one] using
            (Function.iterate_succ_apply' f i.1 x).symm
        _ = f^[((i.1 + 1) % p)] x := by
          symm
          dsimp [p]
          exact Function.iterate_mod_minimalPeriod_eq
    change N.TrueInternalQuotientCausalEdge W (f^[i.1] x).1
      (f^[((finRotate p i).1)] x).1
    rw [hrot]
    rw [← congrArg Subtype.val hnext]
    exact hed

/-- A selected positive reaction term at a source species places its reaction vertex in the
same source component. -/
theorem trueInternalCauseReaction_mem_signSource (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (s : ActiveSpecies σ) (hs : Sum.inl s ∈ T) :
    Sum.inr (N.trueInternalCauseReaction hflow W s) ∈ T := by
  apply hsource _ _ _ hs
  exact N.trueInternalCauseReaction_pos hflow W s

/-- The selected causal species step stays inside a sign-causality source. -/
theorem trueInternalCausalStep_mem_signSource (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (s : ActiveSpecies σ) (hs : Sum.inl s ∈ T) :
    Sum.inl (N.trueInternalCausalSpeciesStep hflow W s) ∈ T := by
  let r := N.trueInternalCauseReaction hflow W s
  have hr : Sum.inr r ∈ T := by
    simpa [r] using N.trueInternalCauseReaction_mem_signSource hflow W T hsource s hs
  have hedge : N.TrueInternalSignCausalEdge W
      (Sum.inl (N.trueInternalCausalSpeciesStep hflow W s)) (Sum.inr r) := by
    change (α (Sum.inl r.1) * N.reactionVector r.1
      (N.trueInternalOppositeSpecies W r).1) * σ (N.trueInternalOppositeSpecies W r).1 < 0
    exact N.trueInternalOppositeSpecies_neg W r
  exact hsource _ _ hedge hr

private noncomputable def trueInternalSignSourceSpeciesStep (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T) :
    {s : ActiveSpecies σ // Sum.inl s ∈ T} → {s : ActiveSpecies σ // Sum.inl s ∈ T} :=
  fun s => ⟨N.trueInternalCausalSpeciesStep hflow W s.1,
    N.trueInternalCausalStep_mem_signSource hflow W T hsource s.1 s.2⟩

private theorem trueInternalSignCausalEdge_irrefl (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (v : N.TrueInternalSignCausalVertex α σ) :
    ¬ N.TrueInternalSignCausalEdge W v v := by
  cases v with
  | inl s => exact id
  | inr r => exact id

private def trueInternalSignVertexIsSpecies (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} :
    N.TrueInternalSignCausalVertex α σ → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private theorem trueInternalSignCausalEdge_flips_kind (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {a b : N.TrueInternalSignCausalVertex α σ}
    (h : N.TrueInternalSignCausalEdge W a b) :
    N.trueInternalSignVertexIsSpecies b = !N.trueInternalSignVertexIsSpecies a := by
  cases a <;> cases b <;> simp_all [TrueInternalSignCausalEdge,
    trueInternalSignVertexIsSpecies]

private theorem exists_trueInternalSignSource_successor (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T))
    (v : N.TrueInternalSignCausalVertex α σ) (hv : v ∈ T) :
    ∃ w, w ∈ T ∧ N.TrueInternalSignCausalEdge W v w := by
  let target : N.TrueInternalSignCausalVertex α σ :=
    match v with
    | Sum.inl _ => Sum.inr hparts.2.choose
    | Sum.inr _ => Sum.inl hparts.1.choose
  have htarget : target ∈ T := by
    cases v with
    | inl s => exact hparts.2.choose_spec
    | inr r => exact hparts.1.choose_spec
  have hvne : v ≠ target := by
    cases v <;> simp [target]
  obtain ⟨w, hvw, hwt⟩ := exists_first_step_of_reflTransGen
    (hscc v hv target htarget) hvne
  exact ⟨w, CRNT.source_closed_under_predecessors hsource hwt htarget, hvw⟩

private noncomputable def trueInternalSignSourceStep (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T)) :
    {v : N.TrueInternalSignCausalVertex α σ // v ∈ T} →
      {v : N.TrueInternalSignCausalVertex α σ // v ∈ T} := by
  classical
  intro v
  let hout := N.exists_trueInternalSignSource_successor W T hscc hsource hparts v.1 v.2
  exact ⟨Classical.choose hout, (Classical.choose_spec hout).1⟩

private theorem trueInternalSignSourceStep_edge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T))
    (v : {v : N.TrueInternalSignCausalVertex α σ // v ∈ T}) :
    N.TrueInternalSignCausalEdge W v.1
      (N.trueInternalSignSourceStep W T hscc hsource hparts v).1 := by
  exact (Classical.choose_spec
    (N.exists_trueInternalSignSource_successor W T hscc hsource hparts v.1 v.2)).2

/-- Every finite bipartite sign-causality source contains a simple directed cycle.  This
cycle lives in the original-channel graph; quotienting parallel or reverse channels into true
reaction vertices remains a separate step. -/
theorem exists_simple_directed_cycle_in_trueInternalSignSource (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalSignCausalEdge W) a b)
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : ActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ r : N.ActiveTrueInternalReaction α, Sum.inr r ∈ T)) :
    ∃ p : ℕ, 4 ≤ p ∧ Even p ∧
      ∃ c : Fin p → N.TrueInternalSignCausalVertex α σ,
        Function.Injective c ∧ (∀ i, c i ∈ T) ∧
        (∀ i, N.TrueInternalSignCausalEdge W (c i) (c (finRotate p i))) := by
  classical
  let f := N.trueInternalSignSourceStep W T hscc hsource hparts
  letI : Nonempty {v : N.TrueInternalSignCausalVertex α σ // v ∈ T} :=
    ⟨⟨Sum.inl hparts.1.choose, hparts.1.choose_spec⟩⟩
  obtain ⟨x, hxper⟩ := exists_periodic_point_finite f
  let p := Function.minimalPeriod f x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hxper
  have hkind : ∀ k : ℕ,
      N.trueInternalSignVertexIsSpecies (f^[k] x).1 =
        if k % 2 = 0 then N.trueInternalSignVertexIsSpecies x.1
        else !N.trueInternalSignVertexIsSpecies x.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hflip := N.trueInternalSignCausalEdge_flips_kind
          W (N.trueInternalSignSourceStep_edge W T hscc hsource hparts (f^[k] x))
        change N.trueInternalSignVertexIsSpecies (f (f^[k] x)).1 =
          !N.trueInternalSignVertexIsSpecies (f^[k] x).1 at hflip
        rw [Function.iterate_succ_apply']
        by_cases heven : k % 2 = 0
        · have hnext : (k + 1) % 2 = 1 := by omega
          simp [heven, hnext, ih, hflip]
        · have hnext : (k + 1) % 2 = 0 := by omega
          simp [heven, hnext, ih, hflip]
  have hperiodfix : f^[p] x = x := by simpa [p] using
    (Function.iterate_minimalPeriod (f := f) (x := x))
  have htagfix : N.trueInternalSignVertexIsSpecies (f^[p] x).1 =
      N.trueInternalSignVertexIsSpecies x.1 := congrArg
        (fun z : {v : N.TrueInternalSignCausalVertex α σ // v ∈ T} =>
          N.trueInternalSignVertexIsSpecies z.1) hperiodfix
  have hpeven : Even p := by
    by_contra hnot
    have hmod : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
    have hbad : N.trueInternalSignVertexIsSpecies x.1 =
        !N.trueInternalSignVertexIsSpecies x.1 := by
      calc
        N.trueInternalSignVertexIsSpecies x.1 =
            N.trueInternalSignVertexIsSpecies (f^[p] x).1 := htagfix.symm
        _ = !N.trueInternalSignVertexIsSpecies x.1 := by
          rw [hkind p]
          simp [hmod]
    cases htag : N.trueInternalSignVertexIsSpecies x.1 <;> simp [htag] at hbad
  have hpne : p ≠ 1 := by
    intro hp1
    have hfix := Function.iterate_minimalPeriod (f := f) (x := x)
    have hp1' : Function.minimalPeriod f x = 1 := by simpa [p] using hp1
    rw [hp1', Function.iterate_one] at hfix
    have hloop : f x = x := hfix
    have hstep := N.trueInternalSignSourceStep_edge W T hscc hsource hparts x
    change N.TrueInternalSignCausalEdge W x.1 (f x).1 at hstep
    exact N.trueInternalSignCausalEdge_irrefl W x.1
      (by simpa [hloop] using hstep)
  have hp2 : 2 ≤ p := by omega
  have hpne2 : p ≠ 2 := by
    intro hpEq
    have hclose : f (f x) = x := by
      simpa [hpEq, Function.iterate_succ_apply'] using hperiodfix
    have hedge0 := N.trueInternalSignSourceStep_edge W T hscc hsource hparts x
    change N.TrueInternalSignCausalEdge W x.1 (f x).1 at hedge0
    have hedge1 := N.trueInternalSignSourceStep_edge W T hscc hsource hparts (f x)
    change N.TrueInternalSignCausalEdge W (f x).1 (f (f x)).1 at hedge1
    rw [hclose] at hedge1
    cases hx : x.1 with
    | inl s =>
        cases hy : (f x).1 with
        | inl t => simp [TrueInternalSignCausalEdge, hx, hy] at hedge0
        | inr r =>
            have hneg :
                (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 < 0 := by
              simpa [TrueInternalSignCausalEdge, hx, hy] using hedge0
            have hpos :
                0 < (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 := by
              simpa [TrueInternalSignCausalEdge, hx, hy, hclose] using hedge1
            linarith
    | inr r =>
        cases hy : (f x).1 with
        | inl s =>
            have hpos :
                0 < (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 := by
              simpa [TrueInternalSignCausalEdge, hx, hy] using hedge0
            have hneg :
                (α (Sum.inl r.1) * N.reactionVector r.1 s.1) * σ s.1 < 0 := by
              simpa [TrueInternalSignCausalEdge, hx, hy, hclose] using hedge1
            linarith
        | inr q => simp [TrueInternalSignCausalEdge, hx, hy] at hedge0
  have hpmod : p % 2 = 0 := Nat.even_iff.mp hpeven
  have hp4 : 4 ≤ p := by omega
  refine ⟨p, hp4, hpeven, fun i => (f^[i.1] x).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : (f^[i.1] x) = (f^[j.1] x) := Subtype.ext hij
    have hij' := Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2
    exact Fin.ext (hij'.mp hsub)
  · intro i
    exact (f^[i.1] x).2
  · intro i
    letI : NeZero p := ⟨by omega⟩
    have hp1' : 1 < p := by omega
    have hrot : (finRotate p i).1 = (i.1 + 1) % p := by
      rw [finRotate_apply]
      simp [Fin.add_def]
    have hed := N.trueInternalSignSourceStep_edge W T hscc hsource hparts
      (f^[i.1] x)
    change N.TrueInternalSignCausalEdge W (f^[i.1] x).1
      (f (f^[i.1] x)).1 at hed
    have hnext : f (f^[i.1] x) = f^[((i.1 + 1) % p)] x := by
      calc
        f (f^[i.1] x) = f^[i.1 + 1] x := by
          simpa [Nat.succ_eq_add_one] using
            (Function.iterate_succ_apply' f i.1 x).symm
        _ = f^[((i.1 + 1) % p)] x := by
          symm
          dsimp [p]
          exact Function.iterate_mod_minimalPeriod_eq
    change N.TrueInternalSignCausalEdge W (f^[i.1] x).1
      (f^[((finRotate p i).1)] x).1
    rw [hrot]
    rw [← congrArg Subtype.val hnext]
    exact hed

/-- The source component contains a periodic orbit of the selected causal species step. -/
theorem exists_periodic_trueInternalCausalSpecies_in_signSource (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hspecies : ∃ s : ActiveSpecies σ, Sum.inl s ∈ T) :
    ∃ s : ActiveSpecies σ, Sum.inl s ∈ T ∧
      s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W) := by
  classical
  let f := N.trueInternalCausalSpeciesStep hflow W
  let g := N.trueInternalSignSourceSpeciesStep hflow W T hsource
  letI : Nonempty {s : ActiveSpecies σ // Sum.inl s ∈ T} :=
    ⟨⟨Classical.choose hspecies, Classical.choose_spec hspecies⟩⟩
  obtain ⟨x, hx⟩ := exists_periodic_point_finite g
  rcases hx with ⟨n, hn, hfixed⟩
  have hiter : ∀ k, (g^[k] x).1 = f^[k] x.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        calc
          (g^[k + 1] x).1 = (g (g^[k] x)).1 := by rw [Function.iterate_succ_apply']
          _ = f ((g^[k] x).1) := rfl
          _ = f (f^[k] x.1) := by rw [ih]
          _ = f^[k + 1] x.1 := by rw [Function.iterate_succ_apply']
  have hper : Function.IsPeriodicPt f n x.1 := by
    change f^[n] x.1 = x.1
    calc
      f^[n] x.1 = (g^[n] x).1 := (hiter n).symm
      _ = x.1 := congrArg Subtype.val hfixed
  exact ⟨x.1, x.2, Function.mk_mem_periodicPts hn hper⟩

/-- A source-contained periodic causal orbit has at least two species, and every selected
reaction vertex on its least-period orbit also lies in the bipartite source. -/
theorem exists_periodic_trueInternalCausalOrbit_in_signSource (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalSignCausalVertex α σ))
    (hsource : ∀ a b, N.TrueInternalSignCausalEdge W a b → b ∈ T → a ∈ T)
    (hspecies : ∃ s : ActiveSpecies σ, Sum.inl s ∈ T) :
    ∃ s : ActiveSpecies σ,
      Sum.inl s ∈ T ∧
      s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W) ∧
      2 ≤ Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s ∧
      ∀ i : Fin (Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s),
        Sum.inr (N.trueInternalCauseReaction hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)) ∈ T := by
  obtain ⟨s, hs, hsper⟩ := N.exists_periodic_trueInternalCausalSpecies_in_signSource
    hflow W T hsource hspecies
  refine ⟨s, hs, hsper, ?_, ?_⟩
  · have hp := Function.minimalPeriod_pos_of_mem_periodicPts hsper
    have hne1 : Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s ≠ 1 := by
      intro h1
      have hfix := Function.iterate_minimalPeriod
        (f := N.trueInternalCausalSpeciesStep hflow W) (x := s)
      rw [h1, Function.iterate_one] at hfix
      exact N.trueInternalCausalSpeciesStep_ne hflow W s hfix
    omega
  · intro i
    have hiter_mem : ∀ k : ℕ,
        Sum.inl ((N.trueInternalCausalSpeciesStep hflow W)^[k] s) ∈ T := by
      intro k
      induction k with
      | zero => simpa using hs
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact N.trueInternalCausalStep_mem_signSource hflow W T hsource
            _ ih
    exact N.trueInternalCauseReaction_mem_signSource hflow W T hsource
      ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s) (hiter_mem i.1)

private theorem exists_periodic_active_species (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ s : ActiveSpecies σ, Sum.inl s ∈ Function.periodicPts (causalStep N W) := by
  classical
  letI : Nonempty (ActiveSpecies σ) := activeSpecies_nonempty N W
  letI : Nonempty (ActiveSpecies σ ⊕ ActiveReaction N α) := ⟨Sum.inl (Classical.choice inferInstance)⟩
  obtain ⟨z, hz⟩ := exists_periodic_point_finite (causalStep N W)
  rcases z with s | r
  · exact ⟨s, hz⟩
  · rcases hz with ⟨n, hn, hper⟩
    refine ⟨oppositeSpecies N W r, Function.mk_mem_periodicPts hn ?_⟩
    exact hper.apply
private noncomputable def causalSpeciesStep (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) : ActiveSpecies σ → ActiveSpecies σ :=
  fun s => oppositeSpecies N W (causeReaction N W s)

private theorem causalStep_even_iterate (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) (k : ℕ) :
    (causalStep N W)^[2 * k] (Sum.inl s) =
      Sum.inl ((causalSpeciesStep N W)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply, ih]
      simp [Function.iterate_succ_apply', causalSpeciesStep]

private theorem causalStep_odd_iterate (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ) (k : ℕ) :
    (causalStep N W)^[2 * k + 1] (Sum.inl s) =
      Sum.inr (causeReaction N W ((causalSpeciesStep N W)^[k] s)) := by
  rw [show 2 * k + 1 = 1 + 2 * k by omega, Function.iterate_add_apply,
    causalStep_even_iterate N W s k]
  rfl

private theorem causal_period_even (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ)
    (hsper : Sum.inl s ∈ Function.periodicPts (causalStep N W)) :
    Even (Function.minimalPeriod (causalStep N W) (Sum.inl s)) := by
  rcases Nat.even_or_odd (Function.minimalPeriod (causalStep N W) (Sum.inl s)) with he | ho
  · exact he
  · rcases ho with ⟨k, hk⟩
    have hfix := Function.iterate_minimalPeriod (f := causalStep N W) (x := Sum.inl s)
    rw [hk, causalStep_odd_iterate N W s k] at hfix
    simp at hfix

private theorem four_le_causal_period (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (s : ActiveSpecies σ)
    (hsper : Sum.inl s ∈ Function.periodicPts (causalStep N W)) :
    4 ≤ Function.minimalPeriod (causalStep N W) (Sum.inl s) := by
  have hp : 0 < Function.minimalPeriod (causalStep N W) (Sum.inl s) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hsper
  have he := causal_period_even N W s hsper
  have hne2 : Function.minimalPeriod (causalStep N W) (Sum.inl s) ≠ 2 := by
    intro h2
    have hfix := Function.iterate_minimalPeriod (f := causalStep N W) (x := Sum.inl s)
    rw [h2] at hfix
    exact causalStep_sq_species_ne N W s hfix
  rw [Nat.even_iff] at he
  omega


private theorem prod_pm_one_eq_neg_one_pow_card_neg
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hpm : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ∏ i ∈ s, f i = (-1 : ℝ) ^ (s.filter (fun i => f i = -1)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hfa := hpm a (by simp)
      have hs : ∀ i ∈ s, f i = 1 ∨ f i = -1 := fun i hi => hpm i (by simp [hi])
      rw [ih hs]
      rcases hfa with h1 | hn
      · norm_num [Finset.filter_insert, h1]
      · simp [Finset.filter_insert, hn, ha, pow_succ, mul_comm]

private theorem even_card_neg_of_prod_one
    {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hpm : ∀ i, f i = 1 ∨ f i = -1)
    (hprod : ∏ i, f i = 1) :
    Even ((Finset.univ.filter (fun i => f i = -1)).card) := by
  classical
  have h := prod_pm_one_eq_neg_one_pow_card_neg Finset.univ f (by simpa using hpm)
  rw [hprod] at h
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp h.symm

theorem cyclic_sign_changes_even {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (hne : ∀ i, a i ≠ 0) :
    Even ((Finset.univ.filter (fun i => a i * a (finRotate n i) < 0)).card) := by
  classical
  let g : Fin n → ℝ := fun i => if 0 < a i then 1 else -1
  let f : Fin n → ℝ := fun i => g i * g (finRotate n i)
  have hg : ∀ i, g i = 1 ∨ g i = -1 := by
    intro i
    simp only [g]
    split <;> simp
  have hf : ∀ i, f i = 1 ∨ f i = -1 := by
    intro i
    rcases hg i with hi | hi <;> rcases hg (finRotate n i) with hj | hj
    · left; change g i * g (finRotate n i) = 1; rw [hi, hj]; norm_num
    · right; change g i * g (finRotate n i) = -1; rw [hi, hj]; norm_num
    · right; change g i * g (finRotate n i) = -1; rw [hi, hj]; norm_num
    · left; change g i * g (finRotate n i) = 1; rw [hi, hj]; norm_num
  have hrot : (∏ i, g (finRotate n i)) = ∏ i, g i := Equiv.prod_comp _ _
  have hprodg : (∏ i, g i) = 1 ∨ (∏ i, g i) = -1 := by
    have hp := prod_pm_one_eq_neg_one_pow_card_neg Finset.univ g (by simpa using hg)
    rw [hp]
    rcases Nat.even_or_odd ((Finset.univ.filter (fun i => g i = -1)).card) with he | ho
    · left; simp [Even.neg_one_pow he]
    · right; simpa using Odd.neg_one_pow ho
  have hprod : ∏ i, f i = 1 := by
    rw [show (∏ i, f i) = (∏ i, g i) * (∏ i, g (finRotate n i)) by
      simp [f, Finset.prod_mul_distrib], hrot]
    rcases hprodg with h | h <;> rw [h] <;> norm_num
  have he := even_card_neg_of_prod_one f hf hprod
  have hfilter : (Finset.univ.filter (fun i => f i = -1)) =
      Finset.univ.filter (fun i => a i * a (finRotate n i) < 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hai := hne i
    have haj := hne (finRotate n i)
    rcases lt_or_gt_of_ne hai with hi | hi <;> rcases lt_or_gt_of_ne haj with hj | hj
    · have hgi : g i = -1 := if_neg (not_lt.mpr hi.le)
      have hgj : g (finRotate n i) = -1 := if_neg (not_lt.mpr hj.le)
      have hp : 0 < a i * a (finRotate n i) := mul_pos_of_neg_of_neg hi hj
      change (g i * g (finRotate n i) = -1 ↔ a i * a (finRotate n i) < 0)
      rw [hgi, hgj]
      norm_num
      exact (by simpa only [finRotate_apply] using hp.le)
    · have hgi : g i = -1 := if_neg (not_lt.mpr hi.le)
      have hgj : g (finRotate n i) = 1 := if_pos hj
      have hp : a i * a (finRotate n i) < 0 := mul_neg_of_neg_of_pos hi hj
      change (g i * g (finRotate n i) = -1 ↔ a i * a (finRotate n i) < 0)
      rw [hgi, hgj]
      norm_num
      exact (by simpa only [finRotate_apply] using hp)
    · have hgi : g i = 1 := if_pos hi
      have hgj : g (finRotate n i) = -1 := if_neg (not_lt.mpr hj.le)
      have hp : a i * a (finRotate n i) < 0 := mul_neg_of_pos_of_neg hi hj
      change (g i * g (finRotate n i) = -1 ↔ a i * a (finRotate n i) < 0)
      rw [hgi, hgj]
      norm_num
      exact (by simpa only [finRotate_apply] using hp)
    · have hgi : g i = 1 := if_pos hi
      have hgj : g (finRotate n i) = 1 := if_pos hj
      have hp : 0 < a i * a (finRotate n i) := mul_pos hi hj
      change (g i * g (finRotate n i) = -1 ↔ a i * a (finRotate n i) < 0)
      rw [hgi, hgj]
      norm_num
      exact (by simpa only [finRotate_apply] using hp.le)
  rwa [hfilter] at he

/-- The species on a minimal periodic orbit are pairwise distinct before the period closes. -/
theorem trueInternalPeriodicSpecies_injective (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s : ActiveSpecies σ)
    (hsper : s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W)) :
    Function.Injective (fun i : Fin (Function.minimalPeriod
      (N.trueInternalCausalSpeciesStep hflow W) s) =>
        ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s).1) := by
  intro i j hij
  have hsub : ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s) =
      ((N.trueInternalCausalSpeciesStep hflow W)^[j.1] s) := by
    apply Subtype.ext
    exact hij
  have hi : i.1 < Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s := i.2
  have hj : j.1 < Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s := j.2
  have := Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj
  exact Fin.ext (this.mp hsub)

/-- Along a periodic causal species orbit, iteration by one is the cyclic successor. -/
theorem trueInternalPeriodicSpecies_succ (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s : ActiveSpecies σ)
    (hsper : s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W))
    (i : Fin (Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s)) :
    N.trueInternalCausalSpeciesStep hflow W
        ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s) =
      (N.trueInternalCausalSpeciesStep hflow W)^[((i.1 + 1) %
        Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s)] s := by
  let f := N.trueInternalCausalSpeciesStep hflow W
  calc
    f (f^[i.1] s) = f^[i.1 + 1] s := by
      simpa [Nat.succ_eq_add_one] using (Function.iterate_succ_apply' f i.1 s).symm
    _ = f^[((i.1 + 1) % Function.minimalPeriod f s)] s := by
      symm
      exact Function.iterate_mod_minimalPeriod_eq

/-- If the selected true-reaction vertices are pairwise distinct along a minimal periodic
causal orbit, the orbit itself is a simple true-SR cycle.  This isolates the other branch of
the classical source-block argument: repeated reaction vertices are exactly where the
no-S-to-R-intersection hypothesis is needed. -/
noncomputable def trueSRCycleOfPeriodicCausalOrbit (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s : ActiveSpecies σ)
    (hsper : s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W))
    (hperiod : 2 ≤ Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s)
    (hreac : Function.Injective (fun i : Fin (Function.minimalPeriod
      (N.trueInternalCausalSpeciesStep hflow W) s) =>
        N.trueReaction (N.trueInternalCauseReaction hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).1)) :
    N.TrueSRCycle (Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s) where
  nontrivial := hperiod
  species := fun i => ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s).1
  reaction := fun i => N.trueReaction (N.trueInternalCauseReaction hflow W
    ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).1
  leftEdge := fun i => N.trueInternalCausalLeftEdge hflow W
    ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)
  rightEdge := fun i => N.trueInternalCausalRightEdge hflow W
    ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)
  left_species := by intro i; simp
  left_reaction := by intro i; simp [trueInternalCausalLeftEdge]
  right_species := by
    intro i
    simp only [trueInternalCausalRightEdge_species]
    exact congrArg Subtype.val (N.trueInternalPeriodicSpecies_succ hflow W s hsper i)
  right_reaction := by intro i; simp [trueInternalCausalRightEdge]
  species_injective := N.trueInternalPeriodicSpecies_injective hflow W s hsper
  reaction_injective := hreac

theorem trueSRCycleOfPeriodicCausalOrbit_even {S : Type} [DecidableEq S] [Fintype S] (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s : {s : S // σ s ≠ 0})
    (hsper : s ∈ Function.periodicPts (N.trueInternalCausalSpeciesStep hflow W))
    (hperiod : 2 ≤ Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s)
    (hreac : Function.Injective (fun i : Fin (Function.minimalPeriod
      (N.trueInternalCausalSpeciesStep hflow W) s) =>
        N.trueReaction (N.trueInternalCauseReaction hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).1)) :
    (N.trueSRCycleOfPeriodicCausalOrbit hflow W s hsper hperiod hreac).Even := by
  classical
  let p := Function.minimalPeriod (N.trueInternalCausalSpeciesStep hflow W) s
  let C := N.trueSRCycleOfPeriodicCausalOrbit hflow W s hsper hperiod hreac
  let a : Fin p → ℝ := fun i => σ (C.species i)
  haveI : NeZero p := ⟨by omega⟩
  have hne : ∀ i, a i ≠ 0 := by
    intro i
    exact (((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s).2)
  have he := cyclic_sign_changes_even a hne
  rw [TrueSRCycle.Even, TrueSRCycle.numCPairs]
  rw [show (Finset.univ.filter C.isCPair) =
      Finset.univ.filter (fun i => a i * a (finRotate p i) < 0) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hc := N.trueInternalCausalEdges_cPair_iff_signChange hflow W
      ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)
    have hrot : (finRotate p i).1 = (i.1 + 1) % p := by
      have hp1 : 1 < p := by dsimp [p]; omega
      have hh := congrArg Fin.val (finRotate_apply i)
      dsimp [p]; simpa [Fin.add_def, hp1] using hh
    have hstep := N.trueInternalPeriodicSpecies_succ hflow W s hsper i
    change C.isCPair i ↔ _
    rw [TrueSRCycle.isCPair]
    have hc' : (N.trueInternalCausalLeftEdge hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).endpoint =
        (N.trueInternalCausalRightEdge hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).endpoint ↔
        σ (((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s).1) *
          σ (N.trueInternalCausalSpeciesStep hflow W
            ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).1 < 0 := by
      simpa [TrueSREdge.CPair, N.trueInternalCausalEdges_reaction hflow W
        ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)] using hc
    change (N.trueInternalCausalLeftEdge hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).endpoint =
        (N.trueInternalCausalRightEdge hflow W
          ((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s)).endpoint ↔
        a i * a (finRotate p i) < 0
    rw [hc']
    unfold a C
    dsimp only [trueSRCycleOfPeriodicCausalOrbit]
    rw [hrot]
    exact iff_of_eq (congrArg (fun z =>
      σ (((N.trueInternalCausalSpeciesStep hflow W)^[i.1] s).1) * σ z.1 < 0) hstep)]
  exact he


/-- A cyclic strict gain system cannot exist when the product of the edge gains is one.
This is the algebraic cancellation kernel for a degree-two source block: multiplying the strict
source inequalities around the block contradicts the `s`-cycle identity. -/
theorem cyclic_gain_no_strict {n : ℕ} [NeZero n]
    (e f a : Fin n → ℝ)
    (he : ∀ i, 0 < e i) (_hf : ∀ i, 0 < f i) (ha : ∀ i, 0 < a i)
    (hineq : ∀ i, e i * a i < f (finRotate n i) * a (finRotate n i))
    (hcycle : (∏ i, e i) = ∏ i, f i) : False := by
  have hp : (∏ i, e i * a i) < ∏ i, f (finRotate n i) * a (finRotate n i) := by
    exact Finset.prod_lt_prod₀ (fun i _ => mul_pos (he i) (ha i))
      (fun i _ => (hineq i).le) ⟨Classical.choice inferInstance, Finset.mem_univ _, hineq _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
  have hfrot : (∏ i, f (finRotate n i)) = ∏ i, f i := Equiv.prod_comp _ _
  have harot : (∏ i, a (finRotate n i)) = ∏ i, a i := Equiv.prod_comp _ _
  rw [hfrot, harot, hcycle] at hp
  exact lt_irrefl _ hp

/-- Mirror image of `cyclic_gain_no_strict`, with the rotation on the dominated side.

The two orientations are not interchangeable by re-indexing, because `finRotate` is not its own
inverse, so both are needed: the source argument of Shinar--Feinberg produces the inequality in
*this* direction.  At the species `s` reached by the reaction-to-species edge out of `Rᵢ`, the
incoming edge is causal and the outgoing edge to `Rᵢ₊₁` is opposing, so the *outgoing* label
paired with `Rᵢ₊₁` is what gets dominated. -/
theorem cyclic_gain_no_strict' {n : ℕ} [NeZero n]
    (e f a : Fin n → ℝ)
    (_he : ∀ i, 0 < e i) (hf : ∀ i, 0 < f i) (ha : ∀ i, 0 < a i)
    (hineq : ∀ i, e (finRotate n i) * a (finRotate n i) < f i * a i)
    (hcycle : (∏ i, e i) = ∏ i, f i) : False := by
  have hp : (∏ i, e (finRotate n i) * a (finRotate n i)) < ∏ i, f i * a i := by
    exact Finset.prod_lt_prod₀ (fun i _ => mul_pos (_he (finRotate n i)) (ha (finRotate n i)))
      (fun i _ => (hineq i).le) ⟨Classical.choice inferInstance, Finset.mem_univ _, hineq _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
  have herot : (∏ i, e (finRotate n i)) = ∏ i, e i := Equiv.prod_comp _ _
  have harot : (∏ i, a (finRotate n i)) = ∏ i, a i := Equiv.prod_comp _ _
  rw [herot, harot, hcycle] at hp
  exact lt_irrefl _ hp

/-- **Cyclic gain with one position left open (Shinar--Feinberg §5.7.2, (30)⟹(32)⟹(33)).**

If the strict gain inequality `e (finRotate n i) * a (finRotate n i) < f i * a i` holds at every
position of the cycle except one, `i₀`, and the edge products obey the s-cycle identity
`∏ e = ∏ f`, then at the omitted position the inequality is forced to *reverse* strictly:

    f i₀ * a i₀ < e (finRotate n i₀) * a (finRotate n i₀).

This is the algebraic content of the telescope in Shinar--Feinberg §5.7.2: chaining the first
`n - 1` source inequalities bounds the two in-block terms at the separating species by the
non-expansive product, and because the s-cycle identity pins the product ratio at exactly one —
while every factor is positive — the bound is strict.  Equivalently, the gain system with `≤` at
the omitted position and strict `<` everywhere else is already refuted by `cyclic_gain_no_strict'`,
so the omitted position must carry the reverse strict inequality.  It is this reverse inequality
that makes the in-block contribution at the separator nonpositive and yields the sharpened
external inequality (33) in `sharpened_source_inequality_at_cycle_separator`. -/
theorem cyclic_gain_reverse_at_of_rest {n : ℕ} [NeZero n]
    (e f a : Fin n → ℝ)
    (he : ∀ i, 0 < e i) (ha : ∀ i, 0 < a i)
    (i₀ : Fin n) (hne : finRotate n i₀ ≠ i₀)
    (hineq : ∀ i, i ≠ i₀ → e (finRotate n i) * a (finRotate n i) < f i * a i)
    (hcycle : (∏ i, e i) = ∏ i, f i) :
    f i₀ * a i₀ < e (finRotate n i₀) * a (finRotate n i₀) := by
  by_contra h
  have hge : e (finRotate n i₀) * a (finRotate n i₀) ≤ f i₀ * a i₀ := not_lt.mp h
  have hfull : ∀ i, e (finRotate n i) * a (finRotate n i) ≤ f i * a i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; exact hge
    · exact (hineq i hi).le
  obtain ⟨j, hj⟩ : ∃ j, e (finRotate n j) * a (finRotate n j) < f j * a j :=
    ⟨finRotate n i₀, hineq (finRotate n i₀) hne⟩
  have hp : (∏ i, e (finRotate n i) * a (finRotate n i)) < ∏ i, f i * a i :=
    Finset.prod_lt_prod₀ (fun i _ => mul_pos (he (finRotate n i)) (ha (finRotate n i)))
      (fun i _ => hfull i) ⟨j, Finset.mem_univ _, hj⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
  have herot : (∏ i, e (finRotate n i)) = ∏ i, e i := Equiv.prod_comp _ _
  have harot : (∏ i, a (finRotate n i)) = ∏ i, a i := Equiv.prod_comp _ _
  rw [herot, harot, hcycle] at hp
  exact lt_irrefl _ hp

/-- An `s`-cycle cannot support strict gain all the way around the cycle, in the orientation
produced by the source inequalities.  Pair this with `gain_of_two_term_flux` and
`edge_coeff_eq_abs_reactionVector`: the former gives, at each species of an end species-block,
`(outgoing label) * |α| < (incoming label) * |α|`, and the latter turns the net coefficients
into the `TrueSREdge.coeff` labels that `SCycle` speaks about. -/
theorem TrueSRCycle.no_strict_gain' (N : Network S) {n : ℕ} (C : N.TrueSRCycle n)
    (hsc : C.SCycle) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hineq : ∀ i, ((C.leftEdge (finRotate n i)).coeff : ℝ) * a (finRotate n i) <
      ((C.rightEdge i).coeff : ℝ) * a i) : False := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) C.nontrivial)⟩
  apply cyclic_gain_no_strict'
    (fun i => ((C.leftEdge i).coeff : ℝ))
    (fun i => ((C.rightEdge i).coeff : ℝ)) a
  · intro i; exact_mod_cast (C.leftEdge i).coeff_pos
  · intro i; exact_mod_cast (C.rightEdge i).coeff_pos
  · exact ha
  · exact hineq
  · exact_mod_cast hsc

/-- An `s`-cycle cannot support strict gain all the way around the cycle.  This packages the
multiplicative cancellation used when an end source block has degree two on its species side. -/
theorem TrueSRCycle.no_strict_gain (N : Network S) {n : ℕ} (C : N.TrueSRCycle n)
    (hsc : C.SCycle) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hineq : ∀ i, ((C.leftEdge i).coeff : ℝ) * a i <
      ((C.rightEdge (finRotate n i)).coeff : ℝ) * a (finRotate n i)) : False := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) C.nontrivial)⟩
  apply cyclic_gain_no_strict
    (fun i => ((C.leftEdge i).coeff : ℝ))
    (fun i => ((C.rightEdge i).coeff : ℝ)) a
  · intro i; exact_mod_cast (C.leftEdge i).coeff_pos
  · intro i; exact_mod_cast (C.rightEdge i).coeff_pos
  · exact ha
  · exact hineq
  · exact_mod_cast hsc

/-- Net-coefficient form of the cyclic-gain obstruction, in the orientation the source
inequalities produce.  This is the version the criterion now feeds, and it needs no
reactant/product separation: both the gain and the identity are in `netCoeff`.

Positivity of the edge net coefficients is a hypothesis rather than a consequence, because a
non-separated reaction with equal coefficients on the two sides has zero net coefficient at that
species.  Every edge produced by the causal construction has a nonzero reaction-vector
coordinate by construction, so this is discharged where the cycle is built. -/
theorem TrueSRCycle.no_strict_gain_net' (N : Network S) {n : ℕ} (C : N.TrueSRCycle n)
    (hsc : C.SCycleNet)
    (hLpos : ∀ i, 0 < (C.leftEdge i).netCoeff)
    (hRpos : ∀ i, 0 < (C.rightEdge i).netCoeff)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hineq : ∀ i, (C.leftEdge (finRotate n i)).netCoeff * a (finRotate n i) <
      (C.rightEdge i).netCoeff * a i) : False := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) C.nontrivial)⟩
  exact cyclic_gain_no_strict'
    (fun i => (C.leftEdge i).netCoeff)
    (fun i => (C.rightEdge i).netCoeff) a hLpos hRpos ha hineq hsc

/-- **Chaining the multiplier relation along a directed path.**

If positive multipliers satisfy `g i * m (i+1) ≤ m i` on every edge of a path, the product of
the gains along the path bounds the endpoint multiplier against the start:
`(∏ g) * m last ≤ m 0`.

This is the elementary step used repeatedly in the source-block arguments, and it is also what
shows the naive ear-decomposition route to Proposition 5.12 cannot work: chaining only ever
bounds `m start` from *above* in terms of `m end`, whereas extending multipliers across a new
directed ear requires a *lower* bound on the multiplier at the ear's tail.  The extremal
(shortest-path) solution is therefore not optional. -/
theorem multiplier_chain : ∀ (k : ℕ) (g : Fin k → ℝ) (m : Fin (k + 1) → ℝ),
    (∀ i, 0 < g i) → (∀ i, 0 < m i) →
    (∀ i : Fin k, g i * m i.succ ≤ m i.castSucc) →
    (∏ i, g i) * m (Fin.last k) ≤ m 0 := by
  intro k
  induction k with
  | zero =>
      intro g m _ _ _
      simp
  | succ k ih =>
      intro g m hg hm hrel
      have htail := ih (fun i => g i.succ) (fun i => m i.succ)
        (fun i => hg i.succ) (fun i => hm i.succ)
        (fun i => by simpa using hrel i.succ)
      have hfirst : g 0 * m (Fin.succ 0) ≤ m (Fin.castSucc 0) := hrel 0
      have hg0 : 0 < g 0 := hg 0
      rw [Fin.prod_univ_succ]
      have hlast : (Fin.last (k + 1)) = Fin.succ (Fin.last k) := rfl
      calc g 0 * (∏ i : Fin k, g i.succ) * m (Fin.last (k + 1))
          = g 0 * ((∏ i : Fin k, g i.succ) * m (Fin.succ (Fin.last k))) := by
            rw [hlast]; ring
        _ ≤ g 0 * m (Fin.succ 0) := mul_le_mul_of_nonneg_left htail (le_of_lt hg0)
        _ ≤ m 0 := by simpa using hfirst

/-- **Proposition 5.12 for a single directed cycle.**

Shinar--Feinberg need, for a reaction block with no stoichiometrically expansive directed cycle,
positive multipliers `M` satisfying `f * M(next) ≤ e * M(current)` on every causal unit.  For a
block that is a single directed cycle the multipliers can be written down: take the running
product of the reciprocal gains, `M k = ∏_{j < k} e j / f j`.

Every interior edge then satisfies the relation with *equality*, and the single wrap-around edge
is where the non-expansiveness hypothesis `∏ f ≤ ∏ e` is consumed.  Feeding these multipliers to
`weighted_source_inequalities_infeasible` closes the reaction-block case for single-cycle
blocks.

The general case (a strongly connected non-separable block that is not just a cycle) needs the
full "no positive-gain cycle implies a feasible potential" theorem.  Mathlib does not have it,
but this repository proves it: `CRNT.exists_feasible_multipliers` and
`CRNT.exists_feasible_multipliers_of_simple` in `CRNT.Multistationarity.GainPotential` are
Shinar--Feinberg Proposition 5.12 in full generality (Proposition 5.12 is formalized, not
outstanding), and `weighted_source_inequalities_infeasible_of_unit_graph` already consumes them.
`exists_cycle_multipliers` below is only the closed-form construction for the single-cycle
special case. -/
theorem exists_cycle_multipliers {n : ℕ} (hn : 2 ≤ n) (e f : Fin n → ℝ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, 0 < f i)
    (hgain : (∏ i, f i) ≤ ∏ i, e i) :
    ∃ M : Fin n → ℝ, (∀ i, 0 < M i) ∧
      ∀ i, f i * M (finRotate n i) ≤ e i * M i := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  set g : ℕ → ℝ := fun j => if h : j < n then e ⟨j, h⟩ / f ⟨j, h⟩ else 1 with hg
  have hgpos : ∀ j, 0 < g j := by
    intro j
    by_cases h : j < n
    · simp only [hg, dif_pos h]; exact div_pos (he _) (hf _)
    · simp only [hg, dif_neg h]; norm_num
  set P : ℕ → ℝ := fun k => ∏ j ∈ Finset.range k, g j with hP
  have hPpos : ∀ k, 0 < P k := fun k => Finset.prod_pos (fun j _ => hgpos j)
  have hfprod : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => hf i)
  have hPn : P n = (∏ i, e i) / ∏ i, f i := by
    simp only [hP]
    rw [← Fin.prod_univ_eq_prod_range g n]
    have hfun : ∀ i : Fin n, g i.1 = e i / f i := by
      intro i; simp only [hg, dif_pos i.isLt]
    rw [Finset.prod_congr rfl (fun i _ => hfun i), eq_div_iff (ne_of_gt hfprod),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => div_mul_cancel₀ (e i) (ne_of_gt (hf i)))
  have hPn1 : (1 : ℝ) ≤ P n := by
    rw [hPn, le_div_iff₀ hfprod, one_mul]
    exact hgain
  refine ⟨fun i => P i.1, fun i => hPpos _, ?_⟩
  intro i
  have hn1 : 1 < n := by omega
  have hrot : (finRotate n i).1 = (i.1 + 1) % n := by
    have hh := congrArg Fin.val (finRotate_apply i)
    simpa [Fin.add_def, hn1] using hh
  have hstep : ∀ k (hk : k < n), P (k + 1) = P k * (e ⟨k, hk⟩ / f ⟨k, hk⟩) := by
    intro k hk
    simp only [hP, Finset.prod_range_succ]
    congr 1
    simp only [hg, dif_pos hk]
  rcases Nat.lt_or_ge (i.1 + 1) n with hc | hc
  · simp only [hrot, Nat.mod_eq_of_lt hc]
    have h := hstep i.1 i.isLt
    have hfi := hf i
    have hEq : P (i.1 + 1) = P i.1 * (e i / f i) := by simpa using h
    rw [hEq]
    have : f i * (P i.1 * (e i / f i)) = e i * P i.1 := by
      field_simp
    exact le_of_eq this
  · have hlast : i.1 + 1 = n := le_antisymm (Nat.succ_le_of_lt i.isLt) hc
    simp only [hrot, hlast, Nat.mod_self]
    have hP0 : P 0 = 1 := by simp [hP]
    rw [hP0, mul_one]
    have h := hstep i.1 i.isLt
    have hPn' : P (i.1 + 1) = P n := congrArg P hlast
    have hPnEq : P n = P i.1 * (e i / f i) := by
      rw [← hPn']; simpa using h
    have hfi := hf i
    have h2 : f i ≤ P i.1 * e i := by
      have hPn1' : (1 : ℝ) ≤ P i.1 * (e i / f i) := hPnEq ▸ hPn1
      have hmul := mul_le_mul_of_nonneg_right hPn1' (le_of_lt hfi)
      calc f i = 1 * f i := by ring
        _ ≤ (P i.1 * (e i / f i)) * f i := hmul
        _ = P i.1 * e i := by field_simp
    linarith [h2]

/-- Removing a leaf block preserves the strict source inequalities on the reduced species set.

The finite set U is the species side of the block and s₀ its unique separator. B is the
reaction side. Reactions outside the block meet U only at s₀, while reactions in the block
meet no species outside U. Positive multipliers on U turn the block reaction inequalities
into a nonpositive weighted block contribution. Since the full source inequalities are strict,
the exterior reactions must satisfy a strict source inequality at the separator. At species
outside U, removing B changes nothing. This is the algebraic leaf-removal step used after a
source-block decomposition has been obtained. -/
theorem source_inequalities_survive_leaf_block
    {Sp Rx : Type} [Fintype Sp] [DecidableEq Sp] [Fintype Rx] [DecidableEq Rx]
    (e f : Sp → Rx → ℝ) (w : Rx → ℝ)
    (U : Finset Sp) (B : Finset Rx) (s₀ : Sp) (M : Sp → ℝ)
    (hw : ∀ r, 0 ≤ w r)
    (hs₀ : s₀ ∈ U)
    (hM : ∀ s, s ∈ U → 0 < M s)
    (hsrc : ∀ s, (∑ r : Rx, e s r * w r) < ∑ r : Rx, f s r * w r)
    (hmult : ∀ r, r ∈ B →
      (∑ s ∈ U, f s r * M s) ≤ ∑ s ∈ U, e s r * M s)
    (houtside : ∀ s, s ∈ U → s ≠ s₀ → ∀ r, r ∉ B →
      e s r = 0 ∧ f s r = 0)
    (hblockOutside : ∀ r, r ∈ B → ∀ s, s ∉ U →
      e s r = 0 ∧ f s r = 0) :
    ∀ s, s ∉ U.erase s₀ →
      (∑ r ∈ Finset.univ \ B, e s r * w r) <
        ∑ r ∈ Finset.univ \ B, f s r * w r := by
  classical
  have hUnonempty : U.Nonempty := ⟨s₀, hs₀⟩
  have hstrict :
      (∑ s ∈ U, M s * (∑ r : Rx, e s r * w r)) <
        ∑ s ∈ U, M s * (∑ r : Rx, f s r * w r) := by
    refine Finset.sum_lt_sum_of_nonempty hUnonempty ?_
    intro s hs
    exact mul_lt_mul_of_pos_left (hsrc s) (hM s hs)
  have hswapE :
      (∑ s ∈ U, M s * (∑ r : Rx, e s r * w r)) =
        ∑ r : Rx, w r * (∑ s ∈ U, e s r * M s) := by
    calc
      _ = ∑ s ∈ U, ∑ r : Rx, M s * (e s r * w r) := by
        simp [Finset.mul_sum]
      _ = ∑ r : Rx, ∑ s ∈ U, M s * (e s r * w r) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s hs
        ring
  have hswapF :
      (∑ s ∈ U, M s * (∑ r : Rx, f s r * w r)) =
        ∑ r : Rx, w r * (∑ s ∈ U, f s r * M s) := by
    calc
      _ = ∑ s ∈ U, ∑ r : Rx, M s * (f s r * w r) := by
        simp [Finset.mul_sum]
      _ = ∑ r : Rx, ∑ s ∈ U, M s * (f s r * w r) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s hs
        ring
  have haggregate :
      (∑ r : Rx, w r * (∑ s ∈ U, e s r * M s)) <
        ∑ r : Rx, w r * (∑ s ∈ U, f s r * M s) := by
    simpa only [hswapE, hswapF] using hstrict
  have hblock :
      (∑ r ∈ B, w r * (∑ s ∈ U, f s r * M s)) ≤
        ∑ r ∈ B, w r * (∑ s ∈ U, e s r * M s) := by
    refine Finset.sum_le_sum ?_
    intro r hr
    exact mul_le_mul_of_nonneg_left (hmult r hr) (hw r)
  have hsplit (g : Rx → ℝ) :
      (∑ r : Rx, g r) =
        (∑ r ∈ B, g r) + ∑ r ∈ Finset.univ \ B, g r := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
  have hexterior :
      (∑ r ∈ Finset.univ \ B, w r * (∑ s ∈ U, e s r * M s)) <
        ∑ r ∈ Finset.univ \ B, w r * (∑ s ∈ U, f s r * M s) := by
    rw [hsplit (fun r => w r * (∑ s ∈ U, e s r * M s)),
      hsplit (fun r => w r * (∑ s ∈ U, f s r * M s))] at haggregate
    linarith
  have houterE (r : Rx) (hr : r ∈ Finset.univ \ B) :
      (∑ s ∈ U, e s r * M s) = e s₀ r * M s₀ := by
    rw [← Finset.add_sum_erase U (fun s => e s r * M s) hs₀]
    have hzero : (∑ s ∈ U.erase s₀, e s r * M s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rcases Finset.mem_erase.mp hs with ⟨hsne, hsU⟩
      obtain ⟨hcoef, _⟩ := houtside s hsU hsne r (Finset.mem_sdiff.mp hr).2
      rw [hcoef, zero_mul]
    rw [hzero, add_zero]
  have houterF (r : Rx) (hr : r ∈ Finset.univ \ B) :
      (∑ s ∈ U, f s r * M s) = f s₀ r * M s₀ := by
    rw [← Finset.add_sum_erase U (fun s => f s r * M s) hs₀]
    have hzero : (∑ s ∈ U.erase s₀, f s r * M s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rcases Finset.mem_erase.mp hs with ⟨hsne, hsU⟩
      obtain ⟨_, hcoef⟩ := houtside s hsU hsne r (Finset.mem_sdiff.mp hr).2
      rw [hcoef, zero_mul]
    rw [hzero, add_zero]
  have hexteriorSep :
      (∑ r ∈ Finset.univ \ B,
        w r * ((∑ s ∈ U, f s r * M s) - ∑ s ∈ U, e s r * M s)) =
        M s₀ *
          ((∑ r ∈ Finset.univ \ B, f s₀ r * w r) -
            ∑ r ∈ Finset.univ \ B, e s₀ r * w r) := by
    calc
      _ = ∑ r ∈ Finset.univ \ B,
          w r * (f s₀ r * M s₀ - e s₀ r * M s₀) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [houterF r hr, houterE r hr]
      _ = ∑ r ∈ Finset.univ \ B,
          M s₀ * (f s₀ r * w r - e s₀ r * w r) := by
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = M s₀ * ∑ r ∈ Finset.univ \ B,
          (f s₀ r * w r - e s₀ r * w r) := by
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_sub_distrib]
  have hseparator :
      (∑ r ∈ Finset.univ \ B, e s₀ r * w r) <
        ∑ r ∈ Finset.univ \ B, f s₀ r * w r := by
    have hdiff :
        0 < ∑ r ∈ Finset.univ \ B,
          w r * ((∑ s ∈ U, f s r * M s) - ∑ s ∈ U, e s r * M s) := by
      calc
        0 <
            (∑ r ∈ Finset.univ \ B, w r * (∑ s ∈ U, f s r * M s)) -
              ∑ r ∈ Finset.univ \ B, w r * (∑ s ∈ U, e s r * M s) :=
          sub_pos.mpr hexterior
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    rw [hexteriorSep] at hdiff
    have hflux :
        0 < (∑ r ∈ Finset.univ \ B, f s₀ r * w r) -
          ∑ r ∈ Finset.univ \ B, e s₀ r * w r := by
      nlinarith [hM s₀ hs₀]
    linarith
  intro s hsReduced
  by_cases hs₀' : s = s₀
  · simpa [hs₀'] using hseparator
  · have hsnotU : s ∉ U := by
      intro hsU
      exact hsReduced (Finset.mem_erase.mpr ⟨hs₀', hsU⟩)
    have hblockE : (∑ r ∈ B, e s r * w r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [(hblockOutside r hr s hsnotU).1, zero_mul]
    have hblockF : (∑ r ∈ B, f s r * w r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [(hblockOutside r hr s hsnotU).2, zero_mul]
    have hsourceE :
        (∑ r : Rx, e s r * w r) =
          ∑ r ∈ Finset.univ \ B, e s r * w r := by
      rw [hsplit, hblockE, zero_add]
    have hsourceF :
        (∑ r : Rx, f s r * w r) =
          ∑ r ∈ Finset.univ \ B, f s r * w r := by
      rw [hsplit, hblockF, zero_add]
    have hs := hsrc s
    rw [hsourceE, hsourceF] at hs
    exact hs

/-- **S-block leaf removal (Shinar--Feinberg §5.9, species-block case).**

The species-side counterpart of `source_inequalities_survive_leaf_block`.  The block's species
side is `U`, its reactions `B`, and `s₀` its unique separator.  The sharpened separator
inequality (40) — the source inequality restricted to the reactions *outside* the block, strict
— arrives as `hseparator`; for an end species-block cycle it is produced by
`sharpened_source_inequality_at_cycle_separator`, whose conclusion over `F \ {cycle pair}`
is exactly this sum once degree-two adjacency of the separator (Definition 5.9) identifies the
in-block reactions at `s₀` with the cycle pair.  This lemma then performs the restriction step
of §5.9: after discarding the block's reactions and every block species except the separator,
the reduced system still carries a strict source inequality at each species it retains.

At the separator the sharpened inequality *is* the reduced inequality; at a species `s ∉ U` the
block's reactions contribute nothing (`hblockOutside`), so the full source inequality already is
the reduced one.  The remaining block species drop out of the system, exactly as §5.9
prescribes.  Paired with `source_inequalities_survive_leaf_block` (reaction-block case) this is
the whole of the leaf step; iterating both down the block tree (`SrBlocks`) reduces any source
to a single block with no separating vertex, where `no_degree_two_causal_cycle` or
`weighted_source_inequalities_infeasible_of_unit_graph` contradicts the surviving system. -/
theorem source_inequalities_survive_leaf_SBlock
    {Sp Rx : Type} [Fintype Sp] [DecidableEq Sp] [Fintype Rx] [DecidableEq Rx]
    (e f : Sp → Rx → ℝ) (w : Rx → ℝ)
    (U : Finset Sp) (B : Finset Rx) (s₀ : Sp)
    (hsrc : ∀ s, (∑ r : Rx, e s r * w r) < ∑ r : Rx, f s r * w r)
    (hseparator : (∑ r ∈ Finset.univ \ B, e s₀ r * w r) <
        ∑ r ∈ Finset.univ \ B, f s₀ r * w r)
    (hblockOutside : ∀ r, r ∈ B → ∀ s, s ∉ U → e s r = 0 ∧ f s r = 0) :
    ∀ s, s ∉ U.erase s₀ →
      (∑ r ∈ Finset.univ \ B, e s r * w r) <
        ∑ r ∈ Finset.univ \ B, f s r * w r := by
  intro s hs
  by_cases hs₀' : s = s₀
  · simpa [hs₀'] using hseparator
  · have hsnotU : s ∉ U := by
      intro hsU
      exact hs (Finset.mem_erase.mpr ⟨hs₀', hsU⟩)
    have hblockE : (∑ r ∈ B, e s r * w r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [(hblockOutside r hr s hsnotU).1, zero_mul]
    have hblockF : (∑ r ∈ B, f s r * w r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [(hblockOutside r hr s hsnotU).2, zero_mul]
    have hsplit (g : Rx → ℝ) :
        (∑ r : Rx, g r) = (∑ r ∈ B, g r) + ∑ r ∈ Finset.univ \ B, g r := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
    have hs' := hsrc s
    rw [hsplit (fun r => e s r * w r), hsplit (fun r => f s r * w r),
      hblockE, hblockF, zero_add, zero_add] at hs'
    exact hs'

/-- **Reaction-block leaf reduction from the simple-cycle hypothesis
(Shinar--Feinberg §5.8.2, (39); §5.9, (40)).**

`source_inequalities_survive_leaf_block` performs the §5.9 reduction for a reaction-block leaf
once positive species multipliers satisfying the dual block relations are in hand.  This wrapper
produces those multipliers from the hypothesis the paper actually assumes — no directed cycle of
the block is stoichiometrically expansive — via Proposition 5.12 in its simple-cycle form
(`CRNT.exists_feasible_multipliers_of_simple`, the same machinery
`weighted_source_inequalities_infeasible_of_unit_graph` feeds).

The block's reactions `B` are units inside the species side `U` (Definition 5.9: an R-block has
every reaction node adjacent to exactly two species of the block), source reactions outside `B`
vanish on `U` outside the separator (`houtside`: a non-separating species has no source edges
leaving the block), and `hsimple` bounds the gains of the simple cycles of the block's unit
graph.  Discharging `hsimple` is condition (i) of Theorem 2.1 together with Proposition 5.10
(every cycle of a source is even, `SrProp510`); the conclusion is the reduced-system shape of
`source_inequalities_survive_leaf_block`, ready for the next leaf iteration. -/
theorem source_inequalities_survive_leaf_block_of_simple
    {Sp Rx : Type} [Fintype Sp] [DecidableEq Sp] [Nonempty Sp]
      [Fintype Rx] [DecidableEq Rx] [Nonempty Rx]
    (e f : Sp → Rx → ℝ) (w : Rx → ℝ)
    (U : Finset Sp) (B : Finset Rx) (s₀ : Sp)
    (src tgt : Rx → Sp) (eb fb : Rx → ℝ)
    (hw : ∀ r, 0 ≤ w r)
    (hs₀ : s₀ ∈ U)
    (hsrc : ∀ s, (∑ r : Rx, e s r * w r) < ∑ r : Rx, f s r * w r)
    (hsrcU : ∀ r, r ∈ B → src r ∈ U)
    (htgtU : ∀ r, r ∈ B → tgt r ∈ U)
    (heb : ∀ r, r ∈ B → 0 < eb r)
    (hunitE : ∀ r, r ∈ B → ∀ s, e s r = if s = src r then eb r else 0)
    (hunitF : ∀ r, r ∈ B → ∀ s, f s r = if s = tgt r then fb r else 0)
    (houtside : ∀ s, s ∈ U → s ≠ s₀ → ∀ r, r ∉ B → e s r = 0 ∧ f s r = 0)
    (hsimple : ∀ (x : Sp) (q : List Sp), (x :: q).Nodup →
        CRNT.seqGain
          (fun u v => max 0 (Finset.univ.sup' Finset.univ_nonempty (fun r =>
            if r ∈ B ∧ src r = u ∧ tgt r = v then fb r / eb r else 0)))
          (x :: q ++ [x]) ≤ 1) :
    ∀ s, s ∉ U.erase s₀ →
      (∑ r ∈ Finset.univ \ B, e s r * w r) <
        ∑ r ∈ Finset.univ \ B, f s r * w r := by
  classical
  let G : Sp → Sp → ℝ := fun u v =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun r =>
      if r ∈ B ∧ src r = u ∧ tgt r = v then fb r / eb r else 0))
  have hG : ∀ u v, 0 ≤ G u v := fun u v => le_max_left 0 _
  obtain ⟨M, hMpos, hmultG⟩ :=
    CRNT.exists_feasible_multipliers_of_simple G hG (by simpa [G] using hsimple)
  -- every block reaction obeys the dual inequality against the multipliers
  have hreactionBound (r : Rx) (hr : r ∈ B) : fb r * M (tgt r) ≤ eb r * M (src r) := by
    have hub : fb r / eb r ≤ G (src r) (tgt r) := by
      dsimp [G]
      have hle := Finset.le_sup' (fun r' : Rx =>
          if r' ∈ B ∧ src r' = src r ∧ tgt r' = tgt r then fb r' / eb r' else (0 : ℝ))
        (Finset.mem_univ r)
      have hEq : (if r ∈ B ∧ src r = src r ∧ tgt r = tgt r then fb r / eb r else (0 : ℝ))
          = fb r / eb r := by simp [hr]
      rw [hEq] at hle
      exact le_trans hle (le_max_right _ _)
    have hgain : (fb r / eb r) * M (tgt r) ≤ M (src r) :=
      le_trans (mul_le_mul_of_nonneg_right hub (le_of_lt (hMpos (tgt r))))
        (hmultG (src r) (tgt r))
    calc fb r * M (tgt r) = eb r * ((fb r / eb r) * M (tgt r)) := by
          field_simp [ne_of_gt (heb r hr)]
        _ ≤ eb r * M (src r) :=
          mul_le_mul_of_nonneg_left hgain (le_of_lt (heb r hr))
  -- block reactions contribute only on `U`
  have hblockOutside : ∀ r, r ∈ B → ∀ s, s ∉ U → e s r = 0 ∧ f s r = 0 := by
    intro r hr s hs
    have hne1 : s ≠ src r := by
      intro heq
      apply hs
      rw [heq]
      exact hsrcU r hr
    have hne2 : s ≠ tgt r := by
      intro heq
      apply hs
      rw [heq]
      exact htgtU r hr
    constructor
    · rw [hunitE r hr s, if_neg hne1]
    · rw [hunitF r hr s, if_neg hne2]
  -- the multiplier relations lift to the block-reaction sums over `U`
  have hmult : ∀ r, r ∈ B →
      (∑ s ∈ U, f s r * M s) ≤ ∑ s ∈ U, e s r * M s := by
    intro r hr
    have hfE : (∑ s ∈ U, f s r * M s) = fb r * M (tgt r) := by
      have h1 : (∑ s ∈ U, f s r * M s) =
          ∑ s ∈ U, (if s = tgt r then fb r else 0) * M s :=
        Finset.sum_congr rfl (fun s _ => by rw [hunitF r hr s])
      have h2 : (∑ s ∈ U, (if s = tgt r then fb r else 0) * M s) =
          ∑ s ∈ U, if s = tgt r then fb r * M s else 0 :=
        Finset.sum_congr rfl (fun s _ => by rw [ite_mul]; simp)
      rw [h1, h2, Finset.sum_ite_eq', if_pos (htgtU r hr)]
    have heE : (∑ s ∈ U, e s r * M s) = eb r * M (src r) := by
      have h1 : (∑ s ∈ U, e s r * M s) =
          ∑ s ∈ U, (if s = src r then eb r else 0) * M s :=
        Finset.sum_congr rfl (fun s _ => by rw [hunitE r hr s])
      have h2 : (∑ s ∈ U, (if s = src r then eb r else 0) * M s) =
          ∑ s ∈ U, if s = src r then eb r * M s else 0 :=
        Finset.sum_congr rfl (fun s _ => by rw [ite_mul]; simp)
      rw [h1, h2, Finset.sum_ite_eq', if_pos (hsrcU r hr)]
    rw [hfE, heE]
    exact hreactionBound r hr
  exact source_inequalities_survive_leaf_block e f w U B s₀ M hw hs₀
    (fun s _ => hMpos s) hsrc hmult houtside hblockOutside

/-- **The multiplier contradiction (Shinar--Feinberg 5.8), as pure algebra.**

This is the engine of the end reaction-block argument, stated without any reaction-network
content so that it can be reused wherever the source inequalities appear.

`w r` is the magnitude `|α r|` carried by a reaction, `f s r` and `e s r` are the incoming and
outgoing stoichiometric weights of species `s` on reaction `r`, and `M` is a positive multiplier
per species.  If every species satisfies its source inequality (incoming strictly exceeds
outgoing) while every reaction satisfies the dual inequality against the multipliers (incoming
weighted by `M` is at most outgoing weighted by `M`), the two cannot hold together: multiplying
each species inequality by its multiplier and exchanging the order of summation turns the first
family into a statement the second family contradicts.

Shinar--Feinberg obtain the multipliers `M` from the absence of a stoichiometrically expansive
directed cycle (their Proposition 5.12); that existence result is formalized in this repository
as `CRNT.exists_feasible_multipliers` and `CRNT.exists_feasible_multipliers_of_simple`
(`CRNT.Multistationarity.GainPotential`), which `weighted_source_inequalities_infeasible_of_unit_graph`
feeds with the simple-cycle hypothesis. -/
theorem weighted_source_inequalities_infeasible
    {Sp Rx : Type} [Fintype Sp] [Fintype Rx] [Nonempty Sp]
    (w : Rx → ℝ) (hw : ∀ r, 0 ≤ w r)
    (f e : Sp → Rx → ℝ)
    (M : Sp → ℝ) (hM : ∀ s, 0 < M s)
    (hsrc : ∀ s, (∑ r, e s r * w r) < ∑ r, f s r * w r)
    (hmult : ∀ r, (∑ s, f s r * M s) ≤ ∑ s, e s r * M s) :
    False := by
  classical
  -- Multiply each species inequality by its positive multiplier and add them up.
  have hstrict : (∑ s, M s * ∑ r, e s r * w r) < ∑ s, M s * ∑ r, f s r * w r := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro s _
    exact (mul_lt_mul_of_pos_left (hsrc s) (hM s))
  -- Exchange the order of summation on both sides.
  have hswapF : (∑ s, M s * ∑ r, f s r * w r) = ∑ r, w r * ∑ s, f s r * M s := by
    calc (∑ s, M s * ∑ r, f s r * w r)
        = ∑ s, ∑ r, M s * (f s r * w r) := by simp [Finset.mul_sum]
      _ = ∑ r, ∑ s, M s * (f s r * w r) := Finset.sum_comm
      _ = ∑ r, w r * ∑ s, f s r * M s := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro s _
          ring
  have hswapE : (∑ s, M s * ∑ r, e s r * w r) = ∑ r, w r * ∑ s, e s r * M s := by
    calc (∑ s, M s * ∑ r, e s r * w r)
        = ∑ s, ∑ r, M s * (e s r * w r) := by simp [Finset.mul_sum]
      _ = ∑ r, ∑ s, M s * (e s r * w r) := Finset.sum_comm
      _ = ∑ r, w r * ∑ s, e s r * M s := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro s _
          ring
  -- The dual inequalities make the exchanged sums point the other way.
  have hle : (∑ r, w r * ∑ s, f s r * M s) ≤ ∑ r, w r * ∑ s, e s r * M s := by
    refine Finset.sum_le_sum ?_
    intro r _
    exact mul_le_mul_of_nonneg_left (hmult r) (hw r)
  rw [hswapF, hswapE] at hstrict
  exact absurd hstrict (not_lt.mpr hle)

/-- **The reaction-block source contradiction from cycle gains.**

Each reaction in an R-block contributes one directed causal unit from `source r` to `target r`.
Its outgoing and incoming edge labels are `e r` and `f r`, and `w r` is the reaction magnitude.
If the source inequality is strict at every species and every simple directed cycle has gain at
most one, the gain-potential theorem supplies positive species multipliers.  The resulting
reaction-wise inequalities contradict the source inequalities by
`weighted_source_inequalities_infeasible`.

Parallel causal units are retained: the gain of a species pair is the maximum over all reactions
joining that ordered pair.  A network-specific R-block proof only needs to establish the simple
cycle bound from the s-cycle condition. -/
theorem weighted_source_inequalities_infeasible_of_unit_graph
    {Sp Rx : Type} [Fintype Sp] [DecidableEq Sp] [Nonempty Sp]
    [Fintype Rx] [Nonempty Rx]
    (source target : Rx → Sp) (e f w : Rx → ℝ)
    (he : ∀ r, 0 < e r) (hf : ∀ r, 0 < f r) (hw : ∀ r, 0 ≤ w r)
    (hsrc : ∀ s,
      (∑ r, (if s = source r then e r else 0) * w r) <
        ∑ r, (if s = target r then f r else 0) * w r)
    (hsimple : ∀ (s : Sp) (q : List Sp), (s :: q).Nodup →
      CRNT.seqGain
        (fun u v => max 0 (Finset.univ.sup' Finset.univ_nonempty (fun r =>
          if source r = u ∧ target r = v then f r / e r else 0)))
        (s :: q ++ [s]) ≤ 1) :
    False := by
  classical
  let G : Sp → Sp → ℝ := fun u v =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun r =>
      if source r = u ∧ target r = v then f r / e r else 0))
  have hG : ∀ u v, 0 ≤ G u v := by
    intro u v
    exact le_max_left 0 _
  obtain ⟨M, hM, hmultG⟩ :=
    CRNT.exists_feasible_multipliers_of_simple G hG (by simpa [G] using hsimple)
  let ein : Sp → Rx → ℝ := fun s r => if s = target r then f r else 0
  let eout : Sp → Rx → ℝ := fun s r => if s = source r then e r else 0
  have hsourceGain (r : Rx) : f r / e r ≤ G (source r) (target r) := by
    dsimp [G]
    calc
      f r / e r ≤ Finset.univ.sup' Finset.univ_nonempty (fun q =>
          if source q = source r ∧ target q = target r then f q / e q else 0) := by
        have hle := Finset.le_sup' (fun q : Rx =>
            if source q = source r ∧ target q = target r then f q / e q else (0 : ℝ))
            (Finset.mem_univ r)
        have hEq : (if source r = source r ∧ target r = target r then
            f r / e r else (0 : ℝ)) = f r / e r := by simp
        rw [hEq] at hle
        exact hle
      _ ≤ max 0 _ := le_max_right _ _
  have hreactionBound (r : Rx) : f r * M (target r) ≤ e r * M (source r) := by
    have hgain : (f r / e r) * M (target r) ≤ M (source r) := by
      exact le_trans
        (mul_le_mul_of_nonneg_right (hsourceGain r) (le_of_lt (hM (target r))))
        (hmultG (source r) (target r))
    calc
      f r * M (target r) = e r * ((f r / e r) * M (target r)) := by
        field_simp [ne_of_gt (he r)]
      _ ≤ e r * M (source r) :=
        mul_le_mul_of_nonneg_left hgain (le_of_lt (he r))
  have hfin (r : Rx) : (∑ s, ein s r * M s) = f r * M (target r) := by
    rw [Finset.sum_eq_single (target r)]
    · simp [ein]
    · intro s _ hne
      simp [ein, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hfout (r : Rx) : (∑ s, eout s r * M s) = e r * M (source r) := by
    rw [Finset.sum_eq_single (source r)]
    · simp [eout]
    · intro s _ hne
      simp [eout, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hmult : ∀ r, (∑ s, ein s r * M s) ≤ ∑ s, eout s r * M s := by
    intro r
    rw [hfin, hfout]
    exact hreactionBound r
  exact weighted_source_inequalities_infeasible w hw ein eout M hM
    (by simpa [ein, eout] using hsrc) hmult

/-- **The end species-block contradiction (Shinar--Feinberg 5.7.1), formalized.**

Suppose a strong-concordance witness gives an even true-SR cycle along which, at each species,
one cycle reaction is causal and the other opposes it, while every remaining reaction contributes
nonpositively after multiplication by the species sign. Then no such witness exists. This permits
the off-block terms at a separating species that occur in the published source argument.

With an explicit net-cycle identity, the contradiction itself needs no reactant/product
separation. The full theorem still requires the graph decomposition that produces these local
sign conditions from a general source. -/
theorem no_degree_two_causal_cycle (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    {n : ℕ} (C : N.TrueSRCycle n) (hEven : C.Even)
    (hsc : C.SCycleNet)
    (hrep : ∀ i, (C.leftEdge i).representative = (C.rightEdge i).representative)
    (hσ : ∀ i, σ (C.species i) ≠ 0)
    (hcausal : ∀ i, 0 < (α (Sum.inl (C.rightEdge i).representative) *
        N.reactionVector (C.rightEdge i).representative (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)))
    (hopp : ∀ i, (α (Sum.inl (C.leftEdge (finRotate n i)).representative) *
        N.reactionVector (C.leftEdge (finRotate n i)).representative
          (C.species (finRotate n i))) * σ (C.species (finRotate n i)) < 0)
    (hrest : ∀ i, ∀ r : N.R,
      r ≠ (C.rightEdge i).representative →
      r ≠ (C.leftEdge (finRotate n i)).representative →
      (α (Sum.inl r) * N.reactionVector r (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) ≤ 0) :
    False := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) C.nontrivial)⟩
  have hn2 : 2 ≤ n := C.nontrivial
  -- every edge's net coefficient is the absolute reaction-vector coordinate at its species
  have hnet : ∀ e : N.TrueSREdge,
      e.netCoeff = |N.reactionVector e.representative e.species| := by
    intro e; rw [TrueSREdge.netCoeff, reactionVector_apply]
  -- the rotation has no fixed point
  have hrot : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    rw [finRotate_apply] at hv
    have hn1 : 1 < n := by omega
    simp only [Fin.add_def, Fin.val_one', Nat.mod_eq_of_lt hn1] at hv
    have hlt : i.val < n := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) n with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  -- the cycle's `right_species` field is phrased with an explicit `% n`; bridge it to `finRotate`
  have hrotEq : ∀ i : Fin n, finRotate n i =
      (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := by
    intro i
    apply Fin.ext
    have hn1 : 1 < n := by omega
    rw [finRotate_apply]
    simp [Fin.add_def, Nat.mod_eq_of_lt hn1]
  have hrightSp : ∀ i : Fin n, (C.rightEdge i).species = C.species (finRotate n i) := by
    intro i
    rw [C.right_species i, hrotEq i]
  -- distinct cycle positions carry distinct concrete representatives
  have hrepne : ∀ i : Fin n, (C.rightEdge i).representative ≠
      (C.leftEdge (finRotate n i)).representative := by
    intro i h
    have h1 : C.reaction i = C.reaction (finRotate n i) := by
      have hr := (C.rightEdge i).representative_class
      have hl := (C.leftEdge (finRotate n i)).representative_class
      rw [C.right_reaction i] at hr
      rw [C.left_reaction (finRotate n i)] at hl
      rw [← hr, ← hl, h]
    exact hrot i (C.reaction_injective h1.symm)
  set a : Fin n → ℝ := fun i => |α (Sum.inl (C.rightEdge i).representative)| with ha_def
  have hapos : ∀ i, 0 < a i := by
    intro i
    have h := hcausal i
    have hne : α (Sum.inl (C.rightEdge i).representative) ≠ 0 := by
      intro hz; rw [hz, zero_mul, zero_mul] at h; exact lt_irrefl 0 h
    simpa [ha_def] using abs_pos.mpr hne
  -- the right edges have positive net coefficient, from the causal term being nonzero
  have hRpos : ∀ i, 0 < (C.rightEdge i).netCoeff := by
    intro i
    rw [hnet, hrightSp i]
    refine abs_pos.mpr ?_
    intro hz
    have h := hcausal i
    rw [hz, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  -- the left edges likewise, from the opposing term; rotation is surjective so every index
  -- is of the form `finRotate n i`
  have hLpos : ∀ j, 0 < (C.leftEdge j).netCoeff := by
    intro j
    obtain ⟨i, hi⟩ := (finRotate n).surjective j
    subst hi
    rw [hnet, C.left_species (finRotate n i)]
    refine abs_pos.mpr ?_
    intro hz
    have h := hopp i
    rw [hz, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  have hgain : ∀ i, (C.leftEdge (finRotate n i)).netCoeff * a (finRotate n i) <
      (C.rightEdge i).netCoeff * a i := by
    intro i
    have hgt := N.gain_of_two_term_flux_of_nonpos_rest W (hσ (finRotate n i)) (hrepne i)
      (fun r h1 h2 => hrest i r h1 h2) (hcausal i) (hopp i)
    rw [hnet (C.leftEdge (finRotate n i)), hnet (C.rightEdge i),
      C.left_species (finRotate n i), hrightSp i, ha_def]
    simp only
    rw [hrep (finRotate n i)] at hgt ⊢
    ring_nf at hgt ⊢
    linarith [hgt]
  exact TrueSRCycle.no_strict_gain_net' N C hsc hLpos hRpos a hapos hgain

variable {S : Type} [DecidableEq S] [Fintype S]

noncomputable local instance instTrueReactionFintype (N : Network S) :
    Fintype N.TrueReaction := Fintype.ofFinite _

/-- The net witness flux at a species, after summing all non-flow channels in one true-reaction
class. -/
noncomputable def trueInternalClassFlux (N : Network S)
    (α : N.fullyOpen.R → ℝ) (ρ : N.TrueReaction) (s : S) : ℝ := by
  classical
  exact ∑ r ∈ N.nonflowOriginalChannels.filter (fun r => N.trueReaction r = ρ),
    α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s

/-- Summing class fluxes recovers the complete internal-channel flux. -/
theorem sum_trueInternalClassFlux (N : Network S)
    (α : N.fullyOpen.R → ℝ) (s : S) :
    (∑ ρ : N.TrueReaction, N.trueInternalClassFlux α ρ s) =
      ∑ r ∈ N.nonflowOriginalChannels,
        α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s := by
  classical
  unfold trueInternalClassFlux
  exact Finset.sum_fiberwise N.nonflowOriginalChannels N.trueReaction
    (fun r => α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s)

/-- Strong concordance makes the sum of the internal class fluxes strictly positive at every
active species. Flow-channel terms have already been removed by the source lemma. -/
theorem trueInternalClassFlux_mul_sigma_pos (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) {s : S} (hs : σ s ≠ 0) :
    0 < ∑ ρ : N.TrueReaction,
      (N.trueInternalClassFlux α ρ s) * σ s := by
  calc
    0 < (∑ r ∈ N.nonflowOriginalChannels,
        (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s) * σ s) :=
      N.internal_flux_mul_sigma_pos_on_nonflow_channels hflow W hs
    _ = ∑ ρ : N.TrueReaction, (N.trueInternalClassFlux α ρ s) * σ s := by
      calc
        _ = (∑ r ∈ N.nonflowOriginalChannels,
            α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s) * σ s := by
              rw [Finset.sum_mul]
        _ = (∑ ρ : N.TrueReaction, N.trueInternalClassFlux α ρ s) * σ s := by
              rw [N.sum_trueInternalClassFlux]
        _ = ∑ ρ : N.TrueReaction, (N.trueInternalClassFlux α ρ s) * σ s := by
              rw [Finset.sum_mul]

/-- In a positive source flux sum, a selected negative reaction-class term is smaller in
magnitude than a selected positive term when all remaining class terms are nonpositive. -/
theorem trueInternalClassFlux_two_term_gain (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {s : S}
    (F : Finset N.TrueReaction) {ρpos ρneg : N.TrueReaction} (hne : ρpos ≠ ρneg)
    (hmemPos : ρpos ∈ F) (hmemNeg : ρneg ∈ F)
    (hrest : ∀ ρ ∈ F, ρ ≠ ρpos → ρ ≠ ρneg →
      (N.trueInternalClassFlux α ρ s) * σ s ≤ 0)
    (hsum : 0 < ∑ ρ ∈ F, (N.trueInternalClassFlux α ρ s) * σ s)
    (hpos : 0 < (N.trueInternalClassFlux α ρpos s) * σ s)
    (hneg : (N.trueInternalClassFlux α ρneg s) * σ s < 0) :
    |(N.trueInternalClassFlux α ρneg s) * σ s| <
      |(N.trueInternalClassFlux α ρpos s) * σ s| := by
  classical
  let pair : Finset N.TrueReaction := {ρpos, ρneg}
  have hpairSub : pair ⊆ F := by
    intro ρ hρ
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with hρ | hρ
    · simpa [hρ] using hmemPos
    · simpa [hρ] using hmemNeg
  have hrestSum : (∑ ρ ∈ F \ pair,
      (N.trueInternalClassFlux α ρ s) * σ s) ≤ 0 := by
    apply Finset.sum_nonpos
    intro ρ hρ
    have hF : ρ ∈ F := (Finset.mem_sdiff.mp hρ).1
    have hpair : ρ ∉ pair := (Finset.mem_sdiff.mp hρ).2
    have hρpos : ρ ≠ ρpos := by
      intro heq
      apply hpair
      simp [pair, heq]
    have hρneg : ρ ≠ ρneg := by
      intro heq
      apply hpair
      simp [pair, heq]
    exact hrest ρ hF hρpos hρneg
  have hsplit : (∑ ρ ∈ F, (N.trueInternalClassFlux α ρ s) * σ s) =
      (∑ ρ ∈ pair, (N.trueInternalClassFlux α ρ s) * σ s) +
        (∑ ρ ∈ F \ pair, (N.trueInternalClassFlux α ρ s) * σ s) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset hpairSub).symm
  have hpairSum :
      (∑ ρ ∈ pair, (N.trueInternalClassFlux α ρ s) * σ s) =
        (N.trueInternalClassFlux α ρpos s) * σ s +
          (N.trueInternalClassFlux α ρneg s) * σ s := by
    simp only [pair, Finset.sum_pair hne]
  have hpairPos :
      0 < (N.trueInternalClassFlux α ρpos s) * σ s +
        (N.trueInternalClassFlux α ρneg s) * σ s := by
    rw [hsplit, hpairSum] at hsum
    linarith [hrestSum]
  rw [abs_of_pos hpos, abs_of_neg hneg]
  linarith

/-- Aggregate form of the degree-two source-block contradiction.  It works directly with
true-reaction fluxes: at each cycle species the selected incoming class is strictly positive,
the next class is strictly negative, and every other class in the source contributes
nonpositively.  The shared representative and scalar-vector relation transfer the strict
two-term comparison to the cycle's net edge labels. -/
theorem no_degree_two_aggregate_causal_cycle (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ}
    (C : N.TrueSRCycle n) (hsc : C.SCycleNet)
    (F : Finset N.TrueReaction) (β : Fin n → ℝ)
    (hrep : ∀ i, (C.leftEdge i).representative = (C.rightEdge i).representative)
    (hbeta : ∀ i t, N.trueInternalClassFlux α (C.reaction i) t =
      β i * N.reactionVector (C.rightEdge i).representative t)
    (hclass : ∀ i, C.reaction i ∈ F)
    (hsum : ∀ i, 0 < ∑ ρ ∈ F,
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)))
    (hcausal : ∀ i, 0 < (N.trueInternalClassFlux α (C.reaction i)
      (C.species (finRotate n i))) * σ (C.species (finRotate n i)))
    (hopp : ∀ i, (N.trueInternalClassFlux α (C.reaction (finRotate n i))
      (C.species (finRotate n i))) * σ (C.species (finRotate n i)) < 0)
    (hrest : ∀ i ρ, ρ ∈ F → ρ ≠ C.reaction i →
      ρ ≠ C.reaction (finRotate n i) →
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) ≤ 0) :
    False := by
  classical
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) C.nontrivial)⟩
  have hn2 : 2 ≤ n := C.nontrivial
  have hrotVal : ∀ i : Fin n, (finRotate n i).1 = (i.1 + 1) % n := by
    intro i
    have hn1 : 1 < n := by omega
    have h := congrArg Fin.val (finRotate_apply i)
    simpa [Fin.add_def, hn1] using h
  have hrotNe : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    rw [hrotVal i] at hv
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.1 + 1) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq' : i.1 + 1 = n := by omega
      rw [heq', Nat.mod_self] at hv
      omega
  have hreactionNe : ∀ i : Fin n, C.reaction i ≠ C.reaction (finRotate n i) := by
    intro i heq
    apply hrotNe i
    exact (C.reaction_injective heq).symm
  have hnet : ∀ e : N.TrueSREdge,
      e.netCoeff = |N.reactionVector e.representative e.species| := by
    intro e
    rw [TrueSREdge.netCoeff, reactionVector_apply]
  have hnetPos (e : N.TrueSREdge) : 0 < e.netCoeff := by
    have hcoeff : 0 < (e.coeff : ℝ) := by exact_mod_cast e.coeff_pos
    have hcoeffEq := N.edge_coeff_eq_abs_reactionVector hsep e
    have hEq : e.netCoeff = (e.coeff : ℝ) := (hnet e).trans hcoeffEq.symm
    rw [hEq]
    exact hcoeff
  have hrightSpecies (i : Fin n) :
      (C.rightEdge i).species = C.species (finRotate n i) := by
    rw [C.right_species i]
    exact congrArg C.species (Fin.ext (hrotVal i).symm)
  have hLnet (i : Fin n) :
      (C.leftEdge (finRotate n i)).netCoeff =
        |N.reactionVector (C.rightEdge (finRotate n i)).representative
          (C.species (finRotate n i))| := by
    calc
      _ = |N.reactionVector (C.leftEdge (finRotate n i)).representative
          (C.leftEdge (finRotate n i)).species| := hnet _
      _ = |N.reactionVector (C.rightEdge (finRotate n i)).representative
          (C.species (finRotate n i))| := by
        rw [hrep (finRotate n i), C.left_species]
  have hRnet (i : Fin n) :
      (C.rightEdge i).netCoeff =
        |N.reactionVector (C.rightEdge i).representative
          (C.species (finRotate n i))| := by
    calc
      _ = |N.reactionVector (C.rightEdge i).representative
          (C.rightEdge i).species| := hnet _
      _ = |N.reactionVector (C.rightEdge i).representative
          (C.species (finRotate n i))| := by rw [hrightSpecies i]
  have hLpos : ∀ i, 0 < (C.leftEdge i).netCoeff := by
    intro i
    exact hnetPos (C.leftEdge i)
  have hRpos : ∀ i, 0 < (C.rightEdge i).netCoeff := by
    intro i
    exact hnetPos (C.rightEdge i)
  have hbetaNe : ∀ i : Fin n, β i ≠ 0 := by
    intro i hz
    have h := hcausal i
    rw [hbeta i (C.species (finRotate n i)), hz, zero_mul, zero_mul] at h
    exact (lt_irrefl 0) h
  have ha : ∀ i, 0 < |β i| := fun i => abs_pos.mpr (hbetaNe i)
  have hineq : ∀ i,
      (C.leftEdge (finRotate n i)).netCoeff * |β (finRotate n i)| <
        (C.rightEdge i).netCoeff * |β i| := by
    intro i
    have hsigma : σ (C.species (finRotate n i)) ≠ 0 := by
      intro hz
      have h := hcausal i
      rw [hz, mul_zero] at h
      exact (lt_irrefl 0) h
    have hterm := N.trueInternalClassFlux_two_term_gain F (hreactionNe i)
      (hclass i) (hclass (finRotate n i)) (hrest i) (hsum i)
      (hcausal i) (hopp i)
    have hflux :
        |N.trueInternalClassFlux α (C.reaction (finRotate n i))
          (C.species (finRotate n i))| <
        |N.trueInternalClassFlux α (C.reaction i)
          (C.species (finRotate n i))| := by
      rw [abs_mul, abs_mul] at hterm
      exact lt_of_mul_lt_mul_right hterm (le_of_lt (abs_pos.mpr hsigma))
    have hweighted := hflux
    rw [hbeta (finRotate n i) (C.species (finRotate n i)),
      hbeta i (C.species (finRotate n i)), abs_mul, abs_mul] at hweighted
    calc
      (C.leftEdge (finRotate n i)).netCoeff * |β (finRotate n i)| =
          |β (finRotate n i)| *
            |N.reactionVector (C.rightEdge (finRotate n i)).representative
              (C.species (finRotate n i))| := by rw [hLnet]; ring
      _ < |β i| * |N.reactionVector (C.rightEdge i).representative
            (C.species (finRotate n i))| := hweighted
      _ = (C.rightEdge i).netCoeff * |β i| := by rw [hRnet]; ring
  exact TrueSRCycle.no_strict_gain_net' N C hsc hLpos hRpos (fun i => |β i|) ha hineq

/-- A source cycle cannot account for all positive aggregate terms at its species.  Otherwise
the degree-two aggregate contradiction applies.  This is the first forced ear attachment that
the source-block argument must then analyze. -/
theorem exists_positive_off_cycle_aggregate_class (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ}
    (C : N.TrueSRCycle n) (hsc : C.SCycleNet)
    (F : Finset N.TrueReaction) (β : Fin n → ℝ)
    (hrep : ∀ i, (C.leftEdge i).representative = (C.rightEdge i).representative)
    (hbeta : ∀ i t, N.trueInternalClassFlux α (C.reaction i) t =
      β i * N.reactionVector (C.rightEdge i).representative t)
    (hclass : ∀ i, C.reaction i ∈ F)
    (hsum : ∀ i, 0 < ∑ ρ ∈ F,
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)))
    (hcausal : ∀ i, 0 < (N.trueInternalClassFlux α (C.reaction i)
      (C.species (finRotate n i))) * σ (C.species (finRotate n i)))
    (hopp : ∀ i, (N.trueInternalClassFlux α (C.reaction (finRotate n i))
      (C.species (finRotate n i))) * σ (C.species (finRotate n i)) < 0) :
    ∃ i ρ, ρ ∈ F ∧ ρ ≠ C.reaction i ∧ ρ ≠ C.reaction (finRotate n i) ∧
      0 < (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) := by
  classical
  by_contra hnone
  have hrest : ∀ i ρ, ρ ∈ F → ρ ≠ C.reaction i →
      ρ ≠ C.reaction (finRotate n i) →
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) ≤ 0 := by
    intro i ρ hρ hneL hneR
    apply le_of_not_gt
    intro hpos
    apply hnone
    exact ⟨i, ρ, hρ, hneL, hneR, hpos⟩
  exact N.no_degree_two_aggregate_causal_cycle hsep C hsc F β hrep hbeta
    hclass hsum hcausal hopp hrest

/-- True-reaction classes whose aggregate internal flux is nonzero. -/
abbrev ActiveAggregateTrueReaction (N : Network S)
    (α : N.fullyOpen.R → ℝ) (σ : S → ℝ) :=
  {ρ : N.TrueReaction // ∃ s : S, σ s ≠ 0 ∧ N.trueInternalClassFlux α ρ s ≠ 0}

/-- Vertices of the class-aggregated sign-causality graph. -/
abbrev AggregateActiveSpecies (σ : S → ℝ) := {s : S // σ s ≠ 0}

abbrev TrueInternalAggregateVertex (N : Network S)
    (α : N.fullyOpen.R → ℝ) (σ : S → ℝ) :=
  AggregateActiveSpecies σ ⊕ N.ActiveAggregateTrueReaction α σ

/-- Directed causal edges formed from aggregate class fluxes, so one quotient edge cannot mix
oppositely oriented channel representatives. -/
def TrueInternalAggregateCausalEdge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (u v : N.TrueInternalAggregateVertex α σ) : Prop :=
  match u, v with
  | Sum.inl s, Sum.inr ρ =>
      (N.trueInternalClassFlux α ρ.1 s.1) * σ s.1 < 0
  | Sum.inr ρ, Sum.inl s =>
      0 < (N.trueInternalClassFlux α ρ.1 s.1) * σ s.1
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- One active species and one reaction class cannot carry causal aggregate edges in both
directions: the two directions demand opposite strict signs of the same class flux. -/
theorem aggregateCausalEdge_not_both_directions (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    {s : AggregateActiveSpecies σ} {q : N.ActiveAggregateTrueReaction α σ}
    (h : N.TrueInternalAggregateCausalEdge (Sum.inl s) (Sum.inr q))
    (h' : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s)) : False := by
  change N.trueInternalClassFlux α q.1 s.1 * σ s.1 < 0 at h
  change 0 < N.trueInternalClassFlux α q.1 s.1 * σ s.1 at h'
  linarith

/-- True-reaction classes represented by reaction vertices in a chosen aggregate source. -/
noncomputable def trueInternalAggregateSourceClasses (N : Network S)
    (α : N.fullyOpen.R → ℝ) (σ : S → ℝ)
    (T : Finset (N.TrueInternalAggregateVertex α σ)) : Finset N.TrueReaction := by
  classical
  exact Finset.univ.filter (fun ρ =>
    ∃ q : N.ActiveAggregateTrueReaction α σ, q.1 = ρ ∧ Sum.inr q ∈ T)

private theorem reactionVector_cross_eq_of_sameTrueReaction (N : Network S)
    {r q : N.R} (h : N.SameTrueReaction r q) (s t : S) :
    N.reactionVector r t * N.reactionVector q s =
      N.reactionVector r s * N.reactionVector q t := by
  rcases h with h | h
  · simp [reactionVector_apply, h.1, h.2] <;> ring
  · simp [reactionVector_apply, h.1, h.2] <;> ring

theorem exists_finset_term_same_sign {ι : Type*} (A : Finset ι)
    (f : ι → ℝ) (h : (∑ i ∈ A, f i) ≠ 0) :
    ∃ i ∈ A, f i * (∑ i ∈ A, f i) > 0 := by
  classical
  by_cases hsum : 0 < ∑ i ∈ A, f i
  · by_contra hnone
    have hnonpos : ∀ i ∈ A, f i ≤ 0 := by
      intro i hi
      by_contra hnot
      have hpos : 0 < f i := lt_of_not_ge hnot
      exact hnone ⟨i, hi, mul_pos hpos hsum⟩
    have hle : (∑ i ∈ A, f i) ≤ 0 := Finset.sum_nonpos hnonpos
    linarith
  · have hsum' : ∑ i ∈ A, f i < 0 := lt_of_le_of_ne (le_of_not_gt hsum) h
    by_contra hnone
    have hnonneg : ∀ i ∈ A, 0 ≤ f i := by
      intro i hi
      by_contra hnot
      have hneg : f i < 0 := lt_of_not_ge hnot
      exact hnone ⟨i, hi, mul_pos_of_neg_of_neg hneg hsum'⟩
    have hge : 0 ≤ ∑ i ∈ A, f i := Finset.sum_nonneg hnonneg
    linarith

private theorem same_sign_product_preserves_neg {a b x : ℝ}
    (hab : 0 < a * b) (hax : a * x < 0) : b * x < 0 := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hx : x < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hb hx
  · have hx : 0 < x := by nlinarith
    exact mul_neg_of_neg_of_pos hb hx

theorem exists_nonzero_channel_of_trueInternalClassFlux (N : Network S)
    {α : N.fullyOpen.R → ℝ} (ρ : N.TrueReaction) (s : S)
    (hflux : N.trueInternalClassFlux α ρ s ≠ 0) :
    ∃ r, r ∈ N.nonflowOriginalChannels ∧ N.trueReaction r = ρ ∧
      α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s ≠ 0 := by
  classical
  let A := N.nonflowOriginalChannels.filter (fun r => N.trueReaction r = ρ)
  by_contra hnone
  have hz : ∀ r ∈ A,
      α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s = 0 := by
    intro r hr
    by_contra hne
    exact hnone ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hne⟩
  have hsum : (∑ r ∈ A,
      α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s) = 0 :=
    Finset.sum_eq_zero hz
  apply hflux
  simpa [trueInternalClassFlux, A] using hsum

/-- A nonzero aggregate flux coordinate is witnessed by a real channel incidence, which can be
turned into a labeled true-SR edge. -/
theorem exists_trueSREdge_of_nonzero_trueInternalClassFlux (N : Network S)
    {α : N.fullyOpen.R → ℝ} (ρ : N.TrueReaction) (s : S)
    (hflux : N.trueInternalClassFlux α ρ s ≠ 0) :
    ∃ e : N.TrueSREdge, e.species = s ∧ e.reaction = ρ := by
  obtain ⟨r, hrNF, hrρ, hterm⟩ := N.exists_nonzero_channel_of_trueInternalClassFlux ρ s hflux
  have hnotflow : ¬ N.IsFlowChannel r := by
    simpa [nonflowOriginalChannels] using hrNF
  have hν : N.reactionVector r s ≠ 0 := by
    intro hz
    apply hterm
    rw [hz, mul_zero]
  refine ⟨N.trueSREdgeOfReactionVectorNe r hnotflow s hν, ?_, ?_⟩
  · simp
  · rw [N.trueSREdgeOfReactionVectorNe_reaction]
    exact hrρ

/-- Every aggregate class-flux vector is a scalar multiple of any nonzero representative's
stoichiometric vector. This is the vector-level form of quotienting parallel and reverse
channels; it lets a single labeled SR reaction vertex represent the whole class. -/
theorem exists_scalar_mul_reactionVector_eq_trueInternalClassFlux (N : Network S)
    {α : N.fullyOpen.R → ℝ} (ρ : N.TrueReaction) {r₀ : N.R} (s : S)
    (hr₀NF : r₀ ∈ N.nonflowOriginalChannels)
    (hr₀ρ : N.trueReaction r₀ = ρ)
    (hν₀ : N.reactionVector r₀ s ≠ 0) :
    ∃ β : ℝ, ∀ t : S,
      N.trueInternalClassFlux α ρ t = β * N.reactionVector r₀ t := by
  classical
  let A := N.nonflowOriginalChannels.filter (fun r => N.trueReaction r = ρ)
  have hr₀A : r₀ ∈ A := Finset.mem_filter.mpr ⟨hr₀NF, hr₀ρ⟩
  let c : N.R → ℝ := fun r =>
    (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s) /
      N.reactionVector r₀ s
  have hclassFlux_eq : ∀ t : S,
      N.trueInternalClassFlux α ρ t = (∑ r ∈ A, c r) * N.reactionVector r₀ t := by
    intro t
    unfold trueInternalClassFlux
    calc
      (∑ r ∈ A,
          α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t) =
        ∑ r ∈ A, c r * N.reactionVector r₀ t := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrρ : N.trueReaction r = ρ := (Finset.mem_filter.mp hr).2
          have hsame : N.SameTrueReaction r r₀ :=
            Quotient.exact (hrρ.trans hr₀ρ.symm)
          have hcross := N.reactionVector_cross_eq_of_sameTrueReaction hsame t s
          dsimp [c]
          calc
            α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t =
                (α (Sum.inl r : N.fullyOpen.R) *
                (N.reactionVector r t * N.reactionVector r₀ s)) /
                    N.reactionVector r₀ s := by
                  field_simp [hν₀]
            _ = (α (Sum.inl r : N.fullyOpen.R) *
                  (N.reactionVector r s * N.reactionVector r₀ t)) /
                    N.reactionVector r₀ s := by rw [hcross]
            _ = (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s /
                  N.reactionVector r₀ s) * N.reactionVector r₀ t := by
                  field_simp [hν₀]
      _ = (∑ r ∈ A, c r) * N.reactionVector r₀ t := by
        rw [Finset.sum_mul]
  exact ⟨∑ r ∈ A, c r, hclassFlux_eq⟩

theorem activeAggregateTrueReaction_internal (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (ρ : N.ActiveAggregateTrueReaction α σ) :
    TrueReaction.Internal N ρ.1 := by
  obtain ⟨s, -, hflux⟩ := ρ.2
  obtain ⟨r, hrNF, hrρ, -⟩ := N.exists_nonzero_channel_of_trueInternalClassFlux ρ.1 s hflux
  have hnotflow : ¬ N.IsFlowChannel r := by
    simpa [nonflowOriginalChannels] using hrNF
  rw [← hrρ]
  change ¬ N.IsFlowChannel r
  exact hnotflow

/-- A nonzero aggregate class flux has a negative signed-flux coordinate.  The key point is to
sum coefficients after orienting every channel against one representative of its true-reaction
class; channel contributions with the opposite orientation cannot silently reverse this sign. -/
private theorem trueInternalClassFlux_has_negative_signed_term (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) (ρ : N.TrueReaction)
    (s : S) (hflux : N.trueInternalClassFlux α ρ s ≠ 0) :
    ∃ t, (N.trueInternalClassFlux α ρ t) * σ t < 0 := by
  classical
  let A := N.nonflowOriginalChannels.filter (fun r => N.trueReaction r = ρ)
  obtain ⟨r₀, hr₀NF, hr₀ρ, hterm₀⟩ :=
    N.exists_nonzero_channel_of_trueInternalClassFlux ρ s hflux
  have hν₀ : N.reactionVector r₀ s ≠ 0 := by
    intro hzero
    apply hterm₀
    rw [hzero, mul_zero]
  let c : N.R → ℝ := fun r =>
    (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s) /
      N.reactionVector r₀ s
  have hclassFlux_eq : ∀ t : S,
      N.trueInternalClassFlux α ρ t =
        (∑ r ∈ A, c r) * N.reactionVector r₀ t := by
    intro t
    unfold trueInternalClassFlux
    calc
      (∑ r ∈ A,
          α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t) =
        ∑ r ∈ A, c r * N.reactionVector r₀ t := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrρ : N.trueReaction r = ρ := (Finset.mem_filter.mp hr).2
          have hsame : N.SameTrueReaction r r₀ :=
            Quotient.exact (hrρ.trans hr₀ρ.symm)
          have hcross := N.reactionVector_cross_eq_of_sameTrueReaction hsame t s
          dsimp [c]
          calc
            α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t =
                (α (Sum.inl r : N.fullyOpen.R) *
                (N.reactionVector r t * N.reactionVector r₀ s)) /
                    N.reactionVector r₀ s := by
                  field_simp [hν₀]
            _ = (α (Sum.inl r : N.fullyOpen.R) *
                  (N.reactionVector r s * N.reactionVector r₀ t)) /
                    N.reactionVector r₀ s := by rw [hcross]
            _ = (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s /
                  N.reactionVector r₀ s) * N.reactionVector r₀ t := by
                  field_simp [hν₀]
      _ = (∑ r ∈ A, c r) * N.reactionVector r₀ t := by
        rw [Finset.sum_mul]
  have hcoeff : (∑ r ∈ A, c r) ≠ 0 := by
    intro hz
    apply hflux
    rw [hclassFlux_eq s, hz, zero_mul]
  obtain ⟨r, hrA, hsameSign⟩ := exists_finset_term_same_sign A c hcoeff
  have hα : α (Sum.inl r : N.fullyOpen.R) ≠ 0 := by
    intro hzero
    have hc : c r = 0 := by simp [c, hzero]
    rw [hc, zero_mul] at hsameSign
    exact (lt_irrefl 0 hsameSign)
  obtain ⟨t, hneg⟩ := N.exists_internal_opposite_species W hα
  have hcross_term :
      α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t =
        c r * N.reactionVector r₀ t := by
    have hrρ : N.trueReaction r = ρ := (Finset.mem_filter.mp hrA).2
    have hsame : N.SameTrueReaction r r₀ :=
      Quotient.exact (hrρ.trans hr₀ρ.symm)
    have hcross := N.reactionVector_cross_eq_of_sameTrueReaction hsame t s
    dsimp [c]
    calc
      α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t =
          (α (Sum.inl r : N.fullyOpen.R) *
            (N.reactionVector r t * N.reactionVector r₀ s)) /
              N.reactionVector r₀ s := by
                field_simp [hν₀]
      _ = (α (Sum.inl r : N.fullyOpen.R) *
            (N.reactionVector r s * N.reactionVector r₀ t)) /
              N.reactionVector r₀ s := by rw [hcross]
      _ = (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r s /
            N.reactionVector r₀ s) * N.reactionVector r₀ t := by
              field_simp [hν₀]
  have hchannel_neg : c r *
      (N.reactionVector r₀ t * σ t) < 0 := by
    calc
      c r * (N.reactionVector r₀ t * σ t) =
          (c r * N.reactionVector r₀ t) * σ t := by ring
      _ = (α (Sum.inl r : N.fullyOpen.R) * N.reactionVector r t) * σ t := by
          rw [← hcross_term]
      _ < 0 := hneg
  have htotal_neg : (∑ r ∈ A, c r) *
      (N.reactionVector r₀ t * σ t) < 0 :=
    same_sign_product_preserves_neg hsameSign hchannel_neg
  refine ⟨t, ?_⟩
  rw [hclassFlux_eq t]
  calc
    ((∑ r ∈ A, c r) * N.reactionVector r₀ t) * σ t =
        (∑ r ∈ A, c r) * (N.reactionVector r₀ t * σ t) := by ring
    _ < 0 := htotal_neg

/-- Every active aggregate class has an incoming causal edge at some active species. -/
theorem activeAggregateClass_has_negative_edge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (ρ : N.ActiveAggregateTrueReaction α σ) :
    ∃ s : AggregateActiveSpecies σ,
      N.TrueInternalAggregateCausalEdge (Sum.inl s) (Sum.inr ρ) := by
  obtain ⟨s, hsσ, hflux⟩ := ρ.2
  obtain ⟨t, ht⟩ := N.trueInternalClassFlux_has_negative_signed_term W ρ.1 s hflux
  have htσ : σ t ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ht
    exact (lt_irrefl 0 ht)
  exact ⟨⟨t, htσ⟩, ht⟩

/-- A negative causal neighbor of a reaction already in a predecessor-closed source lies in
that same source. This lets a class's positive attachment to a cycle and its negative endpoint
be analyzed within one source graph. -/
private theorem activeAggregateClass_negative_species_mem_source (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (ρ : N.ActiveAggregateTrueReaction α σ) (hρT : Sum.inr ρ ∈ T) :
    ∃ s : AggregateActiveSpecies σ,
      N.TrueInternalAggregateCausalEdge (Sum.inl s) (Sum.inr ρ) ∧
        Sum.inl s ∈ T := by
  obtain ⟨s, hedge⟩ := N.activeAggregateClass_has_negative_edge W ρ
  exact ⟨s, hedge, hsource _ _ hedge hρT⟩

def aggregateVertexToTrueSRVertex (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} :
    N.TrueInternalAggregateVertex α σ → N.TrueSRVertex
  | Sum.inl s => Sum.inl s.1
  | Sum.inr ρ => Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩

theorem aggregateVertexToTrueSRVertex_injective (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} :
    Function.Injective (N.aggregateVertexToTrueSRVertex (α := α) (σ := σ)) := by
  intro a b hab
  cases a with
  | inl s =>
      cases b with
      | inl t =>
          apply congrArg Sum.inl
          exact Subtype.ext (Sum.inl.inj hab)
      | inr ρ => cases hab
  | inr ρ =>
      cases b with
      | inl s => cases hab
      | inr q =>
          apply congrArg Sum.inr
          apply Subtype.ext
          change
            Sum.inr (⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ :
              N.InternalTrueReaction) =
            Sum.inr (⟨q.1, N.activeAggregateTrueReaction_internal q⟩ :
              N.InternalTrueReaction) at hab
          have hinternal :
              (⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ : N.InternalTrueReaction) =
                ⟨q.1, N.activeAggregateTrueReaction_internal q⟩ := Sum.inr.inj hab
          exact congrArg (fun x : N.InternalTrueReaction => x.1) hinternal

/-- Every adjacency in the underlying aggregate source graph is witnessed by a labeled edge
of the true-chemistry SR graph. The causal orientation determines the sign, while the edge
itself is undirected. -/
theorem aggregateSourceAdj_has_trueSREdge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (u v : {x : N.TrueInternalAggregateVertex α σ // x ∈ T})
    (h : (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Adj u v) :
    ∃ e : N.TrueSREdge,
      e.Connects (N.aggregateVertexToTrueSRVertex u.1)
        (N.aggregateVertexToTrueSRVertex v.1) := by
  change u.1 ≠ v.1 ∧
    (N.TrueInternalAggregateCausalEdge u.1 v.1 ∨
      N.TrueInternalAggregateCausalEdge v.1 u.1) at h
  rcases h with ⟨_, hrel⟩
  cases hu : u.1 with
  | inl s =>
      cases hv : v.1 with
      | inl s' =>
          have : False := by
            simpa [TrueInternalAggregateCausalEdge, hu, hv] using hrel
          exact this.elim
      | inr ρ =>
          have hflux : N.trueInternalClassFlux α ρ.1 s.1 ≠ 0 := by
            intro hz
            rcases hrel with hneg | hpos
            · have hneg' :
                N.trueInternalClassFlux α ρ.1 s.1 * σ s.1 < 0 := by
                  simpa [TrueInternalAggregateCausalEdge, hu, hv] using hneg
              rw [hz, zero_mul] at hneg'
              exact (lt_irrefl 0) hneg'
            · have hpos' :
                0 < N.trueInternalClassFlux α ρ.1 s.1 * σ s.1 := by
                  simpa [TrueInternalAggregateCausalEdge, hu, hv] using hpos
              rw [hz, zero_mul] at hpos'
              exact (lt_irrefl 0) hpos'
          obtain ⟨e, hes, her⟩ :=
            N.exists_trueSREdge_of_nonzero_trueInternalClassFlux ρ.1 s.1 hflux
          have hreaction :
              (⟨e.reaction, e.internal⟩ : N.InternalTrueReaction) =
                ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ :=
            Subtype.ext her
          refine ⟨e, Or.inl ⟨?_, ?_⟩⟩
          · exact congrArg Sum.inl hes.symm
          · exact congrArg Sum.inr hreaction.symm
  | inr ρ =>
      cases hv : v.1 with
      | inl s =>
          have hflux : N.trueInternalClassFlux α ρ.1 s.1 ≠ 0 := by
            intro hz
            rcases hrel with hpos | hneg
            · have hpos' :
                0 < N.trueInternalClassFlux α ρ.1 s.1 * σ s.1 := by
                  simpa [TrueInternalAggregateCausalEdge, hu, hv] using hpos
              rw [hz, zero_mul] at hpos'
              exact (lt_irrefl 0) hpos'
            · have hneg' :
                N.trueInternalClassFlux α ρ.1 s.1 * σ s.1 < 0 := by
                  simpa [TrueInternalAggregateCausalEdge, hu, hv] using hneg
              rw [hz, zero_mul] at hneg'
              exact (lt_irrefl 0) hneg'
          obtain ⟨e, hes, her⟩ :=
            N.exists_trueSREdge_of_nonzero_trueInternalClassFlux ρ.1 s.1 hflux
          have hreaction :
              (⟨e.reaction, e.internal⟩ : N.InternalTrueReaction) =
                ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ :=
            Subtype.ext her
          refine ⟨e, Or.inr ⟨?_, ?_⟩⟩
          · exact congrArg Sum.inr hreaction.symm
          · exact congrArg Sum.inl hes.symm
      | inr ρ' =>
          have : False := by
            simpa [TrueInternalAggregateCausalEdge, hu, hv] using hrel
          exact this.elim

/-- A simple path in the underlying aggregate source graph lifts to a labeled path in the
true-chemistry SR graph. This preserves vertex simplicity and records a concrete SR incidence
for each nonzero aggregate class flux. -/
noncomputable def aggregateSourcePathToTrueSRPath (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (hsT : Sum.inl s ∈ T) (hρT : Sum.inr ρ ∈ T)
    (p : (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk
        ⟨Sum.inl s, hsT⟩ ⟨Sum.inr ρ, hρT⟩)
    (hp : p.IsPath) : N.TrueSRPath p.length := by
  classical
  let vertex (i : Fin (p.length + 1)) : N.TrueSRVertex :=
    N.aggregateVertexToTrueSRVertex (p.getVert i.1).1
  let edgeWitness (i : Fin p.length) :=
    N.aggregateSourceAdj_has_trueSREdge T (p.getVert i.1) (p.getVert (i.1 + 1))
      (p.adj_getVert_succ i.2)
  let edge (i : Fin p.length) : N.TrueSREdge := Classical.choose (edgeWitness i)
  have hconnect (i : Fin p.length) :
      edge i |>.Connects
        (N.aggregateVertexToTrueSRVertex (p.getVert i.1).1)
        (N.aggregateVertexToTrueSRVertex (p.getVert (i.1 + 1)).1) :=
    Classical.choose_spec (edgeWitness i)
  have hstartEndNe :
      (⟨Sum.inl s, hsT⟩ : {x : N.TrueInternalAggregateVertex α σ // x ∈ T}) ≠
        ⟨Sum.inr ρ, hρT⟩ := by
    intro h
    exact Sum.inl_ne_inr (congrArg Subtype.val h)
  have hlength : 0 < p.length :=
    (SimpleGraph.Walk.not_nil_iff_lt_length).mp (p.not_nil_of_ne hstartEndNe)
  refine {
    length_pos := hlength
    edge := edge
    vertex := vertex
    connects := ?_
    edge_simple := ?_
    vertex_simple := ?_
    starts_at_species := ?_
    ends_at_reaction := ?_
  }
  · intro i
    simpa [edge, vertex, edgeWitness, Fin.castSucc, Fin.succ] using hconnect i
  · intro i j hsame
    have hspecies := hsame.1
    have hreac := hsame.2.1
    have hinternal :
        (⟨(edge i).reaction, (edge i).internal⟩ : N.InternalTrueReaction) =
          ⟨(edge j).reaction, (edge j).internal⟩ := Subtype.ext hreac
    have hci := hconnect i
    have hcj := hconnect j
    have hpairs :
        (vertex (Fin.castSucc i) = vertex (Fin.castSucc j) ∧
          vertex i.succ = vertex j.succ) ∨
        (vertex (Fin.castSucc i) = vertex j.succ ∧
          vertex i.succ = vertex (Fin.castSucc j)) := by
      rcases hci with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ <;>
        rcases hcj with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
      · exact Or.inl ⟨hi0.trans ((congrArg Sum.inl hspecies).trans hj0.symm),
          hi1.trans ((congrArg Sum.inr hinternal).trans hj1.symm)⟩
      · exact Or.inr ⟨hi0.trans ((congrArg Sum.inl hspecies).trans hj1.symm),
          hi1.trans ((congrArg Sum.inr hinternal).trans hj0.symm)⟩
      · exact Or.inr ⟨hi0.trans ((congrArg Sum.inr hinternal).trans hj1.symm),
          hi1.trans ((congrArg Sum.inl hspecies).trans hj0.symm)⟩
      · exact Or.inl ⟨hi0.trans ((congrArg Sum.inr hinternal).trans hj0.symm),
          hi1.trans ((congrArg Sum.inl hspecies).trans hj1.symm)⟩
    have hvertexEq (a b : Fin (p.length + 1)) (hab : vertex a = vertex b) :
        p.getVert a.1 = p.getVert b.1 := by
      apply Subtype.ext
      exact N.aggregateVertexToTrueSRVertex_injective (by simpa [vertex] using hab)
    rcases hpairs with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · have hij := hp.getVert_injOn (Nat.le_of_lt i.2) (Nat.le_of_lt j.2)
        (hvertexEq (Fin.castSucc i) (Fin.castSucc j) h00)
      exact Fin.ext hij
    · have hcross₁ := hp.getVert_injOn (Nat.le_of_lt i.2) (Nat.succ_le_of_lt j.2)
        (hvertexEq (Fin.castSucc i) j.succ h01)
      have hcross₂ := hp.getVert_injOn (Nat.succ_le_of_lt i.2) (Nat.le_of_lt j.2)
        (hvertexEq i.succ (Fin.castSucc j) h10)
      have hi : i.1 = j.1 + 1 := by simpa using hcross₁
      have hj : i.1 + 1 = j.1 := by simpa using hcross₂
      omega
  · intro i j hij
    apply Fin.ext
    have hmap := N.aggregateVertexToTrueSRVertex_injective (by simpa [vertex] using hij)
    exact hp.getVert_injOn (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)
      (Subtype.ext hmap)
  · refine ⟨s.1, ?_⟩
    change N.aggregateVertexToTrueSRVertex (p.getVert 0).1 = Sum.inl s.1
    rw [p.getVert_zero]
    rfl
  · refine ⟨⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩, ?_⟩
    change N.aggregateVertexToTrueSRVertex (p.getVert p.length).1 =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩
    rw [p.getVert_length]
    rfl





end Network
end CRNT
