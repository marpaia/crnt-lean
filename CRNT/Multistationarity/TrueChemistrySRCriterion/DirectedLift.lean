import CRNT.Multistationarity.TrueChemistrySRCriterion.CausalOrbit

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]
open scoped BigOperators
attribute [local instance] instTrueReactionFintype

/-! ### Lifting a directed causal path

`aggregateSourcePathToTrueSRPath` and its species-ended sibling consume `SimpleGraph.Walk`s,
which forget the orientation of the causal relation.  The parity bookkeeping for an even chord
needs the orientation, so these two lift a `CRNT.RelPath` — a *directed* indexed path — instead.
Injectivity is a hypothesis here rather than a consequence of `IsPath`, and the adjacency at
each step comes from `RelPath.step` together with that injectivity. -/

private theorem relPathAdj (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (i : Fin k) :
    (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Adj
        ⟨P.vertex (Fin.castSucc i), P.mem _⟩ ⟨P.vertex i.succ, P.mem _⟩ := by
  refine ⟨?_, Or.inl (P.step i)⟩
  intro hveq
  have hv : (Fin.castSucc i).1 = (i.succ).1 := congrArg Fin.val (hinj hveq)
  have h1 : (Fin.castSucc i).1 = i.1 := rfl
  have h2 : (i.succ).1 = i.1 + 1 := rfl
  omega

/-- A directed causal path from a species vertex to a reaction vertex lifts to a labeled
species-to-reaction path of the true-chemistry SR graph. -/
private noncomputable def relPathToTrueSRPath (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 0 < k)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (h0 : P.vertex ⟨0, by omega⟩ = Sum.inl s)
    (hlast : P.vertex ⟨k, by omega⟩ = Sum.inr ρ) : N.TrueSRPath k := by
  classical
  let vertex (i : Fin (k + 1)) : N.TrueSRVertex :=
    N.aggregateVertexToTrueSRVertex (P.vertex i)
  let edgeWitness (i : Fin k) :=
    N.aggregateSourceAdj_has_trueSREdge T
      ⟨P.vertex (Fin.castSucc i), P.mem _⟩ ⟨P.vertex i.succ, P.mem _⟩
      (N.relPathAdj T P hinj i)
  let edge (i : Fin k) : N.TrueSREdge := Classical.choose (edgeWitness i)
  have hconnect (i : Fin k) :
      edge i |>.Connects (vertex (Fin.castSucc i)) (vertex i.succ) :=
    Classical.choose_spec (edgeWitness i)
  have hvertexInj : Function.Injective vertex := by
    intro a b hab
    exact hinj (N.aggregateVertexToTrueSRVertex_injective hab)
  refine {
    length_pos := hk
    edge := edge
    vertex := vertex
    connects := hconnect
    edge_simple := ?_
    vertex_simple := hvertexInj
    starts_at_species := ?_
    ends_at_reaction := ?_
  }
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
    rcases hpairs with ⟨h00, _⟩ | ⟨h01, h10⟩
    · have h := hvertexInj h00
      have hv := congrArg Fin.val h
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      exact Fin.ext (by omega)
    · have hx := congrArg Fin.val (hvertexInj h01)
      have hy := congrArg Fin.val (hvertexInj h10)
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e2 : (i.succ).1 = i.1 + 1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      have e4 : (j.succ).1 = j.1 + 1 := rfl
      omega
  · refine ⟨s.1, ?_⟩
    show N.aggregateVertexToTrueSRVertex (P.vertex 0) = Sum.inl s.1
    rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from Fin.ext rfl, h0]
    rfl
  · refine ⟨⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩, ?_⟩
    show N.aggregateVertexToTrueSRVertex (P.vertex (Fin.last k)) =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩
    rw [show (Fin.last k) = ⟨k, by omega⟩ from Fin.ext rfl, hlast]
    rfl

/-- A clean directed route through the source from a cycle species to a cycle reaction is a
forbidden true-SR chord. The relation is restricted to routes whose only cycle vertices are the
two endpoints; a shortest such route is simple, and the no-cycle-edge condition rules out the
one-edge degeneracy. -/
private theorem no_clean_directed_species_reaction_ear_of_trueSRCriterion (N : Network S)
    (hSR : N.TrueSRStrongCriterion) {n : ℕ} {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (C : N.TrueSRCycle n) (hC : C.Even)
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (Good : N.TrueInternalAggregateVertex α σ → Prop)
    (hGoodMap : ∀ x, C.HasVertex (N.aggregateVertexToTrueSRVertex x) → Good x)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (hsC : C.HasSpecies s.1) (hρC : C.HasReaction ρ.1)
    (hsGood : Good (Sum.inl s)) (hρGood : Good (Sum.inr ρ))
    {q : N.TrueInternalAggregateVertex α σ} {m k : ℕ}
    (Q : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m)
    (R : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hQstart : Q.vertex ⟨0, by omega⟩ = Sum.inl s)
    (hQend : Q.vertex ⟨m, by omega⟩ = q)
    (hRstart : R.vertex ⟨0, by omega⟩ = q)
    (hRend : R.vertex ⟨k, by omega⟩ = Sum.inr ρ)
    (hQlate : ∀ i : Fin (m + 1), i.1 ≠ 0 → ¬ Good (Q.vertex i))
    (hRlate : ∀ i : Fin (k + 1), i.1 ≠ k → ¬ Good (R.vertex i)) : False := by
  classical
  let start : N.TrueInternalAggregateVertex α σ := Sum.inl s
  let finish : N.TrueInternalAggregateVertex α σ := Sum.inr ρ
  let Eear : N.TrueInternalAggregateVertex α σ → N.TrueInternalAggregateVertex α σ → Prop :=
    fun x y => N.TrueInternalAggregateCausalEdge x y ∧
      (x = start ∨ ¬ Good x) ∧ (y = finish ∨ ¬ Good y) ∧
        ¬ (Good x ∧ Good y)
  let Qear : CRNT.RelPath Eear T m := {
    vertex := Q.vertex
    mem := Q.mem
    step := by
      intro i
      have hi0 : i.1 ≠ 0 ∨ i.1 = 0 := ne_or_eq _ _
      have hsrc : Q.vertex (Fin.castSucc i) = start ∨
          ¬ Good (Q.vertex (Fin.castSucc i)) := by
        rcases hi0 with hi0 | hi0
        · exact Or.inr (hQlate (Fin.castSucc i) (by simpa using hi0))
        · left
          have hidx : Fin.castSucc (⟨0, by omega⟩ : Fin m) =
              (⟨0, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
          rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hidx, hQstart]
      have htgtOff : ¬ Good (Q.vertex i.succ) :=
        hQlate i.succ (by simp)
      refine ⟨Q.step i, hsrc, Or.inr htgtOff, ?_⟩
      exact fun hboth => htgtOff hboth.2
  }
  let Rear : CRNT.RelPath Eear T k := {
    vertex := R.vertex
    mem := R.mem
    step := by
      intro i
      have hsrcOff : ¬ Good (R.vertex (Fin.castSucc i)) :=
        hRlate (Fin.castSucc i) (by have := i.isLt; simp; omega)
      have htgt : R.vertex i.succ = finish ∨ ¬ Good (R.vertex i.succ) := by
        by_cases hi : (i.succ).1 = k
        · left
          have hidx : i.succ = (⟨k, by omega⟩ : Fin (k + 1)) := Fin.ext hi
          rw [hidx, hRend]
        · exact Or.inr (hRlate i.succ hi)
      refine ⟨R.step i, Or.inr hsrcOff, htgt, ?_⟩
      exact fun hboth => hsrcOff hboth.1
  }
  have hclosed : ∀ x y, Eear x y → y ∈ T → x ∈ T := by
    intro x y hedge hy
    exact hsource x y hedge.1 hy
  have hreach : Relation.ReflTransGen Eear start finish := by
    have hQreach := CRNT.relPath_reflTransGen Qear
    have hRreach := CRNT.relPath_reflTransGen Rear
    have hQstartEar : Qear.vertex ⟨0, by omega⟩ = start := by
      change Q.vertex ⟨0, by omega⟩ = Sum.inl s
      exact hQstart
    have hRendEar : Rear.vertex ⟨k, by omega⟩ = finish := by
      change R.vertex ⟨k, by omega⟩ = Sum.inr ρ
      exact hRend
    have hQ' : Relation.ReflTransGen Eear start
        (Qear.vertex ⟨m, by omega⟩) := by
      rw [← hQstartEar]
      exact hQreach
    have hR' : Relation.ReflTransGen Eear (Rear.vertex ⟨0, by omega⟩) finish := by
      rw [← hRendEar]
      exact hRreach
    have hmeet : Qear.vertex ⟨m, by omega⟩ = Rear.vertex ⟨0, by omega⟩ := by
      change Q.vertex ⟨m, by omega⟩ = R.vertex ⟨0, by omega⟩
      rw [hQend, hRstart]
    exact hQ'.trans (hmeet ▸ hR')
  have hfinishT : finish ∈ T := by
    change Sum.inr ρ ∈ T
    rw [← hRend]
    exact R.mem _
  obtain ⟨L, P, hPstart, hPend, hPinj, hPnotStart, _hPmin⟩ :=
    CRNT.exists_shortest_relPath (fun x => x = start) hclosed hfinishT rfl hreach
  have hstartNeFinish : start ≠ finish := by
    simp [start, finish]
  have hLpos : 0 < L := by
    by_contra h
    have hL0 : L = 0 := by omega
    have hidx : (⟨0, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
      Fin.ext (by omega)
    apply hstartNeFinish
    calc
      start = P.vertex ⟨0, by omega⟩ := hPstart.symm
      _ = P.vertex ⟨L, by omega⟩ := congrArg P.vertex hidx
      _ = finish := hPend
  have hLne1 : L ≠ 1 := by
    intro hL
    subst L
    have hstep := P.step (⟨0, by omega⟩ : Fin 1)
    have hsrcidx : Fin.castSucc (⟨0, by omega⟩ : Fin 1) =
        (⟨0, by omega⟩ : Fin (1 + 1)) := Fin.ext rfl
    have htgtidx : (⟨0, by omega⟩ : Fin 1).succ =
        (⟨1, by omega⟩ : Fin (1 + 1)) := Fin.ext rfl
    rw [hsrcidx, htgtidx, hPstart, hPend] at hstep
    exact hstep.2.2.2 ⟨by simpa [start] using hsGood,
      by simpa [finish] using hρGood⟩
  have hclean : ∀ i : Fin (L + 1), i.1 ≠ 0 → i.1 ≠ L → ¬ Good (P.vertex i) := by
    intro i hi0 hiL
    have hprev : ∃ j : Fin L, j.succ = i := by
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      apply Fin.ext
      simp
      omega
    obtain ⟨j, hj⟩ := hprev
    have hstep := P.step j
    rw [hj] at hstep
    have hnotFinish : P.vertex i ≠ finish := by
      intro heq
      have heq' : P.vertex i = P.vertex ⟨L, by omega⟩ := heq.trans hPend.symm
      have hidx := congrArg Fin.val (hPinj heq')
      have hiVal : i.1 = L := by simpa using hidx
      exact hiL hiVal
    rcases hstep.2.2.1 with hfinish | hnot
    · exact (hnotFinish hfinish).elim
    · exact hnot
  have hPstart' : P.vertex ⟨0, by omega⟩ = Sum.inl s := by
    simpa [start] using hPstart
  have hPend' : P.vertex ⟨L, by omega⟩ = Sum.inr ρ := by
    simpa [finish] using hPend
  let Pbase : CRNT.RelPath
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T L := {
    vertex := P.vertex
    mem := P.mem
    step := fun i => (P.step i).1
  }
  let Z := N.relPathToTrueSRPath T Pbase hPinj hLpos hPstart' hPend'
  have hZstart : Z.vertex ⟨0, by omega⟩ = Sum.inl s.1 := by
    change N.aggregateVertexToTrueSRVertex (P.vertex ⟨0, by omega⟩) = _
    rw [hPstart']
    rfl
  have hZend : Z.vertex ⟨L, by omega⟩ =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ := by
    change N.aggregateVertexToTrueSRVertex (P.vertex ⟨L, by omega⟩) = _
    rw [hPend']
    rfl
  have hZstartC : C.HasSpecies Z.startSpecies := by
    have h := Z.vertex_zero
    rw [show (0 : Fin (L + 1)) = ⟨0, by omega⟩ from Fin.ext rfl, hZstart] at h
    rw [← Sum.inl.inj h]
    exact hsC
  have hZendC : C.HasReaction (Z.endReaction).1 := by
    have h := Z.vertex_last
    rw [show (Fin.last L) = (⟨L, by omega⟩ : Fin (L + 1)) from Fin.ext rfl,
      hZend] at h
    rw [← congrArg Subtype.val (Sum.inr.inj h)]
    exact hρC
  have hZodd : Odd L := Z.odd_length
  obtain ⟨d, hd⟩ := hZodd
  have hL3 : 3 ≤ L := by omega
  exact no_offCycle_interior_path_of_trueSRCriterion hSR C hC Z hZstartC hZendC
    (by
      intro i hi0 hiL hGood
      have hGood' : Good (P.vertex i) := by
        apply hGoodMap
        simpa [Z, relPathToTrueSRPath, Pbase] using hGood
      exact hclean i hi0 hiL hGood') hL3

/-- A directed causal path between two species vertices lifts to a labeled
species-to-species path of the true-chemistry SR graph. -/
private noncomputable def relPathToTrueSRSSPath (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 0 < k)
    {s s' : AggregateActiveSpecies σ}
    (h0 : P.vertex ⟨0, by omega⟩ = Sum.inl s)
    (hlast : P.vertex ⟨k, by omega⟩ = Sum.inl s') : N.TrueSRSSPath k := by
  classical
  let vertex (i : Fin (k + 1)) : N.TrueSRVertex :=
    N.aggregateVertexToTrueSRVertex (P.vertex i)
  let edgeWitness (i : Fin k) :=
    N.aggregateSourceAdj_has_trueSREdge T
      ⟨P.vertex (Fin.castSucc i), P.mem _⟩ ⟨P.vertex i.succ, P.mem _⟩
      (N.relPathAdj T P hinj i)
  let edge (i : Fin k) : N.TrueSREdge := Classical.choose (edgeWitness i)
  have hconnect (i : Fin k) :
      edge i |>.Connects (vertex (Fin.castSucc i)) (vertex i.succ) :=
    Classical.choose_spec (edgeWitness i)
  have hvertexInj : Function.Injective vertex := by
    intro a b hab
    exact hinj (N.aggregateVertexToTrueSRVertex_injective hab)
  refine {
    length_pos := hk
    edge := edge
    vertex := vertex
    connects := hconnect
    edge_simple := ?_
    vertex_simple := hvertexInj
    starts_at_species := ?_
    ends_at_species := ?_
  }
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
    rcases hpairs with ⟨h00, _⟩ | ⟨h01, h10⟩
    · have h := hvertexInj h00
      have hv := congrArg Fin.val h
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      exact Fin.ext (by omega)
    · have hx := congrArg Fin.val (hvertexInj h01)
      have hy := congrArg Fin.val (hvertexInj h10)
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e2 : (i.succ).1 = i.1 + 1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      have e4 : (j.succ).1 = j.1 + 1 := rfl
      omega
  · refine ⟨s.1, ?_⟩
    show N.aggregateVertexToTrueSRVertex (P.vertex 0) = Sum.inl s.1
    rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from Fin.ext rfl, h0]
    rfl
  · refine ⟨s'.1, ?_⟩
    show N.aggregateVertexToTrueSRVertex (P.vertex (Fin.last k)) = Sum.inl s'.1
    rw [show (Fin.last k) = ⟨k, by omega⟩ from Fin.ext rfl, hlast]
    rfl


/-- Adjacency of a directed path read backwards. -/
private theorem relPathAdjRev (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (i : Fin k) :
    (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Adj
        ⟨P.vertex ⟨k - (Fin.castSucc i).1, by have := i.isLt; omega⟩, P.mem _⟩
        ⟨P.vertex ⟨k - (i.succ).1, by have := i.isLt; omega⟩, P.mem _⟩ := by
  have hi := i.isLt
  have hcs : (Fin.castSucc i).1 = i.1 := rfl
  have hsu : (i.succ).1 = i.1 + 1 := rfl
  refine ⟨?_, Or.inr ?_⟩
  · intro hveq
    have hv := congrArg Fin.val (hinj hveq)
    simp only at hv
    omega
  · have hst := P.step ⟨k - (i.1 + 1), by omega⟩
    have e1 : (Fin.castSucc (⟨k - (i.1 + 1), by omega⟩ : Fin k))
        = (⟨k - (i.succ).1, by omega⟩ : Fin (k + 1)) :=
      Fin.ext (by show k - (i.1 + 1) = k - (i.succ).1; omega)
    have e2 : ((⟨k - (i.1 + 1), by omega⟩ : Fin k).succ)
        = (⟨k - (Fin.castSucc i).1, by omega⟩ : Fin (k + 1)) :=
      Fin.ext (by show k - (i.1 + 1) + 1 = k - (Fin.castSucc i).1; omega)
    rw [e1, e2] at hst
    exact hst

/-- A directed causal path from a reaction vertex to a species vertex, read backwards, lifts to
a species-to-reaction path of the true-chemistry SR graph.  The lifts read a path from its
species end, so a chord whose directed start is a reaction vertex needs this variant. -/
private noncomputable def relPathToTrueSRPathRev (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 0 < k)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (h0 : P.vertex ⟨k, by omega⟩ = Sum.inl s)
    (hlast : P.vertex ⟨0, by omega⟩ = Sum.inr ρ) : N.TrueSRPath k := by
  classical
  let vertex (i : Fin (k + 1)) : N.TrueSRVertex :=
    N.aggregateVertexToTrueSRVertex (P.vertex ⟨k - i.1, by have := i.isLt; omega⟩)
  let edgeWitness (i : Fin k) :=
    N.aggregateSourceAdj_has_trueSREdge T
      ⟨P.vertex ⟨k - (Fin.castSucc i).1, by have := i.isLt; omega⟩, P.mem _⟩
      ⟨P.vertex ⟨k - (i.succ).1, by have := i.isLt; omega⟩, P.mem _⟩
      (N.relPathAdjRev T P hinj i)
  let edge (i : Fin k) : N.TrueSREdge := Classical.choose (edgeWitness i)
  have hconnect (i : Fin k) :
      edge i |>.Connects (vertex (Fin.castSucc i)) (vertex i.succ) :=
    Classical.choose_spec (edgeWitness i)
  have hvertexInj : Function.Injective vertex := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have h := hinj (N.aggregateVertexToTrueSRVertex_injective hab)
    have hv := congrArg Fin.val h
    simp only at hv
    exact Fin.ext (by omega)
  refine {
    length_pos := hk
    edge := edge
    vertex := vertex
    connects := hconnect
    edge_simple := ?_
    vertex_simple := hvertexInj
    starts_at_species := ?_
    ends_at_reaction := ?_
  }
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
    have hilt := i.isLt
    have hjlt := j.isLt
    rcases hpairs with ⟨h00, _⟩ | ⟨h01, h10⟩
    · have hv := congrArg Fin.val (hvertexInj h00)
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      exact Fin.ext (by omega)
    · have hx := congrArg Fin.val (hvertexInj h01)
      have hy := congrArg Fin.val (hvertexInj h10)
      have e1 : (Fin.castSucc i).1 = i.1 := rfl
      have e2 : (i.succ).1 = i.1 + 1 := rfl
      have e3 : (Fin.castSucc j).1 = j.1 := rfl
      have e4 : (j.succ).1 = j.1 + 1 := rfl
      omega
  · refine ⟨s.1, ?_⟩
    show N.aggregateVertexToTrueSRVertex
      (P.vertex ⟨k - ((0 : Fin (k + 1))).1, by omega⟩) = Sum.inl s.1
    rw [show (⟨k - ((0 : Fin (k + 1))).1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ from
      Fin.ext (by show k - 0 = k; omega), h0]
    rfl
  · refine ⟨⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩, ?_⟩
    show N.aggregateVertexToTrueSRVertex
      (P.vertex ⟨k - (Fin.last k).1, by omega⟩) =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩
    rw [show (⟨k - (Fin.last k).1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ from
      Fin.ext (by show k - k = 0; omega), hlast]
    rfl

private theorem relPathToTrueSRPathRev_vertex (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 0 < k)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (h0 : P.vertex ⟨k, by omega⟩ = Sum.inl s)
    (hlast : P.vertex ⟨0, by omega⟩ = Sum.inr ρ) (i : Fin (k + 1)) :
    (N.relPathToTrueSRPathRev T P hinj hk h0 hlast).vertex i =
      N.aggregateVertexToTrueSRVertex
      (P.vertex ⟨k - i.1, by have := i.isLt; omega⟩) := rfl

/-- A simple directed ear from a cycle species to a cycle reaction cannot have an
off-cycle interior. This is the mixed-endpoint ear case used by the source-block induction.
The reverse orientation is handled by reading the resulting true-SR path backwards. -/
private theorem no_species_reaction_ear_of_trueSRCriterion (N : Network S)
    (hSR : N.TrueSRStrongCriterion) {n : ℕ} {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (C : N.TrueSRCycle n) (hC : C.Even)
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 3 ≤ k)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (hstart : P.vertex ⟨0, by omega⟩ = Sum.inl s)
    (hlast : P.vertex ⟨k, by omega⟩ = Sum.inr ρ)
    (hsC : C.HasSpecies s.1) (hρC : C.HasReaction ρ.1)
    (hinterior : ∀ i : Fin (k + 1), i.1 ≠ 0 → i.1 ≠ k →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (P.vertex i))) : False := by
  have hkpos : 0 < k := by omega
  let Z := N.relPathToTrueSRPath T P hinj hkpos hstart hlast
  have hZstart : Z.vertex ⟨0, by omega⟩ = Sum.inl s.1 := by
    change N.aggregateVertexToTrueSRVertex (P.vertex ⟨0, by omega⟩) = _
    rw [hstart]
    rfl
  have hZstartC : C.HasSpecies Z.startSpecies := by
    have hv := Z.vertex_zero
    rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from Fin.ext rfl, hZstart] at hv
    rw [← Sum.inl.inj hv]
    exact hsC
  have hZlast : Z.vertex (Fin.last k) =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ := by
    change N.aggregateVertexToTrueSRVertex (P.vertex ⟨k, by omega⟩) = _
    rw [hlast]
    rfl
  have hvlast := Z.vertex_last
  rw [hZlast] at hvlast
  have hZreaction : (Z.endReaction).1 = ρ.1 :=
    congrArg Subtype.val (Sum.inr.inj hvlast).symm
  have hZendC : C.HasReaction (Z.endReaction).1 := by
    rw [hZreaction]
    exact hρC
  have hZinterior : ∀ i : Fin (k + 1), i.1 ≠ 0 → i.1 ≠ k →
      ¬ C.HasVertex (Z.vertex i) := by
    intro i hi0 hik hvertex
    have haggregate :
        C.HasVertex (N.aggregateVertexToTrueSRVertex (P.vertex i)) := by
      simpa [Z, relPathToTrueSRPath] using hvertex
    exact hinterior i hi0 hik haggregate
  exact no_offCycle_interior_path_of_trueSRCriterion hSR C hC Z hZstartC hZendC
    hZinterior hk

/-- The reverse orientation of a mixed-endpoint ear is also forbidden: read its lifted
true-SR path from the cycle species to the cycle reaction. -/
private theorem no_reaction_species_ear_of_trueSRCriterion (N : Network S)
    (hSR : N.TrueSRStrongCriterion) {n : ℕ} {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (C : N.TrueSRCycle n) (hC : C.Even)
    (T : Finset (N.TrueInternalAggregateVertex α σ)) {k : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k)
    (hinj : Function.Injective P.vertex) (hk : 3 ≤ k)
    {s : AggregateActiveSpecies σ} {ρ : N.ActiveAggregateTrueReaction α σ}
    (hstart : P.vertex ⟨0, by omega⟩ = Sum.inr ρ)
    (hlast : P.vertex ⟨k, by omega⟩ = Sum.inl s)
    (hρC : C.HasReaction ρ.1) (hsC : C.HasSpecies s.1)
    (hinterior : ∀ i : Fin (k + 1), i.1 ≠ 0 → i.1 ≠ k →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (P.vertex i))) : False := by
  have hkpos : 0 < k := by omega
  let Z := N.relPathToTrueSRPathRev T P hinj hkpos hlast hstart
  have hZstart : Z.vertex ⟨0, by omega⟩ = Sum.inl s.1 := by
    change N.aggregateVertexToTrueSRVertex (P.vertex ⟨k, by omega⟩) = _
    rw [hlast]
    rfl
  have hZstartC : C.HasSpecies Z.startSpecies := by
    have hv := Z.vertex_zero
    rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from Fin.ext rfl, hZstart] at hv
    rw [← Sum.inl.inj hv]
    exact hsC
  have hZlast : Z.vertex (Fin.last k) =
      Sum.inr ⟨ρ.1, N.activeAggregateTrueReaction_internal ρ⟩ := by
    change N.aggregateVertexToTrueSRVertex
      (P.vertex ⟨k - (Fin.last k).1, by have := (Fin.last k).isLt; omega⟩) = _
    have hindex :
        (⟨k - (Fin.last k).1, by have := (Fin.last k).isLt; omega⟩ : Fin (k + 1)) =
          (⟨0, by omega⟩ : Fin (k + 1)) := by
      apply Fin.ext
      simp
    rw [hindex, hstart]
    rfl
  have hvlast := Z.vertex_last
  rw [hZlast] at hvlast
  have hZreaction : (Z.endReaction).1 = ρ.1 :=
    congrArg Subtype.val (Sum.inr.inj hvlast).symm
  have hZendC : C.HasReaction (Z.endReaction).1 := by
    rw [hZreaction]
    exact hρC
  have hZinterior : ∀ i : Fin (k + 1), i.1 ≠ 0 → i.1 ≠ k →
      ¬ C.HasVertex (Z.vertex i) := by
    intro i hi0 hik hvertex
    have hindex0 : k - i.1 ≠ 0 := by omega
    have hindexK : k - i.1 ≠ k := by omega
    have hv := N.relPathToTrueSRPathRev_vertex T P hinj hkpos hlast hstart i
    have haggregate :
        C.HasVertex (N.aggregateVertexToTrueSRVertex
          (P.vertex ⟨k - i.1, by have := i.isLt; omega⟩)) := by
      have hvertex' := hvertex
      rw [hv] at hvertex'
      exact hvertex'
    exact hinterior ⟨k - i.1, by have := i.isLt; omega⟩ hindex0 hindexK haggregate
  exact no_offCycle_interior_path_of_trueSRCriterion hSR C hC Z hZstartC hZendC
    hZinterior hk


/-- Prefix a source path from an off-cycle reaction class with its edge to a cycle species.
When all vertices of the source path before its terminal reaction avoid the cycle, this gives an
edge-disjoint chord whose interior avoids the cycle. -/
private theorem aggregateSourceReactionPath_prefix_chord (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (C : N.TrueSRCycle n)
    {s : AggregateActiveSpecies σ} {q qC : N.ActiveAggregateTrueReaction α σ}
    (hsT : Sum.inl s ∈ T) (hqT : Sum.inr q ∈ T) (hqCT : Sum.inr qC ∈ T)
    (hsCycle : C.HasSpecies s.1) (hqCCycle : C.HasReaction qC.1)
    (hqOffCycle : ¬ C.HasReaction q.1)
    (hqs : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s))
    (p : (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk
        ⟨Sum.inr q, hqT⟩ ⟨Sum.inr qC, hqCT⟩)
    (hp : p.IsPath)
    (hinterior : ∀ j, j < p.length →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (p.getVert j).1)) :
    ∃ P : N.TrueSRPath (p.length + 1),
      C.IsChord P ∧
      P.vertex 0 = Sum.inl s.1 ∧
      P.vertex (Fin.last (p.length + 1)) = Sum.inr
        ⟨qC.1, N.activeAggregateTrueReaction_internal qC⟩ ∧
      (∀ j : Fin (p.length + 1 + 1), j.1 ≠ 0 → j.1 ≠ p.length + 1 →
        ¬ C.HasVertex (P.vertex j)) := by
  classical
  have hn : 2 ≤ n := C.nontrivial
  let result : ℕ → Prop := fun m =>
    ∃ P : N.TrueSRPath m,
      C.IsChord P ∧
      P.vertex 0 = Sum.inl s.1 ∧
      P.vertex (Fin.last m) = Sum.inr
        ⟨qC.1, N.activeAggregateTrueReaction_internal qC⟩ ∧
      (∀ j : Fin (m + 1), j.1 ≠ 0 → j.1 ≠ m → ¬ C.HasVertex (P.vertex j))
  let qv : {v : N.TrueInternalAggregateVertex α σ // v ∈ T} := ⟨Sum.inr q, hqT⟩
  let sv : {v : N.TrueInternalAggregateVertex α σ // v ∈ T} := ⟨Sum.inl s, hsT⟩
  have hadj : (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Adj sv qv := by
    refine ⟨?_, Or.inr hqs⟩
    exact Sum.inl_ne_inr
  let p' := SimpleGraph.Walk.cons hadj p
  have hsNotMem : sv ∉ p.support := by
    intro hmem
    obtain ⟨j, hjEq, hjle⟩ :=
      (SimpleGraph.Walk.mem_support_iff_exists_getVert (p := p)).mp hmem
    by_cases hj : j < p.length
    · apply hinterior j hj
      change C.HasVertex (N.aggregateVertexToTrueSRVertex (p.getVert j).1)
      rw [hjEq]
      change C.HasSpecies s.1
      exact hsCycle
    · have hjlen : j = p.length := by omega
      subst j
      have hval : Sum.inl s = Sum.inr qC := by
        have hEq : sv = p.getVert p.length := hjEq.symm
        have hEq' := hEq.trans p.getVert_length
        have hval := congrArg Subtype.val hEq'
        simpa [sv] using hval
      exact Sum.inl_ne_inr hval
  have hp' : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj p).2 ⟨hp, hsNotMem⟩
  let P := N.aggregateSourcePathToTrueSRPath T hsT hqCT p' hp'
  have hlen : p'.length = p.length + 1 := by simp [p']
  have hstart : P.vertex 0 = Sum.inl s.1 := by
    change N.aggregateVertexToTrueSRVertex (p'.getVert 0).1 = Sum.inl s.1
    rw [p'.getVert_zero]
    rfl
  have hend : P.vertex (Fin.last p'.length) =
      Sum.inr ⟨qC.1, N.activeAggregateTrueReaction_internal qC⟩ := by
    change N.aggregateVertexToTrueSRVertex (p'.getVert p'.length).1 = _
    rw [p'.getVert_length]
    rfl
  have hqNeqC : q ≠ qC := by
    intro h
    apply hqOffCycle
    simpa [h] using hqCCycle
  have hsourceEndpointsNe :
      (⟨Sum.inr q, hqT⟩ : {v : N.TrueInternalAggregateVertex α σ // v ∈ T}) ≠
        ⟨Sum.inr qC, hqCT⟩ := by
    intro h
    apply hqNeqC
    exact Sum.inr.inj (congrArg Subtype.val h)
  have hpPositive : 0 < p.length :=
    (SimpleGraph.Walk.not_nil_iff_lt_length).mp (p.not_nil_of_ne hsourceEndpointsNe)
  have hinteriorP :
      ∀ j : Fin (p'.length + 1), j.1 ≠ 0 → j.1 ≠ p'.length →
        ¬ C.HasVertex (P.vertex j) := by
    intro j hj0 hjend hCj
    have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    have hjlt : j.1 - 1 < p.length := by
      have hjle : j.1 ≤ p'.length := by omega
      have hjltlen : j.1 < p'.length := by omega
      have hjltlen' : j.1 < p.length + 1 := by simpa [p'] using hjltlen
      omega
    have hget : p'.getVert j.1 = p.getVert (j.1 - 1) := by
      simpa [p'] using
        (SimpleGraph.Walk.getVert_cons p hadj (Nat.ne_of_gt hjpos))
    change C.HasVertex (N.aggregateVertexToTrueSRVertex (p'.getVert j.1).1) at hCj
    rw [hget] at hCj
    exact hinterior (j.1 - 1) hjlt hCj
  have hstartSpecies : C.HasSpecies P.startSpecies := by
    have hsEq : P.startSpecies = s.1 := by
      apply Sum.inl.inj
      calc
        Sum.inl P.startSpecies = P.vertex 0 := P.vertex_zero.symm
        _ = Sum.inl s.1 := hstart
    obtain ⟨j, hj⟩ := hsCycle
    exact ⟨j, hj.trans hsEq.symm⟩
  have hendReaction : C.HasReaction P.endReaction.1 := by
    have hrEq : P.endReaction =
        (⟨qC.1, N.activeAggregateTrueReaction_internal qC⟩ : N.InternalTrueReaction) := by
      apply Sum.inr.inj
      calc
        Sum.inr P.endReaction = P.vertex (Fin.last p'.length) := P.vertex_last.symm
        _ = Sum.inr ⟨qC.1, N.activeAggregateTrueReaction_internal qC⟩ := hend
    obtain ⟨j, hj⟩ := hqCCycle
    exact ⟨j, hj.trans (congrArg Subtype.val hrEq).symm⟩
  have hpathLengthAtLeastTwo : 2 ≤ p'.length := by
    rw [hlen]
    omega
  have hinteriorEndpoint : ∀ a : Fin p'.length,
      C.HasVertex (P.vertex (Fin.castSucc a)) →
      C.HasVertex (P.vertex a.succ) → False := by
    intro a hstartC hendC
    by_cases ha0 : a.1 = 0
    · have hj0 : (a.succ).1 ≠ 0 := by simp [ha0]
      have hjL : (a.succ).1 ≠ p'.length := by
        have hval : (a.succ).1 = 1 := by simp [ha0]
        rw [hval]
        omega
      exact (hinteriorP a.succ hj0 hjL) hendC
    · have hj0 : (Fin.castSucc a).1 ≠ 0 := by simpa using ha0
      have hjL : (Fin.castSucc a).1 ≠ p'.length := by
        have hlt := a.isLt
        simp only [Fin.coe_castSucc]
        omega
      exact (hinteriorP (Fin.castSucc a) hj0 hjL) hstartC
  have hcycleEdgeLeftDisjoint : ∀ a t,
      ¬ (P.edge a).SameIncidence (C.leftEdge t) := by
    intro a t hsame
    have hsp : C.HasVertex (Sum.inl (P.edge a).species) := by
      change C.HasSpecies (P.edge a).species
      exact ⟨t, (C.left_species t).symm.trans hsame.1.symm⟩
    have hrx : C.HasVertex
        (Sum.inr ⟨(P.edge a).reaction, (P.edge a).internal⟩) := by
      change C.HasReaction (P.edge a).reaction
      exact ⟨t, (C.left_reaction t).symm.trans hsame.2.1.symm⟩
    rcases P.connects a with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · exact hinteriorEndpoint a (by rw [ha0]; exact hsp) (by rw [ha1]; exact hrx)
    · exact hinteriorEndpoint a (by rw [ha0]; exact hrx) (by rw [ha1]; exact hsp)
  have hcycleEdgeRightDisjoint : ∀ a t,
      ¬ (P.edge a).SameIncidence (C.rightEdge t) := by
    intro a t hsame
    have hsp : C.HasVertex (Sum.inl (P.edge a).species) := by
      change C.HasSpecies (P.edge a).species
      exact ⟨⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩,
        (C.right_species t).symm.trans hsame.1.symm⟩
    have hrx : C.HasVertex
        (Sum.inr ⟨(P.edge a).reaction, (P.edge a).internal⟩) := by
      change C.HasReaction (P.edge a).reaction
      exact ⟨t, (C.right_reaction t).symm.trans hsame.2.1.symm⟩
    rcases P.connects a with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · exact hinteriorEndpoint a (by rw [ha0]; exact hsp) (by rw [ha1]; exact hrx)
    · exact hinteriorEndpoint a (by rw [ha0]; exact hrx) (by rw [ha1]; exact hsp)
  have hchord : C.IsChord P :=
    ⟨hstartSpecies, hendReaction, hcycleEdgeLeftDisjoint, hcycleEdgeRightDisjoint⟩
  have hresult : result p'.length := by
    dsimp [result]
    exact ⟨P, hchord, hstart, hend, hinteriorP⟩
  change result (p.length + 1)
  exact hlen ▸ hresult

/-- At every active species, the strict total flux supplies a positive edge from an active
aggregate reaction class. -/
private theorem exists_positive_aggregateClass_predecessor (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (s : AggregateActiveSpecies σ) :
    ∃ ρ : N.ActiveAggregateTrueReaction α σ,
      N.TrueInternalAggregateCausalEdge (Sum.inr ρ) (Sum.inl s) := by
  classical
  have hsum : 0 < ∑ ρ : N.TrueReaction,
      (N.trueInternalClassFlux α ρ s.1) * σ s.1 :=
    N.trueInternalClassFlux_mul_sigma_pos hflow W s.2
  obtain ⟨ρ, -, hprod⟩ := exists_finset_term_same_sign Finset.univ
    (fun ρ : N.TrueReaction => N.trueInternalClassFlux α ρ s.1 * σ s.1)
    (ne_of_gt hsum)
  have hpos : 0 < N.trueInternalClassFlux α ρ s.1 * σ s.1 := by
    rcases mul_pos_iff.mp hprod with ⟨hterm, _⟩ | ⟨_, htot⟩
    · exact hterm
    · linarith
  have hflux : N.trueInternalClassFlux α ρ s.1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hpos
    exact (lt_irrefl 0 hpos)
  let q : N.ActiveAggregateTrueReaction α σ := ⟨ρ, ⟨s.1, s.2, hflux⟩⟩
  exact ⟨q, hpos⟩

/-- Strict species flux remains strict when restricted to the reaction classes in a causal
source: a positive omitted class term would be an incoming edge and source closure would include
that class. -/
theorem trueInternalAggregateSource_flux_pos (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ)
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (s : AggregateActiveSpecies σ) (hs : Sum.inl s ∈ T) :
    0 < ∑ ρ ∈ N.trueInternalAggregateSourceClasses α σ T,
      (N.trueInternalClassFlux α ρ s.1) * σ s.1 := by
  classical
  let f : N.TrueReaction → ℝ := fun ρ =>
    (N.trueInternalClassFlux α ρ s.1) * σ s.1
  let F := N.trueInternalAggregateSourceClasses α σ T
  have hglobal : 0 < ∑ ρ : N.TrueReaction, f ρ := by
    simpa [f] using N.trueInternalClassFlux_mul_sigma_pos hflow W s.2
  have houtside : ∀ ρ ∈ Fᶜ, f ρ ≤ 0 := by
    intro ρ hρ
    by_contra hnot
    have hpos : 0 < f ρ := lt_of_not_ge hnot
    have hflux : N.trueInternalClassFlux α ρ s.1 ≠ 0 := by
      intro hz
      dsimp [f] at hpos
      rw [hz, zero_mul] at hpos
      exact (lt_irrefl 0 hpos)
    let q : N.ActiveAggregateTrueReaction α σ := ⟨ρ, ⟨s.1, s.2, hflux⟩⟩
    have hedge : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s) := hpos
    have hqT : Sum.inr q ∈ T := hsource _ _ hedge hs
    have hqF : ρ ∈ F := by
      change ρ ∈ Finset.univ.filter (fun ρ : N.TrueReaction =>
        ∃ q : N.ActiveAggregateTrueReaction α σ, q.1 = ρ ∧ Sum.inr q ∈ T)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, rfl, hqT⟩
    exact (Finset.mem_compl.mp hρ) hqF
  have hsum_outside : (∑ ρ ∈ Fᶜ, f ρ) ≤ 0 :=
    Finset.sum_nonpos houtside
  have hsplit : (∑ ρ : N.TrueReaction, f ρ) =
      (∑ ρ ∈ F, f ρ) + (∑ ρ ∈ Fᶜ, f ρ) := by
    rw [← Finset.sum_add_sum_compl F f]
  rw [show (∑ ρ ∈ N.trueInternalAggregateSourceClasses α σ T,
      (N.trueInternalClassFlux α ρ s.1) * σ s.1) = ∑ ρ ∈ F, f ρ by rfl]
  linarith [hglobal, hsplit]

/-- A finite source component of the aggregate sign-causality graph contains both species and
true-reaction vertices. Unlike an existential-channel quotient edge, every edge here uses the
net flux of its whole true-reaction class. -/
theorem exists_trueInternalAggregateCausalSource_data (N : Network S)
    (hflow : N.ZeroComplexReactionsAreFlows)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (W : N.fullyOpen.StrongConcordanceWitness α σ) :
    ∃ T : Finset (N.TrueInternalAggregateVertex α σ),
      T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ T,
        Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge) a b) ∧
      (∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T) ∧
      (CRNT.relationGraphOn N.TrueInternalAggregateCausalEdge T).Connected ∧
      (∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T) ∧
      (∀ s : AggregateActiveSpecies σ, Sum.inl s ∈ T →
        0 < ∑ ρ ∈ N.trueInternalAggregateSourceClasses α σ T,
          (N.trueInternalClassFlux α ρ s.1) * σ s.1) := by
  classical
  letI : Nonempty (AggregateActiveSpecies σ) := by
    by_contra h
    have hall : ∀ s : S, σ s = 0 := by
      intro s
      by_contra hs
      exact h ⟨⟨s, hs⟩⟩
    apply W.sigma_ne
    funext s
    exact hall s
  letI : Nonempty (N.TrueInternalAggregateVertex α σ) :=
    ⟨Sum.inl (Classical.choice inferInstance)⟩
  obtain ⟨T, hne, hscc, hsource⟩ :=
    CRNT.exists_finite_source (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ))
  have hconnected : (CRNT.relationGraphOn N.TrueInternalAggregateCausalEdge T).Connected :=
    CRNT.relationGraphOn_connected_of_source N.TrueInternalAggregateCausalEdge T
      hne hscc hsource
  obtain ⟨v, hv⟩ := hne
  cases v with
  | inl s =>
      have hspecies : ∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T := ⟨s, hv⟩
      obtain ⟨ρ, hedge⟩ := N.exists_positive_aggregateClass_predecessor hflow W s
      have hρ : Sum.inr ρ ∈ T := hsource _ _ hedge hv
      have hlocal : ∀ s : AggregateActiveSpecies σ, Sum.inl s ∈ T →
          0 < ∑ ρ ∈ N.trueInternalAggregateSourceClasses α σ T,
            (N.trueInternalClassFlux α ρ s.1) * σ s.1 := by
        intro s hs
        exact N.trueInternalAggregateSource_flux_pos hflow W T hsource s hs
      exact ⟨T, ⟨Sum.inl s, hv⟩, hscc, hsource, hconnected, hspecies, ⟨ρ, hρ⟩, hlocal⟩
  | inr ρ =>
      have hreaction : ∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T := ⟨ρ, hv⟩
      obtain ⟨s, hedge⟩ := N.activeAggregateClass_has_negative_edge W ρ
      have hs : Sum.inl s ∈ T := hsource _ _ hedge hv
      have hlocal : ∀ s : AggregateActiveSpecies σ, Sum.inl s ∈ T →
          0 < ∑ ρ ∈ N.trueInternalAggregateSourceClasses α σ T,
            (N.trueInternalClassFlux α ρ s.1) * σ s.1 := by
        intro s hs
        exact N.trueInternalAggregateSource_flux_pos hflow W T hsource s hs
      exact ⟨T, ⟨Sum.inr ρ, hv⟩, hscc, hsource, hconnected, ⟨s, hs⟩, hreaction, hlocal⟩

private def trueInternalAggregateVertexIsSpecies (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} :
    N.TrueInternalAggregateVertex α σ → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private theorem trueInternalAggregateCausalEdge_flips_kind (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    {a b : N.TrueInternalAggregateVertex α σ}
    (h : N.TrueInternalAggregateCausalEdge a b) :
    N.trueInternalAggregateVertexIsSpecies b =
      !N.trueInternalAggregateVertexIsSpecies a := by
  cases a <;> cases b <;> simp_all [TrueInternalAggregateCausalEdge,
    trueInternalAggregateVertexIsSpecies]

private theorem trueInternalAggregateCausalEdge_irrefl (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (v : N.TrueInternalAggregateVertex α σ) :
    ¬ N.TrueInternalAggregateCausalEdge v v := by
  cases v <;> simp [TrueInternalAggregateCausalEdge]

private theorem exists_trueInternalAggregateSource_successor (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge) a b)
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T))
    (v : N.TrueInternalAggregateVertex α σ) (hv : v ∈ T) :
    ∃ w, w ∈ T ∧ N.TrueInternalAggregateCausalEdge v w := by
  let target : N.TrueInternalAggregateVertex α σ :=
    match v with
    | Sum.inl _ => Sum.inr hparts.2.choose
    | Sum.inr _ => Sum.inl hparts.1.choose
  have htarget : target ∈ T := by
    cases v with
    | inl _ => exact hparts.2.choose_spec
    | inr _ => exact hparts.1.choose_spec
  have hvne : v ≠ target := by cases v <;> simp [target]
  obtain ⟨w, hvw, hwt⟩ := exists_first_step_of_reflTransGen
    (hscc v hv target htarget) hvne
  exact ⟨w, CRNT.source_closed_under_predecessors hsource hwt htarget, hvw⟩

private noncomputable def trueInternalAggregateSourceStep (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge) a b)
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T)) :
    {v : N.TrueInternalAggregateVertex α σ // v ∈ T} →
      {v : N.TrueInternalAggregateVertex α σ // v ∈ T} := by
  classical
  intro v
  let hout := N.exists_trueInternalAggregateSource_successor T hscc hsource hparts v.1 v.2
  exact ⟨Classical.choose hout, (Classical.choose_spec hout).1⟩

private theorem trueInternalAggregateSourceStep_edge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge) a b)
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T))
    (v : {v : N.TrueInternalAggregateVertex α σ // v ∈ T}) :
    N.TrueInternalAggregateCausalEdge v.1
      (N.trueInternalAggregateSourceStep T hscc hsource hparts v).1 := by
  exact (Classical.choose_spec
    (N.exists_trueInternalAggregateSource_successor T hscc hsource hparts v.1 v.2)).2

/-- Every finite aggregate sign-causality source contains a simple directed cycle. Its vertices
are true-reaction classes, so no reaction-class repetition is hidden by channel representatives. -/
theorem exists_simple_directed_cycle_in_trueInternalAggregateSource (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hscc : ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge) a b)
    (hsource : ∀ a b, N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (hparts : (∃ s : AggregateActiveSpecies σ, Sum.inl s ∈ T) ∧
      (∃ ρ : N.ActiveAggregateTrueReaction α σ, Sum.inr ρ ∈ T)) :
    ∃ p : ℕ, 2 ≤ p ∧ Even p ∧
      ∃ c : Fin p → N.TrueInternalAggregateVertex α σ,
        Function.Injective c ∧ (∀ i, c i ∈ T) ∧
        (∀ i, N.TrueInternalAggregateCausalEdge (c i) (c (finRotate p i))) := by
  classical
  let f := N.trueInternalAggregateSourceStep T hscc hsource hparts
  letI : Nonempty {v : N.TrueInternalAggregateVertex α σ // v ∈ T} :=
    ⟨⟨Sum.inl hparts.1.choose, hparts.1.choose_spec⟩⟩
  obtain ⟨x, hxper⟩ := exists_periodic_point_finite f
  let p := Function.minimalPeriod f x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hxper
  have hkind : ∀ k : ℕ,
      N.trueInternalAggregateVertexIsSpecies (f^[k] x).1 =
        if k % 2 = 0 then N.trueInternalAggregateVertexIsSpecies x.1
        else !N.trueInternalAggregateVertexIsSpecies x.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hflip := N.trueInternalAggregateCausalEdge_flips_kind
          (N.trueInternalAggregateSourceStep_edge T hscc hsource hparts (f^[k] x))
        change N.trueInternalAggregateVertexIsSpecies (f (f^[k] x)).1 =
          !N.trueInternalAggregateVertexIsSpecies (f^[k] x).1 at hflip
        rw [Function.iterate_succ_apply']
        by_cases heven : k % 2 = 0
        · have hnext : (k + 1) % 2 = 1 := by omega
          simp [heven, hnext, ih, hflip]
        · have hnext : (k + 1) % 2 = 0 := by omega
          simp [heven, hnext, ih, hflip]
  have hperiodfix : f^[p] x = x := by
    simpa [p] using (Function.iterate_minimalPeriod (f := f) (x := x))
  have htagfix : N.trueInternalAggregateVertexIsSpecies (f^[p] x).1 =
      N.trueInternalAggregateVertexIsSpecies x.1 := congrArg
        (fun z : {v : N.TrueInternalAggregateVertex α σ // v ∈ T} =>
          N.trueInternalAggregateVertexIsSpecies z.1) hperiodfix
  have hpeven : Even p := by
    by_contra hnot
    have hmod : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
    have hbad : N.trueInternalAggregateVertexIsSpecies x.1 =
        !N.trueInternalAggregateVertexIsSpecies x.1 := by
      calc
        N.trueInternalAggregateVertexIsSpecies x.1 =
            N.trueInternalAggregateVertexIsSpecies (f^[p] x).1 := htagfix.symm
        _ = !N.trueInternalAggregateVertexIsSpecies x.1 := by
          rw [hkind p]
          simp [hmod]
    cases htag : N.trueInternalAggregateVertexIsSpecies x.1 <;> simp [htag] at hbad
  have hpne : p ≠ 1 := by
    intro hp1
    have hfix := Function.iterate_minimalPeriod (f := f) (x := x)
    have hp1' : Function.minimalPeriod f x = 1 := by simpa [p] using hp1
    rw [hp1', Function.iterate_one] at hfix
    have hstep := N.trueInternalAggregateSourceStep_edge T hscc hsource hparts x
    change N.TrueInternalAggregateCausalEdge x.1 (f x).1 at hstep
    exact N.trueInternalAggregateCausalEdge_irrefl x.1 (by simpa [hfix] using hstep)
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
    have hed := N.trueInternalAggregateSourceStep_edge T hscc hsource hparts
      (f^[i.1] x)
    change N.TrueInternalAggregateCausalEdge (f^[i.1] x).1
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
    change N.TrueInternalAggregateCausalEdge (f^[i.1] x).1
      (f^[((finRotate p i).1)] x).1
    rw [hrot]
    rw [← congrArg Subtype.val hnext]
    exact hed

/-- Rotate a simple bipartite directed cycle, if needed, so that its first vertex is a species.
This leaves the cycle edges and vertex injectivity unchanged. -/
private theorem rotate_trueInternalAggregateCycle_to_species (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {p : ℕ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hp2 : 2 ≤ p) (c : Fin p → N.TrueInternalAggregateVertex α σ)
    (hcinj : Function.Injective c)
    (hcT : ∀ i, c i ∈ T)
    (hcedge : ∀ i, N.TrueInternalAggregateCausalEdge (c i) (c (finRotate p i))) :
    ∃ d : Fin p → N.TrueInternalAggregateVertex α σ,
      Function.Injective d ∧
      (∀ i, d i ∈ T) ∧
      (∃ s : AggregateActiveSpecies σ, d ⟨0, by omega⟩ = Sum.inl s) ∧
      (∀ i, N.TrueInternalAggregateCausalEdge (d i) (d (finRotate p i))) := by
  classical
  letI : NeZero p := ⟨by omega⟩
  by_cases hspecies : N.trueInternalAggregateVertexIsSpecies (c 0) = true
  · refine ⟨c, hcinj, ?_, ?_, hcedge⟩
    · exact hcT
    · cases h : c 0 with
      | inl s => exact ⟨s, by simpa using h⟩
      | inr ρ => simp [trueInternalAggregateVertexIsSpecies, h] at hspecies
  · have hreaction : N.trueInternalAggregateVertexIsSpecies (c 0) = false := by
      cases h : N.trueInternalAggregateVertexIsSpecies (c 0) <;> simp_all
    let d : Fin p → N.TrueInternalAggregateVertex α σ := fun i => c (finRotate p i)
    have hrot0 : finRotate p (0 : Fin p) = (1 : Fin p) := by
      apply Fin.ext
      have hp1 : 1 < p := by omega
      have h := congrArg Fin.val (finRotate_apply (0 : Fin p))
      simpa [Fin.add_def, hp1] using h
    have hflip := N.trueInternalAggregateCausalEdge_flips_kind (hcedge 0)
    change N.trueInternalAggregateVertexIsSpecies (c (finRotate p 0)) =
      !N.trueInternalAggregateVertexIsSpecies (c 0) at hflip
    rw [hrot0, hreaction] at hflip
    have hd0 : N.trueInternalAggregateVertexIsSpecies (d 0) = true := by
      simpa [d] using hflip
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply (finRotate p).injective
      apply hcinj
      exact hij
    · intro i
      exact hcT (finRotate p i)
    · cases h : d 0 with
      | inl s => exact ⟨s, by simpa using h⟩
      | inr ρ => simp [trueInternalAggregateVertexIsSpecies, h] at hd0
    · intro i
      exact hcedge (finRotate p i)

private theorem trueInternalAggregateCycle_length_even_half (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {p : ℕ}
    (hp2 : 2 ≤ p) (hpeven : Even p)
    (c : Fin p → N.TrueInternalAggregateVertex α σ)
    (hstart : ∃ s : AggregateActiveSpecies σ,
      c ⟨0, by omega⟩ = Sum.inl s)
    (hcedge : ∀ i, N.TrueInternalAggregateCausalEdge (c i) (c (finRotate p i))) :
    ∃ n : ℕ, p = 2 * n ∧ 2 ≤ n := by
  classical
  have hp4 : 4 ≤ p := by
    by_contra hnot
    have hlt : p < 4 := Nat.lt_of_not_ge hnot
    have hpeq : p = 2 := by
      have hmod := Nat.even_iff.mp hpeven
      omega
    subst p
    letI : NeZero 2 := ⟨by decide⟩
    have hrot0 : finRotate 2 (0 : Fin 2) = 1 := by
      apply Fin.ext
      have h := congrArg Fin.val (finRotate_apply (0 : Fin 2))
      norm_num [Fin.add_def] at h ⊢
    have hrot1 : finRotate 2 (1 : Fin 2) = 0 := by
      apply Fin.ext
      have h := congrArg Fin.val (finRotate_apply (1 : Fin 2))
      norm_num [Fin.add_def] at h ⊢
    obtain ⟨s, hs⟩ := hstart
    have hs' : c (0 : Fin 2) = Sum.inl s := by simpa using hs
    have h01 := hcedge (0 : Fin 2)
    rw [hs', hrot0] at h01
    cases hq : c 1 with
    | inl t => rw [hq] at h01; simp [TrueInternalAggregateCausalEdge] at h01
    | inr q =>
        rw [hq] at h01
        have hneg :
            N.trueInternalClassFlux α q.1 s.1 * σ s.1 < 0 := by
          change N.trueInternalClassFlux α q.1 s.1 * σ s.1 < 0 at h01
          exact h01
        have h10 := hcedge (1 : Fin 2)
        rw [hq, hrot1, hs'] at h10
        have hpos :
            0 < N.trueInternalClassFlux α q.1 s.1 * σ s.1 := by
          change 0 < N.trueInternalClassFlux α q.1 s.1 * σ s.1 at h10
          exact h10
        linarith
  refine ⟨p / 2, ?_, ?_⟩
  · have hmod := Nat.even_iff.mp hpeven
    omega
  · omega

private def aggregateEvenCycleIndex (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.1, by omega⟩

private def aggregateOddCycleIndex (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.1 + 1, by omega⟩

private theorem finRotate_aggregateEvenIndex (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    finRotate (2 * n) (aggregateEvenCycleIndex n i) = aggregateOddCycleIndex n i := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  apply Fin.ext
  have hrot :
      (finRotate (2 * n) (aggregateEvenCycleIndex n i)).1 =
        (2 * i.1 + 1) % (2 * n) := by
    rw [finRotate_apply]
    simp [Fin.add_def, aggregateEvenCycleIndex, aggregateOddCycleIndex]
  rw [hrot, Nat.mod_eq_of_lt (by omega)]
  simp [aggregateOddCycleIndex]

private theorem finRotate_aggregateOddIndex (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    finRotate (2 * n) (aggregateOddCycleIndex n i) =
      aggregateEvenCycleIndex n (finRotate n i) := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  apply Fin.ext
  have hn1 : 1 < n := by omega
  have hp1 : 1 < 2 * n := by omega
  have hsmall : (finRotate n i).1 = (i.1 + 1) % n := by
    have h := congrArg Fin.val (finRotate_apply i)
    simpa [Fin.add_def, hn1] using h
  have hlarge :
      (finRotate (2 * n) (aggregateOddCycleIndex n i)).1 =
        (2 * i.1 + 2) % (2 * n) := by
    have h := congrArg Fin.val (finRotate_apply (aggregateOddCycleIndex n i))
    simpa [aggregateOddCycleIndex, Fin.add_def, hp1] using h
  change (finRotate (2 * n) (aggregateOddCycleIndex n i)).1 =
    2 * (finRotate n i).1
  rcases Nat.lt_or_ge (i.1 + 1) n with hlt | hge
  · have hsmall' : (finRotate n i).1 = i.1 + 1 := by
      rw [Nat.mod_eq_of_lt hlt] at hsmall
      exact hsmall
    rw [hlarge, hsmall', Nat.mod_eq_of_lt (by omega)]
    rfl
  · have heq : i.1 + 1 = n := by omega
    have hsmall' : (finRotate n i).1 = 0 := by
      rw [heq, Nat.mod_self] at hsmall
      exact hsmall
    rw [hlarge, hsmall']
    rw [show 2 * i.1 + 2 = 2 * n by omega]
    rw [Nat.mod_self]

private theorem trueSRCycle_of_simple_aggregate_cycle (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {p : ℕ}
    (hp2 : 2 ≤ p) (hpeven : Even p)
    (c : Fin p → N.TrueInternalAggregateVertex α σ)
    (hcinj : Function.Injective c)
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hcT : ∀ i, c i ∈ T)
    (hstart : ∃ s : AggregateActiveSpecies σ,
      c ⟨0, by omega⟩ = Sum.inl s)
    (hcedge : ∀ i, N.TrueInternalAggregateCausalEdge (c i) (c (finRotate p i))) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ C : N.TrueSRCycle n,
      ∃ heq : p = 2 * n,
      C.Even ∧
      (∀ i, C.isCPair i ↔
        σ (C.species i) * σ (C.species (finRotate n i)) < 0) ∧
      (∀ i, (C.leftEdge i).representative = (C.rightEdge i).representative) ∧
      (∀ i, ∃ s : AggregateActiveSpecies σ,
        s.1 = C.species i ∧ Sum.inl s ∈ T) ∧
      (∀ i, C.reaction i ∈ N.trueInternalAggregateSourceClasses α σ T) ∧
      (∀ i, N.aggregateVertexToTrueSRVertex
        (c (Fin.cast heq.symm (aggregateEvenCycleIndex n i))) = Sum.inl (C.species i)) ∧
      (∀ i, N.aggregateVertexToTrueSRVertex
        (c (Fin.cast heq.symm (aggregateOddCycleIndex n i))) =
          Sum.inr ⟨C.reaction i, C.reaction_internal i⟩) ∧
      ∃ β : Fin n → ℝ,
        (∀ i t, N.trueInternalClassFlux α (C.reaction i) t =
          β i * N.reactionVector (C.rightEdge i).representative t) ∧
        (∀ i, N.trueInternalClassFlux α (C.reaction i) (C.species i) *
          σ (C.species i) < 0) ∧
        (∀ i, 0 < N.trueInternalClassFlux α (C.reaction i)
          (C.species (finRotate n i)) * σ (C.species (finRotate n i))) := by
  classical
  obtain ⟨n, hpn, hn2⟩ :=
    N.trueInternalAggregateCycle_length_even_half hp2 hpeven c hstart hcedge
  subst p
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  have hkind : ∀ k : ℕ, ∀ hk : k < 2 * n,
      N.trueInternalAggregateVertexIsSpecies (c ⟨k, hk⟩) =
        if k % 2 = 0 then true else false := by
    intro k
    induction k with
    | zero =>
        intro hk
        obtain ⟨s, hs⟩ := hstart
        have hzero : (⟨0, hk⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := by
          apply Fin.ext
          rfl
        rw [hzero, hs]
        simp [trueInternalAggregateVertexIsSpecies]
    | succ k ih =>
        intro hk
        have hklt : k < 2 * n := by omega
        have hrot : finRotate (2 * n) ⟨k, hklt⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          rw [finRotate_apply]
          simp [Fin.add_def, Nat.mod_eq_of_lt hk]
        have hflip := N.trueInternalAggregateCausalEdge_flips_kind
          (hcedge ⟨k, hklt⟩)
        change N.trueInternalAggregateVertexIsSpecies
            (c (finRotate (2 * n) ⟨k, hklt⟩)) =
          !N.trueInternalAggregateVertexIsSpecies (c ⟨k, hklt⟩) at hflip
        rw [hrot, ih hklt] at hflip
        by_cases heven : k % 2 = 0
        · have hnext : (k + 1) % 2 = 1 := by omega
          simpa [heven, hnext] using hflip
        · have hnext : (k + 1) % 2 = 0 := by omega
          simpa [heven, hnext] using hflip
  have hspeciesAt : ∀ i : Fin n,
      ∃ s : AggregateActiveSpecies σ,
        c (aggregateEvenCycleIndex n i) = Sum.inl s := by
    intro i
    have htag : N.trueInternalAggregateVertexIsSpecies
        (c (aggregateEvenCycleIndex n i)) = true := by
      have h := hkind (2 * i.1) (by omega)
      simpa [aggregateEvenCycleIndex] using h
    cases hv : c (aggregateEvenCycleIndex n i) with
    | inl s => exact ⟨s, rfl⟩
    | inr ρ => simp [trueInternalAggregateVertexIsSpecies, hv] at htag
  have hreactionAt : ∀ i : Fin n,
      ∃ ρ : N.ActiveAggregateTrueReaction α σ,
        c (aggregateOddCycleIndex n i) = Sum.inr ρ := by
    intro i
    have htag : N.trueInternalAggregateVertexIsSpecies
        (c (aggregateOddCycleIndex n i)) = false := by
      have h := hkind (2 * i.1 + 1) (by omega)
      simpa [aggregateOddCycleIndex] using h
    cases hv : c (aggregateOddCycleIndex n i) with
    | inl s => simp [trueInternalAggregateVertexIsSpecies, hv] at htag
    | inr ρ => exact ⟨ρ, rfl⟩
  let sp : Fin n → AggregateActiveSpecies σ := fun i => Classical.choose (hspeciesAt i)
  let rx : Fin n → N.ActiveAggregateTrueReaction α σ :=
    fun i => Classical.choose (hreactionAt i)
  have hsp : ∀ i, c (aggregateEvenCycleIndex n i) = Sum.inl (sp i) :=
    fun i => Classical.choose_spec (hspeciesAt i)
  have hrx : ∀ i, c (aggregateOddCycleIndex n i) = Sum.inr (rx i) :=
    fun i => Classical.choose_spec (hreactionAt i)
  have hspT : ∀ i, Sum.inl (sp i) ∈ T := by
    intro i
    have h := hcT (aggregateEvenCycleIndex n i)
    rw [hsp i] at h
    exact h
  have hrxT : ∀ i, Sum.inr (rx i) ∈ T := by
    intro i
    have h := hcT (aggregateOddCycleIndex n i)
    rw [hrx i] at h
    exact h
  have hneg : ∀ i : Fin n,
      N.trueInternalClassFlux α (rx i).1 (sp i).1 * σ (sp i).1 < 0 := by
    intro i
    have hedge := hcedge (aggregateEvenCycleIndex n i)
    rw [hsp i, finRotate_aggregateEvenIndex n hn2 i, hrx i] at hedge
    change N.trueInternalClassFlux α (rx i).1 (sp i).1 * σ (sp i).1 < 0 at hedge
    exact hedge
  have hpos : ∀ i : Fin n,
      0 < N.trueInternalClassFlux α (rx i).1 (sp (finRotate n i)).1 *
        σ (sp (finRotate n i)).1 := by
    intro i
    have hedge := hcedge (aggregateOddCycleIndex n i)
    rw [hrx i, finRotate_aggregateOddIndex n hn2 i,
      hsp (finRotate n i)] at hedge
    change 0 < N.trueInternalClassFlux α (rx i).1 (sp (finRotate n i)).1 *
      σ (sp (finRotate n i)).1 at hedge
    exact hedge
  let repWitness (i : Fin n) :=
    N.exists_nonzero_channel_of_trueInternalClassFlux (rx i).1 (sp i).1
      (by
        intro hz
        have hneg_i := hneg i
        rw [hz, zero_mul] at hneg_i
        exact (lt_irrefl (0 : ℝ)) hneg_i)
  let rep (i : Fin n) : N.R := Classical.choose (repWitness i)
  have hrepSpec (i : Fin n) := Classical.choose_spec (repWitness i)
  have hrepNF (i : Fin n) : rep i ∈ N.nonflowOriginalChannels := (hrepSpec i).1
  have hrepClass (i : Fin n) : N.trueReaction (rep i) = (rx i).1 := (hrepSpec i).2.1
  have hterm (i : Fin n) :
      α (Sum.inl (rep i) : N.fullyOpen.R) *
        N.reactionVector (rep i) (sp i).1 ≠ 0 := (hrepSpec i).2.2
  have hνleft (i : Fin n) : N.reactionVector (rep i) (sp i).1 ≠ 0 := by
    intro hz
    apply hterm i
    rw [hz, mul_zero]
  have hscalar (i : Fin n) : ∃ β : ℝ, ∀ t : S,
      N.trueInternalClassFlux α (rx i).1 t = β * N.reactionVector (rep i) t :=
    N.exists_scalar_mul_reactionVector_eq_trueInternalClassFlux (rx i).1
      (sp i).1 (hrepNF i) (hrepClass i) (hνleft i)
  let beta (i : Fin n) : ℝ := Classical.choose (hscalar i)
  have hbeta (i : Fin n) (t : S) :
      N.trueInternalClassFlux α (rx i).1 t = beta i * N.reactionVector (rep i) t :=
    Classical.choose_spec (hscalar i) t
  have hbetaNe (i : Fin n) : beta i ≠ 0 := by
    intro hz
    have hflux : N.trueInternalClassFlux α (rx i).1 (sp i).1 ≠ 0 := by
      intro hz0
      have hneg_i := hneg i
      rw [hz0, zero_mul] at hneg_i
      exact (lt_irrefl (0 : ℝ)) hneg_i
    have hzero : N.trueInternalClassFlux α (rx i).1 (sp i).1 = 0 := by
      rw [hbeta i (sp i).1, hz]
      simp
    exact hflux hzero
  have hνright (i : Fin n) :
      N.reactionVector (rep i) (sp (finRotate n i)).1 ≠ 0 := by
    intro hz
    have hposi := hpos i
    rw [hbeta i (sp (finRotate n i)).1, hz, mul_zero, zero_mul] at hposi
    exact (lt_irrefl (0 : ℝ)) hposi
  have hnotflow (i : Fin n) : ¬ N.IsFlowChannel (rep i) := by
    simpa [nonflowOriginalChannels] using hrepNF i
  let leftE (i : Fin n) : N.TrueSREdge :=
    N.trueSREdgeOfReactionVectorNe (rep i) (hnotflow i) (sp i).1 (hνleft i)
  let rightE (i : Fin n) : N.TrueSREdge :=
    N.trueSREdgeOfReactionVectorNe (rep i) (hnotflow i)
      (sp (finRotate n i)).1 (hνright i)
  let C : N.TrueSRCycle n := {
    nontrivial := hn2
    species := fun i => (sp i).1
    reaction := fun i => (rx i).1
    leftEdge := leftE
    rightEdge := rightE
    left_species := by intro i; simp [leftE]
    left_reaction := by
      intro i
      rw [N.trueSREdgeOfReactionVectorNe_reaction, hrepClass]
    right_species := by
      intro i
      simp only [rightE, trueSREdgeOfReactionVectorNe_species]
      have hrot : finRotate n i =
          (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := by
        apply Fin.ext
        rw [finRotate_apply]
        simp [Fin.add_def]
      rw [hrot]
    right_reaction := by
      intro i
      rw [N.trueSREdgeOfReactionVectorNe_reaction, hrepClass]
    species_injective := by
      intro i j hij
      have hvertices : c (aggregateEvenCycleIndex n i) =
          c (aggregateEvenCycleIndex n j) := by
        rw [hsp i, hsp j]
        exact congrArg Sum.inl (Subtype.ext hij)
      have hidx := hcinj hvertices
      apply Fin.ext
      have hv := congrArg Fin.val hidx
      simpa [aggregateEvenCycleIndex] using hv
    reaction_injective := by
      intro i j hij
      have hvertices : c (aggregateOddCycleIndex n i) =
          c (aggregateOddCycleIndex n j) := by
        rw [hrx i, hrx j]
        exact congrArg Sum.inr (Subtype.ext hij)
      have hidx := hcinj hvertices
      apply Fin.ext
      have hv := congrArg Fin.val hidx
      simpa [aggregateOddCycleIndex] using hv
  }
  have hpairRV : ∀ i : Fin n,
      ((leftE i).endpoint = (rightE i).endpoint) ↔
        0 < N.reactionVector (rep i) (sp i).1 *
          N.reactionVector (rep i) (sp (finRotate n i)).1 := by
    intro i
    have hsame := N.trueSREdge_sameEndpoint_iff_direction_mul_pos
      (rep i) (hnotflow i) (sp i).1 (sp (finRotate n i)).1
      (hνleft i) (hνright i)
    have hdirL : N.reactionDirectionSign (rep i) (sp i).1 =
        -N.reactionVector (rep i) (sp i).1 := by
      simp [reactionDirectionSign, reactionVector_apply]
    have hdirR : N.reactionDirectionSign (rep i) (sp (finRotate n i)).1 =
        -N.reactionVector (rep i) (sp (finRotate n i)).1 := by
      simp [reactionDirectionSign, reactionVector_apply]
    rw [hdirL, hdirR] at hsame
    have hnegmul :
        (0 < (-N.reactionVector (rep i) (sp i).1) *
          (-N.reactionVector (rep i) (sp (finRotate n i)).1)) ↔
        0 < N.reactionVector (rep i) (sp i).1 *
          N.reactionVector (rep i) (sp (finRotate n i)).1 := by
      constructor <;> intro h <;> nlinarith
    simpa [leftE, rightE] using hsame.trans hnegmul
  have hfluxProduct : ∀ i : Fin n,
      (N.reactionVector (rep i) (sp i).1 * σ (sp i).1) *
        (N.reactionVector (rep i) (sp (finRotate n i)).1 *
          σ (sp (finRotate n i)).1) < 0 := by
    intro i
    have hneg' : beta i *
        (N.reactionVector (rep i) (sp i).1 * σ (sp i).1) < 0 := by
      calc
        beta i * (N.reactionVector (rep i) (sp i).1 * σ (sp i).1) =
            (beta i * N.reactionVector (rep i) (sp i).1) * σ (sp i).1 := by ring
        _ = N.trueInternalClassFlux α (rx i).1 (sp i).1 * σ (sp i).1 := by
          rw [hbeta i]
        _ < 0 := hneg i
    have hpos' : beta i *
        (N.reactionVector (rep i) (sp (finRotate n i)).1 *
          σ (sp (finRotate n i)).1) > 0 := by
      calc
        beta i * (N.reactionVector (rep i) (sp (finRotate n i)).1 *
            σ (sp (finRotate n i)).1) =
            (beta i * N.reactionVector (rep i) (sp (finRotate n i)).1) *
              σ (sp (finRotate n i)).1 := by ring
        _ = N.trueInternalClassFlux α (rx i).1
              (sp (finRotate n i)).1 * σ (sp (finRotate n i)).1 := by
          rw [hbeta i]
        _ > 0 := hpos i
    rcases lt_or_gt_of_ne (hbetaNe i) with hbneg | hbpos
    · have hleft : 0 < N.reactionVector (rep i) (sp i).1 * σ (sp i).1 := by
        by_contra h
        have hle : N.reactionVector (rep i) (sp i).1 * σ (sp i).1 ≤ 0 :=
          le_of_not_gt h
        have hnonneg := mul_nonneg_of_nonpos_of_nonpos hbneg.le hle
        exact (not_lt_of_ge hnonneg) hneg'
      have hright : N.reactionVector (rep i) (sp (finRotate n i)).1 *
          σ (sp (finRotate n i)).1 < 0 := by
        by_contra h
        have hge : 0 ≤ N.reactionVector (rep i) (sp (finRotate n i)).1 *
            σ (sp (finRotate n i)).1 := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg hbneg.le hge
        exact (not_lt_of_ge hnonpos) hpos'
      exact mul_neg_of_pos_of_neg hleft hright
    · have hleft : N.reactionVector (rep i) (sp i).1 * σ (sp i).1 < 0 := by
        by_contra h
        have hge : 0 ≤ N.reactionVector (rep i) (sp i).1 * σ (sp i).1 :=
          le_of_not_gt h
        have hnonneg := mul_nonneg hbpos.le hge
        exact (not_lt_of_ge hnonneg) hneg'
      have hright : 0 < N.reactionVector (rep i) (sp (finRotate n i)).1 *
          σ (sp (finRotate n i)).1 := by
        by_contra h
        have hle : N.reactionVector (rep i) (sp (finRotate n i)).1 *
            σ (sp (finRotate n i)).1 ≤ 0 := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos hbpos.le hle
        exact (not_lt_of_ge hnonpos) hpos'
      exact mul_neg_of_neg_of_pos hleft hright
  have hsignPair : ∀ i : Fin n,
      (0 < N.reactionVector (rep i) (sp i).1 *
        N.reactionVector (rep i) (sp (finRotate n i)).1) ↔
      σ (sp i).1 * σ (sp (finRotate n i)).1 < 0 := by
    intro i
    have hprod :
        (N.reactionVector (rep i) (sp i).1 *
          N.reactionVector (rep i) (sp (finRotate n i)).1) *
        (σ (sp i).1 * σ (sp (finRotate n i)).1) < 0 := by
      calc
        _ = (N.reactionVector (rep i) (sp i).1 * σ (sp i).1) *
            (N.reactionVector (rep i) (sp (finRotate n i)).1 *
              σ (sp (finRotate n i)).1) := by ring
        _ < 0 := hfluxProduct i
    have hνne : N.reactionVector (rep i) (sp i).1 *
        N.reactionVector (rep i) (sp (finRotate n i)).1 ≠ 0 :=
      mul_ne_zero (hνleft i) (hνright i)
    constructor
    · intro hνpos
      by_contra hσ
      have hσge : 0 ≤ σ (sp i).1 * σ (sp (finRotate n i)).1 := le_of_not_gt hσ
      exact (not_lt_of_ge
        (mul_nonneg (le_of_lt hνpos) hσge)) hprod
    · intro hσneg
      rcases lt_or_gt_of_ne hνne with hνneg | hνpos
      · have hnonneg := mul_nonneg_of_nonpos_of_nonpos
          (le_of_lt hνneg) (le_of_lt hσneg)
        exact False.elim ((not_lt_of_ge hnonneg) hprod)
      · exact hνpos
  have hpair : ∀ i : Fin n,
      C.isCPair i ↔ σ (C.species i) * σ (C.species (finRotate n i)) < 0 := by
    intro i
    change (C.leftEdge i).endpoint = (C.rightEdge i).endpoint ↔ _
    change (leftE i).endpoint = (rightE i).endpoint ↔ _
    rw [hpairRV i, hsignPair i]
  have hspeciesNonzero : ∀ i : Fin n, σ (C.species i) ≠ 0 := by
    intro i
    exact (sp i).2
  have heven : C.Even := by
    change Even ((Finset.univ.filter C.isCPair).card)
    rw [show Finset.univ.filter C.isCPair =
        Finset.univ.filter
          (fun i => σ (C.species i) * σ (C.species (finRotate n i)) < 0) by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpair i]
    exact cyclic_sign_changes_even (fun i => σ (C.species i)) hspeciesNonzero
  refine ⟨n, hn2, C, rfl, heven, hpair, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [C, leftE, rightE]
  · intro i
    refine ⟨sp i, ?_, hspT i⟩
    simp [C]
  · intro i
    change (rx i).1 ∈ N.trueInternalAggregateSourceClasses α σ T
    change (rx i).1 ∈ Finset.univ.filter (fun ρ : N.TrueReaction =>
      ∃ q : N.ActiveAggregateTrueReaction α σ, q.1 = ρ ∧ Sum.inr q ∈ T)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rx i, rfl, hrxT i⟩
  · intro i
    simpa [aggregateVertexToTrueSRVertex, hsp, C]
  · intro i
    simpa [aggregateVertexToTrueSRVertex, hrx, C]
  · refine ⟨beta, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i t
      simpa [C, rightE] using hbeta i t
    · intro i
      simpa [C] using hneg i
    · intro i
      simpa [C] using hpos i

/-- A simple directed aggregate path from a species to a reaction class closes to an even
true-SR cycle when that reaction has a causal edge back to the start species. This packages
the cycle extraction needed for the degenerate directed-chord case. -/
private theorem trueSRCycle_of_directed_species_loop (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    {T : Finset (N.TrueInternalAggregateVertex α σ)} {m : ℕ}
    (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m)
    (hinj : Function.Injective P.vertex)
    {s : AggregateActiveSpecies σ} {q : N.ActiveAggregateTrueReaction α σ}
    (hstart : P.vertex ⟨0, by omega⟩ = Sum.inl s)
    (hend : P.vertex ⟨m, by omega⟩ = Sum.inr q)
    (hclose : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s)) :
    ∃ n, 2 ≤ n ∧ ∃ C : N.TrueSRCycle n, C.Even := by
  classical
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst m
    have hval : Sum.inl s = Sum.inr q := by
      calc
        Sum.inl s = P.vertex ⟨0, by omega⟩ := hstart.symm
        _ = P.vertex ⟨0, by omega⟩ := rfl
        _ = Sum.inr q := hend
    exact Sum.inl_ne_inr hval
  have hmne1 : m ≠ 1 := by
    intro hm1
    subst m
    have hstep := P.step ⟨0, by omega⟩
    change N.TrueInternalAggregateCausalEdge
      (P.vertex ⟨0, by omega⟩) (P.vertex ⟨1, by omega⟩) at hstep
    rw [hstart, hend] at hstep
    exact N.aggregateCausalEdge_not_both_directions hstep hclose
  let R := N.relPathToTrueSRPath T P hinj hmpos hstart hend
  have hOdd : Odd m := R.odd_length
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hmEven : Even (m + 1) := by
    obtain ⟨k, hk⟩ := hOdd
    exact ⟨k + 1, by omega⟩
  let c : Fin (m + 1) → N.TrueInternalAggregateVertex α σ :=
    fun i => P.vertex ⟨i.1, by have := i.isLt; omega⟩
  have hcinj : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    have hidx : (⟨i.1, by omega⟩ : Fin (m + 1)) = ⟨j.1, by omega⟩ := by
      exact hinj (by simpa [c] using hij)
    exact congrArg Fin.val hidx
  have hcT : ∀ i, c i ∈ T := by
    intro i
    exact P.mem ⟨i.1, by have := i.isLt; omega⟩
  have hstartC : ∃ s' : AggregateActiveSpecies σ,
      c ⟨0, by omega⟩ = Sum.inl s' := ⟨s, by simpa [c] using hstart⟩
  have hcedge : ∀ i, N.TrueInternalAggregateCausalEdge (c i)
      (c (finRotate (m + 1) i)) := by
    intro i
    have hi := i.isLt
    by_cases hlt : i.1 < m
    · let j : Fin m := ⟨i.1, hlt⟩
      have hi1 : i.1 + 1 < m + 1 := by omega
      have hrot : finRotate (m + 1) i = ⟨i.1 + 1, by omega⟩ := by
        apply Fin.ext
        have h := congrArg Fin.val (finRotate_apply i)
        simpa [Fin.add_def, Nat.mod_eq_of_lt hi1] using h
      have hleft : i = Fin.castSucc j := Fin.ext rfl
      have hright : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
      have hleftV : P.vertex i = P.vertex (Fin.castSucc j) := congrArg P.vertex hleft
      have hrightV : P.vertex (finRotate (m + 1) i) = P.vertex j.succ :=
        congrArg P.vertex (hrot.trans hright)
      change N.TrueInternalAggregateCausalEdge (P.vertex i)
        (P.vertex (finRotate (m + 1) i))
      rw [hleftV, hrightV]
      exact P.step j
    · have hiM : i.1 = m := by omega
      have hlast : i = Fin.last m := Fin.ext hiM
      have hrot : finRotate (m + 1) (Fin.last m) = (⟨0, by omega⟩ : Fin (m + 1)) := by
        apply Fin.ext
        have h := congrArg Fin.val (finRotate_apply (Fin.last m))
        simpa [Fin.add_def] using h
      rw [hlast, hrot]
      change N.TrueInternalAggregateCausalEdge
        (P.vertex ⟨m, by omega⟩) (P.vertex ⟨0, by omega⟩)
      rw [hend, hstart]
      exact hclose
  obtain ⟨n, hn, C, _, hC, _⟩ :=
    N.trueSRCycle_of_simple_aggregate_cycle (by omega) hmEven c hcinj T hcT
      hstartC hcedge
  exact ⟨n, hn, C, hC⟩

/-- The sign-change certificate for a causal cycle is invariant under cycle rotation. -/
private theorem rotated_trueSRCycle_pair_iff_signChange (N : Network S)
    {σ : S → ℝ} {n : ℕ} (C : N.TrueSRCycle n)
    (hpair : ∀ i, C.isCPair i ↔
      σ (C.species i) * σ (C.species (finRotate n i)) < 0)
    (r : ℕ) (i : Fin n) :
    (C.rotate r).isCPair i ↔
      σ ((C.rotate r).species i) *
        σ ((C.rotate r).species (finRotate n i)) < 0 := by
  let j : Fin n := ⟨(i.1 + r) % n,
    Nat.mod_lt _ (by have := C.nontrivial; omega)⟩
  have hidx := C.rotateIndex_successor r i
  change C.isCPair j ↔ _
  rw [hpair j]
  change σ (C.species j) * σ (C.species (finRotate n j)) < 0 ↔ _
  rw [← hidx]
  rfl

private theorem trueSRCycle_even_of_signChange (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) (σ : S → ℝ)
    (hσ : ∀ i, σ (C.species i) ≠ 0)
    (hpair : ∀ i, C.isCPair i ↔
      σ (C.species i) * σ (C.species (finRotate n i)) < 0) : C.Even := by
  classical
  let a : Fin n → ℝ := fun i => σ (C.species i)
  haveI : NeZero n := ⟨by have := C.nontrivial; omega⟩
  have hne : ∀ i, a i ≠ 0 := hσ
  have hEven := cyclic_sign_changes_even a hne
  rw [TrueSRCycle.Even, TrueSRCycle.numCPairs]
  rw [show (Finset.univ.filter C.isCPair) =
      Finset.univ.filter (fun i => a i * a (finRotate n i) < 0) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
    exact hpair i]
  exact hEven

/-- At a reaction used with opposite causal signs at two species, reactant/product separation
identifies a c-pair exactly with a sign change of the species values. -/
private theorem class_flux_pair_iff_signChange (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} (ρ : N.TrueReaction)
    (r : N.R) (hr : ¬ N.IsFlowChannel r) (β : ℝ) (s t : S)
    (hbeta : ∀ u, N.trueInternalClassFlux α ρ u = β * N.reactionVector r u)
    (hpos : 0 < N.trueInternalClassFlux α ρ s * σ s)
    (hneg : N.trueInternalClassFlux α ρ t * σ t < 0) :
    (N.trueSREdgeOfReactionVectorNe r hr t
    (by
        intro hz
        rw [hbeta t, hz] at hneg
        simp at hneg)).endpoint =
      (N.trueSREdgeOfReactionVectorNe r hr s
        (by
          intro hz
          rw [hbeta s, hz] at hpos
          simp at hpos)).endpoint ↔ σ t * σ s < 0 := by
  have ht : N.reactionVector r t ≠ 0 := by
    intro hz
    rw [hbeta t, hz] at hneg
    simp at hneg
  have hs : N.reactionVector r s ≠ 0 := by
    intro hz
    rw [hbeta s, hz] at hpos
    simp at hpos
  have hprod := signProduct_causal_iff
    (by simpa [hbeta s, mul_assoc] using hpos)
    (by simpa [hbeta t, mul_assoc] using hneg)
  have hsame := N.trueSREdge_sameEndpoint_iff_direction_mul_pos r hr t s ht hs
  have hdt : N.reactionDirectionSign r t = -N.reactionVector r t := by
    simp [reactionDirectionSign, reactionVector_apply]
  have hds : N.reactionDirectionSign r s = -N.reactionVector r s := by
    simp [reactionDirectionSign, reactionVector_apply]
  rw [hdt, hds] at hsame
  have hvec :
      (0 < (-N.reactionVector r t) * (-N.reactionVector r s)) ↔
        0 < N.reactionVector r t * N.reactionVector r s := by
    constructor <;> intro h <;> nlinarith
  calc
    _ ↔ 0 < N.reactionVector r t * N.reactionVector r s := hsame.trans hvec
    _ ↔ σ t * σ s < 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hprod

private theorem finRotate_eq_succ_of_lt {n : ℕ} (i : Fin n)
    (hi : i.1 + 1 < n) : finRotate n i = ⟨i.1 + 1, hi⟩ := by
  apply Fin.ext
  have h := congrArg Fin.val (finRotate_apply i)
  simpa [Fin.add_def, Nat.mod_eq_of_lt hi] using h

private theorem finRotate_last_zero (k : ℕ) :
    finRotate (k + 1) (Fin.last k) = ⟨0, by omega⟩ := by
  apply Fin.ext
  have h := congrArg Fin.val (finRotate_apply (Fin.last k))
  simpa [Fin.add_def] using h

/-- **A non-neighbor cycle reaction has zero class flux at a cycle species.**
A nonzero class flux at that species yields a labeled SR edge joining the species
`C.species j` to the reaction `C.reaction t` (`exists_trueSREdge_of_nonzero_trueInternalClassFlux`);
when `t` is neither `j` nor `(j - 1) % n` the edge is not a cycle edge
(`containsEdge_iff_cycleNeighbour`), so it is a single-edge chord of the even cycle `C`, which
`no_single_edge_chord_of_trueSRCriterion` forbids. The flux therefore vanishes — in *either*
causal direction, since the SR edge carries no orientation.

Why this matters for the frontier:
* the **cycle-reaction part of `hrest`** for the degree-two endgame comes for free — at a cycle
  species every non-adjacent cycle class contributes `0 ≤ 0`, and only off-cycle source classes
  remain to be controlled (see
  `no_degree_two_aggregate_causal_cycle_of_offCycle_hrest`);
* it is the formal content of *"the one-edge test always lands on `leftEdge`"*: from an on-cycle
  species, a one-step causal edge can reach only its own left-edge partner (the right-edge
  partner opposes by `hcausal`, every other cycle reaction has zero flux), so the
  `exists_shortest_relPath_to_good` one-edge test can never produce a non-adjacent target —
  the branch-(a) closer of the case-B analysis has a **contradictory hypothesis** under `hSR`
  and is vacuous. -/
theorem nonAdjacent_cycleClassFlux_eq_zero (N : Network S)
    (hsep : N.ReactantProductSeparated) (hSR : N.TrueSRStrongCriterion)
    {n : ℕ} {α : N.fullyOpen.R → ℝ}
    (C : N.TrueSRCycle n) (hC : C.Even)
    (j t : Fin n) (hne : t.1 ≠ j.1) (hne' : (t.1 + 1) % n ≠ j.1) :
    N.trueInternalClassFlux α (C.reaction t) (C.species j) = 0 := by
  classical
  by_contra hz
  obtain ⟨e, hes, her⟩ :=
    N.exists_trueSREdge_of_nonzero_trueInternalClassFlux (C.reaction t) (C.species j) hz
  have huniq : ∀ f g : N.TrueSREdge, f.reaction = g.reaction → f.species = g.species →
      f.endpoint = g.endpoint :=
    fun f g hr hs => N.trueSREdge_endpoint_eq_of_same_class_and_species hsep f g hr hs
  have hnc : ¬ C.ContainsEdge e := by
    rw [N.containsEdge_iff_cycleNeighbour huniq C e j t hes her]
    intro h
    rcases h with h | h
    · exact hne (congrArg Fin.val h).symm
    · exact hne' h.symm
  exact no_single_edge_chord_of_trueSRCriterion hSR C hC huniq e j t hes her
    (fun u hu => hnc (Or.inl ⟨u, hu⟩)) (fun u hu => hnc (Or.inr ⟨u, hu⟩))

/-- **The degree-two endgame only needs `hrest` for off-cycle source classes.**
At a cycle species every non-adjacent *cycle* class contributes exactly zero
(`nonAdjacent_cycleClassFlux_eq_zero`), so those terms satisfy `hrest` for free; every
non-source class is already nonpositive because the source is closed under causal predecessors.

**Scope — this does not close the frontier configuration.** `hrestOff` is dischargeable only
for a cycle whose species carry **no external source edges**: no off-cycle source class with
strictly positive class flux at any of its species.  In the frontier branch of
`stronglyConcordant_fullyOpen_of_trueSRCriterion` the class returned by
`exists_positive_off_cycle_aggregate_class` violates `hrestOff` at the attachment species
`C.species (finRotate n i)` — witness `hρpos`/`hattachment`
(`0 < N.trueInternalClassFlux α ρ s.1 * σ s.1`, off-cycle by `hρnotCycle`, in `F` by `hρF`) —
so the hypothesis cannot be instantiated for the cycle `C` under construction.  Even with a
correctly scoped `hrest`, the chain around `C` then lands in Shinar--Feinberg §5.7.2
Possibility 3: the telescoping slack survives precisely on that positive term, and the
continuation is their §5.9 leaf-removal over the source block tree — the datum this
repository still lacks.  This lemma is that reduction, packaged for a future block-based
proof; it does not by itself settle any case of the frontier branch. -/
theorem no_degree_two_aggregate_causal_cycle_of_offCycle_hrest (N : Network S)
    (hsep : N.ReactantProductSeparated) (hSR : N.TrueSRStrongCriterion)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ}
    (C : N.TrueSRCycle n) (hC : C.Even) (hsc : C.SCycleNet)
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
    (hrestOff : ∀ i ρ, ρ ∈ F → (∀ j : Fin n, ρ ≠ C.reaction j) →
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) ≤ 0) :
    False := by
  classical
  refine N.no_degree_two_aggregate_causal_cycle hsep C hsc F β hrep hbeta hclass hsum
    hcausal hopp ?_
  intro i ρ hρF hρneR hρneL
  by_cases hex : ∃ j : Fin n, ρ = C.reaction j
  · obtain ⟨t, ht⟩ := hex
    -- the species index at this position is `finRotate n i`; `t` differs from it on both counts
    have hnei : t ≠ i := by
      intro heq
      apply hρneR
      rw [ht, heq]
    have hnei' : t ≠ finRotate n i := by
      intro heq
      apply hρneL
      rw [ht, heq]
    have hrotVal : ∀ a : Fin n, (finRotate n a).1 = (a.1 + 1) % n := by
      intro a
      have hn1 : 1 < n := by have := C.nontrivial; omega
      have h := congrArg Fin.val (finRotate_apply a)
      simpa [Fin.add_def, hn1] using h
    have hvt : t.1 ≠ (finRotate n i).1 := fun h => hnei' (Fin.ext h)
    have hvj : (t.1 + 1) % n ≠ (finRotate n i).1 := by
      intro h
      rw [← hrotVal t] at h
      apply hnei
      exact Equiv.injective (finRotate n) (Fin.ext h)
    rw [ht]
    rw [nonAdjacent_cycleClassFlux_eq_zero N hsep hSR C hC (finRotate n i) t hvt hvj, zero_mul]
  · exact hrestOff i ρ hρF (fun j hj => hex ⟨j, hj⟩)

/-- **The sharpened source inequality at an end-block separator
(Shinar--Feinberg §5.7.2, (33); §5.9, (40)).**

Take a directed cycle in an end species-block, with one cycle position `i₀` whose species
`s* = C.species (finRotate n i₀)` is the block's unique separating vertex.  At every *other*
cycle species the degree-two scope of `hrest` applies: the two cycle reactions account for the
species' whole block adjacency, so every remaining class of the source contributes
nonpositively.  At `s*` itself no such scope is assumed — the classes of `F` other than the two
cycle reactions (the attachment included) are exactly the source reactions the block does *not*
contain, and they are free to contribute with either sign.

The conclusion is equation (33) = (40): at the separator the source inequality, restricted to
those off-block classes, remains *strict*.  The derivation is the §5.7.2 telescope: the gain
inequalities at the other `n - 1` positions chain around the cycle, the s-cycle identity pins
their product (Remark 5.7 / condition (i), via `C.SCycleNet`), and
`cyclic_gain_reverse_at_of_rest` turns this into the reverse strict inequality at `i₀` — the two
in-block terms at `s*` sum to a strictly negative number.  Subtracting from the unscoped source
strictness `hsum i₀` leaves the external sum strictly positive.

**Scope — this is the correctly-scoped `hrest` frontier.**  The naive scope (all off-cycle
classes, attachment excluded) is self-refuting: the positive off-cycle class at the attachment
species *is* `hattachment`.  Here the attachment is absorbed into the positive external sum
instead of excluded from `hrest`, and the theorem concludes positively rather than by
contradiction.  Discharging the hypotheses for an end block needs the block decomposition
(`SrBlocks`): `hrest` at `i ≠ i₀` from degree-two adjacency of non-separating species plus the
Remark 5.6 nonpositivity of non-source terms, `hsum` from `sum_subset_pos_of_nonpos_outside`
restricted to the source, and `F \ {pair} = R₀∖REB` at `s*` from Def 5.9 degree-two at the
separator itself.  The §5.9 iteration then replaces the separator's inequality by this one and
removes the block (`source_inequalities_survive_leaf_SBlock`), iterating down the block tree to a
single block with no separating vertex — where the kernels `no_degree_two_causal_cycle`
(S-block) and `weighted_source_inequalities_infeasible_of_unit_graph` (R-block) finish. -/
theorem sharpened_source_inequality_at_cycle_separator (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ} [DecidableEq N.TrueReaction]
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
    (i₀ : Fin n)
    (hrest : ∀ i, i ≠ i₀ → ∀ ρ ∈ F,
      ρ ≠ C.reaction i → ρ ≠ C.reaction (finRotate n i) →
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i))) *
        σ (C.species (finRotate n i)) ≤ 0) :
    0 < ∑ ρ ∈ F \ {C.reaction i₀, C.reaction (finRotate n i₀)},
      (N.trueInternalClassFlux α ρ (C.species (finRotate n i₀))) *
        σ (C.species (finRotate n i₀)) := by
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
  have hLpos : ∀ i, 0 < (C.leftEdge i).netCoeff := fun i => hnetPos (C.leftEdge i)
  have hRpos : ∀ i, 0 < (C.rightEdge i).netCoeff := fun i => hnetPos (C.rightEdge i)
  have hbetaNe : ∀ i : Fin n, β i ≠ 0 := by
    intro i hz
    have h := hcausal i
    rw [hbeta i (C.species (finRotate n i)), hz, zero_mul, zero_mul] at h
    exact (lt_irrefl 0) h
  have ha : ∀ i, 0 < |β i| := fun i => abs_pos.mpr (hbetaNe i)
  -- the gain inequalities hold at every index except the separator position
  have hineq : ∀ i, i ≠ i₀ →
      (C.leftEdge (finRotate n i)).netCoeff * |β (finRotate n i)| <
        (C.rightEdge i).netCoeff * |β i| := by
    intro i hnei
    have hsigma : σ (C.species (finRotate n i)) ≠ 0 := by
      intro hz
      have h := hcausal i
      rw [hz, mul_zero] at h
      exact (lt_irrefl 0) h
    have hterm := N.trueInternalClassFlux_two_term_gain F (hreactionNe i)
      (hclass i) (hclass (finRotate n i)) (hrest i hnei) (hsum i) (hcausal i) (hopp i)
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
              (C.species (finRotate n i))| := by rw [hLnet i]; ring
      _ < |β i| * |N.reactionVector (C.rightEdge i).representative
            (C.species (finRotate n i))| := hweighted
      _ = (C.rightEdge i).netCoeff * |β i| := by rw [hRnet i]; ring
  -- the omitted position carries the reverse strict inequality
  have hrev := cyclic_gain_reverse_at_of_rest
    (fun i => (C.leftEdge i).netCoeff) (fun i => (C.rightEdge i).netCoeff)
    (fun i => |β i|) hLpos ha i₀ (hrotNe i₀) hineq hsc
  -- the two cycle terms at the separator sum to a strictly negative number
  have hsigma0 : σ (C.species (finRotate n i₀)) ≠ 0 := by
    intro hz
    have h := hcausal i₀
    rw [hz, mul_zero] at h
    exact (lt_irrefl 0) h
  have habsig : 0 < |σ (C.species (finRotate n i₀))| := abs_pos.mpr hsigma0
  have hcaEq :
      N.trueInternalClassFlux α (C.reaction i₀) (C.species (finRotate n i₀)) *
          σ (C.species (finRotate n i₀)) =
        |β i₀| * (C.rightEdge i₀).netCoeff *
          |σ (C.species (finRotate n i₀))| := by
    have habs : |N.trueInternalClassFlux α (C.reaction i₀)
          (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀))| =
        |β i₀| * (C.rightEdge i₀).netCoeff * |σ (C.species (finRotate n i₀))| := by
      rw [hbeta i₀ (C.species (finRotate n i₀)), abs_mul, abs_mul, ← hRnet i₀]
    rw [abs_of_pos (hcausal i₀)] at habs
    exact habs
  have hopEq :
      N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
          (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀)) =
        -(|β (finRotate n i₀)| * (C.leftEdge (finRotate n i₀)).netCoeff *
          |σ (C.species (finRotate n i₀))|) := by
    have habs : |N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
          (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀))| =
        |β (finRotate n i₀)| * (C.leftEdge (finRotate n i₀)).netCoeff *
          |σ (C.species (finRotate n i₀))| := by
      rw [hbeta (finRotate n i₀) (C.species (finRotate n i₀)), abs_mul, abs_mul,
        ← hLnet i₀]
    calc N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
            (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀))
        = -|N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
            (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀))| := by
          rw [abs_of_neg (hopp i₀)]
          ring
      _ = -(|β (finRotate n i₀)| * (C.leftEdge (finRotate n i₀)).netCoeff *
            |σ (C.species (finRotate n i₀))|) := by rw [habs]
  have hpairNeg :
      N.trueInternalClassFlux α (C.reaction i₀) (C.species (finRotate n i₀)) *
          σ (C.species (finRotate n i₀)) +
        N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
          (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀)) < 0 := by
    rw [hcaEq, hopEq]
    have hlt :
        |β i₀| * (C.rightEdge i₀).netCoeff * |σ (C.species (finRotate n i₀))| <
          |β (finRotate n i₀)| * (C.leftEdge (finRotate n i₀)).netCoeff *
            |σ (C.species (finRotate n i₀))| := by
      have h1 := mul_lt_mul_of_pos_right hrev habsig
      have e1 : (C.rightEdge i₀).netCoeff * |β i₀| *
            |σ (C.species (finRotate n i₀))| =
          |β i₀| * (C.rightEdge i₀).netCoeff * |σ (C.species (finRotate n i₀))| := by
        ring
      have e2 : (C.leftEdge (finRotate n i₀)).netCoeff * |β (finRotate n i₀)| *
            |σ (C.species (finRotate n i₀))| =
          |β (finRotate n i₀)| * (C.leftEdge (finRotate n i₀)).netCoeff *
            |σ (C.species (finRotate n i₀))| := by
        ring
      linarith
    linarith
  -- subtracting the negative in-block pair from the unscoped strictness leaves the
  -- off-block sum strictly positive
  have hsub : ({C.reaction i₀, C.reaction (finRotate n i₀)} : Finset N.TrueReaction) ⊆ F := by
    intro ρ hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with hρ | hρ <;> subst hρ
    · exact hclass i₀
    · exact hclass (finRotate n i₀)
  have hkey := hsum i₀
  rw [← Finset.sum_sdiff hsub] at hkey
  have hpairEq :
      (∑ ρ ∈ ({C.reaction i₀, C.reaction (finRotate n i₀)} : Finset N.TrueReaction),
        N.trueInternalClassFlux α ρ (C.species (finRotate n i₀)) *
          σ (C.species (finRotate n i₀))) =
        N.trueInternalClassFlux α (C.reaction i₀) (C.species (finRotate n i₀)) *
            σ (C.species (finRotate n i₀)) +
          N.trueInternalClassFlux α (C.reaction (finRotate n i₀))
            (C.species (finRotate n i₀)) * σ (C.species (finRotate n i₀)) := by
    rw [Finset.sum_pair (hreactionNe i₀)]
  rw [hpairEq] at hkey
  linarith

/-- A chord from a cycle species to a nonadjacent reaction, when its reaction is causal at the
start and opposing at the other end of the arc, closes an even cycle sharing an S-to-R path with
the original. This is the concrete `hSR.2` obstruction for an extra class that lies on the cycle. -/
private theorem no_nonneighbor_chord (N : Network S)
    (hsep : N.ReactantProductSeparated) (hSR : N.TrueSRStrongCriterion)
    {n : ℕ} {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} (C : N.TrueSRCycle n)
    (i0 : Fin n) (hi0 : i0.1 = 0)
    (hσ : ∀ i, σ (C.species i) ≠ 0)
    (hpair : ∀ i, C.isCPair i ↔
      σ (C.species i) * σ (C.species (finRotate n i)) < 0)
    (k : Fin n) (e : N.TrueSREdge)
    (hes : e.species = C.species i0) (her : e.reaction = C.reaction k)
    (hk0 : k ≠ i0) (hklast : k ≠ (⟨n - 1, by have := C.nontrivial; omega⟩ : Fin n))
    (β : ℝ)
    (hbeta : ∀ u, N.trueInternalClassFlux α (C.reaction k) u =
      β * N.reactionVector (C.rightEdge k).representative u)
    (hpos : 0 < N.trueInternalClassFlux α (C.reaction k) (C.species i0) * σ (C.species i0))
    (hneg : N.trueInternalClassFlux α (C.reaction k) (C.species k) * σ (C.species k) < 0) :
    False := by
  classical
  have hidx0 : i0 = ⟨0, by have := C.nontrivial; omega⟩ := Fin.ext hi0
  have hkpos : 0 < k.1 := by
    by_contra h
    have hkval : k.1 = 0 := by omega
    exact hk0 (Fin.ext (by rw [hi0]; exact hkval))
  have hkn : k.1 < n := k.isLt
  let r := (C.rightEdge k).representative
  have hr : ¬ N.IsFlowChannel r := by
    have hi : TrueReaction.Internal N (N.trueReaction r) := by
      rw [(C.rightEdge k).representative_class]
      exact (C.rightEdge k).internal
    change ¬ N.IsFlowChannel r at hi
    exact hi
  have hfluxS : N.trueInternalClassFlux α (C.reaction k) (C.species i0) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have hfluxT : N.trueInternalClassFlux α (C.reaction k) (C.species k) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hneg
    exact (lt_irrefl 0) hneg
  have hrvecS : N.reactionVector r (C.species i0) ≠ 0 := by
    intro hz
    apply hfluxS
    rw [hbeta, hz]
    simp
  have hrvecT : N.reactionVector r (C.species k) ≠ 0 := by
    intro hz
    apply hfluxT
    rw [hbeta, hz]
    simp
  let es := N.trueSREdgeOfReactionVectorNe r hr (C.species i0) hrvecS
  let et := N.trueSREdgeOfReactionVectorNe r hr (C.species k) hrvecT
  have hesS : es.species = C.species i0 := by simp [es]
  have hetS : et.species = C.species k := by simp [et]
  have hesR : es.reaction = C.reaction k := by
    rw [Network.trueSREdgeOfReactionVectorNe_reaction]
    exact (C.rightEdge k).representative_class.trans (C.right_reaction k)
  have hetR : et.reaction = C.reaction k := by
    rw [Network.trueSREdgeOfReactionVectorNe_reaction]
    exact (C.rightEdge k).representative_class.trans (C.right_reaction k)
  have hEndS : e.endpoint = es.endpoint :=
    N.trueSREdge_endpoint_eq_of_same_class_and_species hsep e es
      (her.trans hesR.symm) (hes.trans hesS.symm)
  have hEndT : (C.leftEdge k).endpoint = et.endpoint :=
    N.trueSREdge_endpoint_eq_of_same_class_and_species hsep (C.leftEdge k) et
      ((C.left_reaction k).trans hetR.symm) (by rw [C.left_species k, hetS])
  have hpairChord : et.endpoint = es.endpoint ↔
      σ (C.species k) * σ (C.species i0) < 0 := by
    have hpos' : 0 < N.trueInternalClassFlux α (C.reaction k)
        (C.species i0) * σ (C.species i0) := hpos
    exact N.class_flux_pair_iff_signChange hsep (C.reaction k) r hr β
      (C.species i0) (C.species k) hbeta hpos' hneg
  have hes0 : e.species = C.species (⟨0, by have := C.nontrivial; omega⟩ : Fin n) := by
    simpa [hidx0] using hes
  let D := C.closeInitialArcWithChord k.1 hkn hkpos e hes0 her
  have hDpair : ∀ j, D.isCPair j ↔
      σ (D.species j) * σ (D.species (finRotate (k.1 + 1) j)) < 0 := by
    intro j
    by_cases hj : j.1 < k.1
    · let idx : Fin n := ⟨j.1, by omega⟩
      have hidxlt : idx.1 + 1 < n := by change j.1 + 1 < n; omega
      have hidxSucc : finRotate n idx = ⟨j.1 + 1, hidxlt⟩ :=
        finRotate_eq_succ_of_lt idx hidxlt
      have hjSucc : finRotate (k.1 + 1) j = ⟨j.1 + 1, by omega⟩ :=
        finRotate_eq_succ_of_lt j (by omega)
      have hfields : D.isCPair j ↔ C.isCPair idx := by
        simp [TrueSRCycle.isCPair, D, idx, hj,
          Network.TrueSRCycle.closeInitialArcWithChord_leftEdge,
          Network.TrueSRCycle.closeInitialArcWithChord_rightEdge]
      have hspecies : D.species j = C.species idx := by
        simp [D, idx, Network.TrueSRCycle.closeInitialArcWithChord_species]
      have hnext : D.species (finRotate (k.1 + 1) j) =
          C.species (finRotate n idx) := by
        rw [hjSucc, hidxSucc]
        simp [D, idx, Network.TrueSRCycle.closeInitialArcWithChord_species]
      rw [hfields, hpair idx, hspecies, hnext]
    · have hjlast : j = Fin.last k.1 := by
        apply Fin.ext
        change j.1 = k.1
        have := j.isLt
        omega
      have hspeciesLast : D.species j = C.species k := by
        rw [hjlast]
        simp [D, Network.TrueSRCycle.closeInitialArcWithChord_species]
      have hnextLast : D.species (finRotate (k.1 + 1) j) = C.species i0 := by
        rw [hjlast, finRotate_last_zero]
        simp [D, Network.TrueSRCycle.closeInitialArcWithChord_species, hidx0]
      have hpairLast : D.isCPair j ↔ et.endpoint = es.endpoint := by
        rw [hjlast, TrueSRCycle.isCPair]
        simp only [D, Network.TrueSRCycle.closeInitialArcWithChord_leftEdge,
          Network.TrueSRCycle.closeInitialArcWithChord_rightEdge]
        simpa [hEndT, hEndS]
      rw [hpairLast, hpairChord, hspeciesLast, hnextLast]
  have hDσ : ∀ j, σ (D.species j) ≠ 0 := by
    intro j
    let idx : Fin n := ⟨j.1, by have := j.isLt; omega⟩
    have hsp : D.species j = C.species idx := by
      simp [D, idx, Network.TrueSRCycle.closeInitialArcWithChord_species]
    rw [hsp]
    exact hσ idx
  have hCEven := N.trueSRCycle_even_of_signChange C σ hσ hpair
  have hDEven := N.trueSRCycle_even_of_signChange D σ hDσ hDpair
  have hnot : ¬ C.ContainsEdge e := by
    intro hcontains
    rcases hcontains with ⟨j, hinc⟩ | ⟨j, hinc⟩
    · have hreaction : C.reaction j = C.reaction k := by
        calc
          C.reaction j = (C.leftEdge j).reaction := (C.left_reaction j).symm
          _ = e.reaction := hinc.2.1.symm
          _ = C.reaction k := her
      have hidx : j = k := C.reaction_injective hreaction
      have hspecies : C.species i0 = C.species j := by
        calc
          C.species i0 = e.species := hes.symm
          _ = (C.leftEdge j).species := hinc.1
          _ = C.species j := C.left_species j
      have hzero : i0 = j := C.species_injective hspecies
      exact hk0 (hidx.symm.trans hzero.symm)
    · have hreaction : C.reaction j = C.reaction k := by
        calc
          C.reaction j = (C.rightEdge j).reaction := (C.right_reaction j).symm
          _ = e.reaction := hinc.2.1.symm
          _ = C.reaction k := her
      have hidx : j = k := C.reaction_injective hreaction
      have hspecies : i0 = finRotate n k := by
        have hsp0 : e.species = C.species i0 := hes
        have hsp1 := hinc.1
        have hnext : finRotate n k =
            (⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := by
          apply Fin.ext
          have h := congrArg Fin.val (finRotate_apply k)
          simpa [Fin.add_def] using h
        rw [hidx, C.right_species k] at hsp1
        rw [← hnext] at hsp1
        exact C.species_injective (hsp0.symm.trans hsp1)
      have hkval : k.1 + 1 < n := by
        have hklastVal : k.1 ≠ n - 1 := by
          intro hval
          apply hklast
          apply Fin.ext
          exact hval
        have hn := C.nontrivial
        omega
      have hrotVal : (finRotate n k).1 = k.1 + 1 := by
        have h := congrArg Fin.val (finRotate_apply k)
        simpa [Fin.add_def, Nat.mod_eq_of_lt hkval] using h
      have hzero := congrArg Fin.val hspecies
      rw [hrotVal] at hzero
      omega
  exact TrueSRCycle.no_close_arc_chord_of_trueSRCriterion N hSR C hCEven k.1 hkn hkpos e hes0 her hnot hDEven

/-! A clean species-to-reaction chord across the cycle's right edge is forbidden.  This is the
path form of `no_nonneighbor_chord`: the endpoints are a cycle species and its predecessor
reaction, while the chord itself may have any length. -/
private theorem no_clean_predecessor_chord_of_trueSRCriterion (N : Network S)
    (hSR : N.TrueSRStrongCriterion) {n L : ℕ}
    (C : N.TrueSRCycle n) (hCeven : C.Even) (i : Fin n)
    (P : N.TrueSRPath L) (hchord : C.IsChord P)
    (hclean : ∀ p : Fin (L + 1), p.1 ≠ 0 → p.1 ≠ L →
      ¬ C.HasVertex (P.vertex p))
    (hstart : P.vertex 0 = Sum.inl (C.species (finRotate n i)))
    (hend : P.vertex (Fin.last L) =
      Sum.inr ⟨C.reaction i, C.reaction_internal i⟩)
    (hlarge : 2 ≤ L) : False := by
  classical
  obtain ⟨k, hn⟩ : ∃ k : ℕ, n = k + 2 := by
    refine ⟨n - 2, ?_⟩
    have := C.nontrivial
    omega
  subst n
  let startIdx : Fin (k + 2) := finRotate (k + 2) i
  let zeroIdx : Fin (k + 2) := ⟨0, by omega⟩
  let lastIdx : Fin (k + 2) := Fin.last (k + 1)
  let rotIdx (a : Fin (k + 2)) : Fin (k + 2) := a + startIdx
  have hstartIdx : startIdx = i + 1 := finRotate_apply i
  have hlast : lastIdx = -1 := by
    apply Fin.ext
    have hlt : k + 1 < k + 2 := by omega
    have hlt1 : 1 < k + 2 := by omega
    simp [lastIdx, Fin.neg_def]
  have hrotlast : rotIdx lastIdx = i := by
    dsimp [rotIdx]
    calc
      lastIdx + startIdx = -1 + (i + 1) := by rw [hlast, hstartIdx]
      _ = i := by abel
  have hrotzero : rotIdx zeroIdx = startIdx := by
    dsimp [rotIdx, zeroIdx]
    exact zero_add startIdx
  let Crot : N.TrueSRCycle (k + 2) := C.rotate startIdx.1
  have hrotSpecies (a : Fin (k + 2)) : Crot.species a = C.species (rotIdx a) := by
    simp [Crot, rotIdx, Fin.add_def]
  have hrotReaction (a : Fin (k + 2)) : Crot.reaction a = C.reaction (rotIdx a) := by
    simp [Crot, rotIdx, Fin.add_def]
  have hrotLeft (a : Fin (k + 2)) : Crot.leftEdge a = C.leftEdge (rotIdx a) := by
    simp [Crot, rotIdx, Fin.add_def]
  have hrotRight (a : Fin (k + 2)) : Crot.rightEdge a = C.rightEdge (rotIdx a) := by
    simp [Crot, rotIdx, Fin.add_def]
  have hrotSurj (b : Fin (k + 2)) : ∃ a, rotIdx a = b := by
    refine ⟨b - startIdx, ?_⟩
    dsimp [rotIdx]
    exact sub_add_cancel b startIdx
  have hspeciesIff (s : S) : Crot.HasSpecies s ↔ C.HasSpecies s := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨rotIdx a, (hrotSpecies a).trans ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hrotSurj b
      exact ⟨a, by rw [hrotSpecies, ha, hb]⟩
  have hreactionsIff (ρ : N.TrueReaction) : Crot.HasReaction ρ ↔ C.HasReaction ρ := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨rotIdx a, (hrotReaction a).trans ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hrotSurj b
      exact ⟨a, by rw [hrotReaction, ha, hb]⟩
  have hverticesIff (v : N.TrueSRVertex) : Crot.HasVertex v ↔ C.HasVertex v := by
    cases v with
    | inl s => exact hspeciesIff s
    | inr ρ => exact hreactionsIff ρ.1
  have hchordRot : Crot.IsChord P := by
    rcases hchord with ⟨hs, hρ, hleft, hright⟩
    refine ⟨(hspeciesIff _).2 hs, (hreactionsIff _).2 hρ, ?_, ?_⟩
    · intro p a hsame
      apply hleft p (rotIdx a)
      simpa [hrotLeft a] using hsame
    · intro p a hsame
      apply hright p (rotIdx a)
      simpa [hrotRight a] using hsame
  have hcleanRot : ∀ p : Fin (L + 1), p.1 ≠ 0 → p.1 ≠ L →
      ¬ Crot.HasVertex (P.vertex p) := by
    intro p hp0 hpL hon
    exact hclean p hp0 hpL ((hverticesIff _).mp hon)
  have hCrotEven : Crot.Even := C.rotate_even startIdx.1 hCeven
  have hCrotStart : Crot.species zeroIdx = C.species (finRotate (k + 2) i) := by
    rw [hrotSpecies, hrotzero]
  have hPstart : P.vertex 0 = Sum.inl (Crot.species zeroIdx) := by
    rw [hstart, hCrotStart]
  have hCrotEnd : Crot.reaction lastIdx = C.reaction i := by
    rw [hrotReaction, hrotlast]
  have hPend : P.vertex (Fin.last L) =
      Sum.inr ⟨Crot.reaction lastIdx, Crot.reaction_internal lastIdx⟩ := by
    calc
      P.vertex (Fin.last L) = Sum.inr ⟨C.reaction i, C.reaction_internal i⟩ := hend
      _ = Sum.inr ⟨Crot.reaction lastIdx, Crot.reaction_internal lastIdx⟩ := by
        apply congrArg Sum.inr
        apply Subtype.ext
        exact hCrotEnd.symm
  have hPstartBase : P.startSpecies = Crot.species zeroIdx := by
    have hz := P.vertex_zero
    exact Sum.inl.inj (hz.symm.trans hPstart)
  have hPendBase : P.endReaction.1 = Crot.reaction lastIdx := by
    have hz := P.vertex_last
    have heq := Sum.inr.inj (hz.symm.trans hPend)
    exact congrArg Subtype.val heq
  exact N.no_arc_chord_of_trueSRCriterion hSR Crot hCrotEven P hchordRot
    hcleanRot hPstartBase hPendBase hlarge

/-- **Minimal escape from an off-cycle vertex.**  If some vertex of `T` sits on the cycle and
`u` does not, then among the paths leaving `u` for the cycle there is one whose every vertex
but the last misses the cycle: take a shortest such path, and cutting it at an earlier
cycle vertex would give a shorter one. -/
private theorem exists_minimal_escape (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (OnC : N.TrueSRVertex → Prop)
    (u v₀ : {x : N.TrueInternalAggregateVertex α σ // x ∈ T})
    (hu : ¬ OnC (N.aggregateVertexToTrueSRVertex u.1))
    (hv₀ : OnC (N.aggregateVertexToTrueSRVertex v₀.1))
    (W₀ : (CRNT.relationGraphOn
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk u v₀)
    (hW₀ : W₀.IsPath) :
    ∃ (v : {x : N.TrueInternalAggregateVertex α σ // x ∈ T})
      (W : (CRNT.relationGraphOn
        (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk u v),
      OnC (N.aggregateVertexToTrueSRVertex v.1) ∧ W.IsPath ∧
        ∀ i, i < W.length →
          ¬ OnC (N.aggregateVertexToTrueSRVertex (W.getVert i).1) := by
  classical
  suffices H : ∀ k : ℕ, ∀ (w : {x : N.TrueInternalAggregateVertex α σ // x ∈ T})
      (W : (CRNT.relationGraphOn
        (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk u w),
      W.length = k → OnC (N.aggregateVertexToTrueSRVertex w.1) → W.IsPath →
      ∃ (v : {x : N.TrueInternalAggregateVertex α σ // x ∈ T})
        (W' : (CRNT.relationGraphOn
          (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T).Walk u v),
        OnC (N.aggregateVertexToTrueSRVertex v.1) ∧ W'.IsPath ∧
          ∀ i, i < W'.length →
            ¬ OnC (N.aggregateVertexToTrueSRVertex (W'.getVert i).1) by
    exact H W₀.length v₀ W₀ rfl hv₀ hW₀
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w W hk hw hWp
    by_cases hclean : ∀ i, i < W.length →
        ¬ OnC (N.aggregateVertexToTrueSRVertex (W.getVert i).1)
    · exact ⟨w, W, hw, hWp, hclean⟩
    · push_neg at hclean
      obtain ⟨i, hi, hOn⟩ := hclean
      have hmem : W.getVert i ∈ W.support := W.getVert_mem_support i
      have hne : W.getVert i ≠ w := by
        intro heq
        have heq' : W.getVert i = W.getVert W.length := by rw [heq, W.getVert_length]
        have := hWp.getVert_injOn (Set.mem_setOf.mpr (le_of_lt hi))
          (Set.mem_setOf.mpr (le_refl W.length)) heq'
        omega
      have hsplit : (W.takeUntil (W.getVert i) hmem).length
          + (W.dropUntil (W.getVert i) hmem).length = W.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hdrop : 0 < (W.dropUntil (W.getVert i) hmem).length :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mp
          ((W.dropUntil (W.getVert i) hmem).not_nil_of_ne hne)
      exact ih (W.takeUntil (W.getVert i) hmem).length (by omega) (W.getVert i)
        (W.takeUntil (W.getVert i) hmem) rfl hOn (hWp.takeUntil hmem)


/-- **`relationGraphOn` forgets the orientation of a step, and `CRNT.relPathOfWalk`'s `hdir`
hypothesis is therefore not derivable.**

`relationGraphOn E T` has `Adj u v := u.1 ≠ v.1 ∧ (E u.1 v.1 ∨ E v.1 u.1)`: the adjacency of a
walk's step says that *some* orientation of that step is an `E`-edge, never which.  The
`hdir` premise of `CRNT.relPathOfWalk` demands the forward orientation at every step, and the
statement below shows that for a one-step walk these two demands are outright incompatible as
soon as `¬ E a b` holds at the endpoints — which is exactly the situation of an escape walk in
`relationGraphOn` whose steps' flux signs are not known.

So no consumer may obtain a directed `CRNT.RelPath` by lifting a walk produced by
`exists_minimal_escape`; a directed path has to be *built* with `CRNT.exists_minimal_relPath` or
`CRNT.exists_shortest_relPath_to_good`, which produce one directly. -/
private theorem relPathOfWalk_hdir_not_derivable {V : Type} {E : V → V → Prop}
    {T : Finset V} {a b : {v // v ∈ T}} (W : (CRNT.relationGraphOn E T).Walk a b)
    (hlen : W.length = 1) (hnodir : ¬ E a.1 b.1) :
    ¬ (∀ i : Fin W.length, E (W.getVert i.1).1 (W.getVert i.1.succ).1) := by
  rintro h
  have h0 := h ⟨0, by omega⟩
  rw [W.getVert_zero] at h0
  have h1 : (Nat.succ 0) = W.length := by omega
  rw [h1, W.getVert_length] at h0
  exact hnodir h0

/-- **A minimal directed path from an on-cycle species to an on-cycle reaction class.**

This is the object the residue's *second* escape needs, and it is built directly as a
`CRNT.RelPath` by `CRNT.exists_shortest_relPath_to_good` — no `Walk` is involved, so the
orientation obstruction of `relPathOfWalk_hdir_not_derivable` does not arise and the path is
injective for free.

The path runs from the on-cycle species `s` along the attachment edge `q → s` and then on to the
on-cycle class `qC`.  Its every vertex before the last is **not an on-cycle reaction** — which is
exactly the interior condition of `no_reaction_interior_path_of_neighbourFree_of_trueSRCriterion`.
Interior *species* vertices are unconstrained, and that is the whole point: the second escape's
minimality clause (`exists_minimal_escape` run with "is an on-cycle reaction") says nothing about
them either. -/
private theorem exists_minimal_relPath_species_to_reaction (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ} (C : N.TrueSRCycle n)
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hsource : ∀ a b : N.TrueInternalAggregateVertex α σ,
      N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (hscc : ∀ a b : N.TrueInternalAggregateVertex α σ, a ∈ T → b ∈ T →
      Relation.ReflTransGen (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) a b)
    {s : AggregateActiveSpecies σ} (hsT : Sum.inl s ∈ T) (hsC : C.HasSpecies s.1)
    {q qC : N.ActiveAggregateTrueReaction α σ}
    (hqT : Sum.inr q ∈ T) (hqCT : Sum.inr qC ∈ T) (hqCOn : C.HasReaction qC.1)
    (hatt : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s)) :
    ∃ (k : ℕ) (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T k),
      0 < k ∧ Function.Injective P.vertex ∧ P.vertex ⟨0, by omega⟩ = Sum.inl s ∧
      (∃ (ρ : N.ActiveAggregateTrueReaction α σ), C.HasReaction ρ.1 ∧
        P.vertex ⟨k, by omega⟩ = Sum.inr ρ) ∧
      (∀ i : Fin (k + 1), i.1 ≠ k →
        ¬ ∃ (ρ : N.ActiveAggregateTrueReaction α σ),
          P.vertex i = Sum.inr ρ ∧ C.HasReaction ρ.1) := by
  classical
  have hreach : Relation.ReflTransGen
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ))
      (Sum.inl s) (Sum.inr qC) :=
    (hscc (Sum.inl s) _ hsT hqT).trans (hscc (Sum.inr q) _ hqT hqCT)
  obtain ⟨k, P, hPstart, hPgood, hinj, hPlate, _hmin⟩ :=
    CRNT.exists_shortest_relPath_to_good
      (fun x : N.TrueInternalAggregateVertex α σ =>
        ∃ (ρ : N.ActiveAggregateTrueReaction α σ), x = Sum.inr ρ ∧ C.HasReaction ρ.1)
      hsource hqCT hreach ⟨qC, rfl, hqCOn⟩
  obtain ⟨ρ, hPend, hρC⟩ := hPgood
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h
    · exfalso
      have hidx : (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by omega)
      have heq := congrArg P.vertex hidx
      rw [hPstart, hPend] at heq
      exact Sum.inl_ne_inr heq
    · exact h
  exact ⟨k, P, hkpos, hinj, hPstart, ⟨ρ, hρC, hPend⟩, hPlate⟩

/-- **Entering the cycle at a reaction class from an on-cycle *species* rides `C`'s own left
edge.**  This is the sharp obstruction to the second-escape route.

Suppose the off-cycle region is joined to the cycle and the final step of a causal path lands on
the on-cycle class `ρ = C.reaction t` from the on-cycle species `C.species j`.  The step is a
*negative* class flux at `C.species j`, and `hopp`/`hcausal` pin the flux of a cycle class at a
cycle species: negative at `C.species t`, positive at `C.species (t + 1)`, and — under `¬hnc` —
zero everywhere else.  Hence `j = t`, and the edge *is* `C.leftEdge t`.

Consequently the last edge of the second escape can never be neighbour-free when the escape enters
the cycle from a cycle species, and `no_reaction_interior_path_of_neighbourFree_of_trueSRCriterion`
(`hnb`) — equivalently `hRlate` for `no_clean_directed_species_reaction_ear_of_trueSRCriterion` —
cannot be discharged in that case: such a path is *consistent*, not contradictory.  What the route
needs is an off-cycle species `u` with `trueInternalClassFlux α (C.reaction t) u * σ u < 0`, so
that the escape enters the cycle at a reaction from outside.  Nothing in scope produces that. -/
private theorem cycleEntry_from_cycleSpecies_is_leftEdge (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ} (C : N.TrueSRCycle n)
    (hnc : ∀ (a b : Fin n), a.1 ≠ b.1 → b.1 ≠ (a.1 + 1) % n →
      N.trueInternalClassFlux α (C.reaction a) (C.species b) * σ (C.species b) = 0)
    (hcausal : ∀ i : Fin n,
      0 < N.trueInternalClassFlux α (C.reaction i) (C.species (finRotate n i)) *
        σ (C.species (finRotate n i)))
    {ρ : N.ActiveAggregateTrueReaction α σ} (hρC : C.HasReaction ρ.1)
    (u : AggregateActiveSpecies σ)
    (hstep : N.TrueInternalAggregateCausalEdge (Sum.inl u) (Sum.inr ρ))
    (huC : C.HasSpecies u.1) :
    ∃ (t : Fin n), u.1 = C.species t ∧ ρ.1 = C.reaction t := by
  obtain ⟨a, ha⟩ := hρC
  obtain ⟨b, hb⟩ := huC
  have hneg : N.trueInternalClassFlux α ρ.1 u.1 * σ u.1 < 0 := hstep
  have hne : N.trueInternalClassFlux α ρ.1 u.1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hneg
    exact (lt_irrefl 0) hneg
  have hprod : N.trueInternalClassFlux α ρ.1 u.1 * σ u.1 ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact hne h1
    · exact absurd h2 u.2
  have hprod' : N.trueInternalClassFlux α (C.reaction a) (C.species b) *
      σ (C.species b) ≠ 0 := by
    rw [← ha, ← hb] at hprod
    exact hprod
  have hneg' : N.trueInternalClassFlux α (C.reaction a) (C.species b) *
      σ (C.species b) < 0 := by
    rw [← ha, ← hb] at hneg
    exact hneg
  have hne1 : a.1 = b.1 ∨ b.1 = (a.1 + 1) % n := by
    by_contra hcon
    push_neg at hcon
    exact absurd (hnc a b hcon.1 hcon.2) hprod'
  rcases hne1 with heq | hb1
  · have hba : a = b := Fin.ext heq
    exact ⟨b, hb.symm, ha.symm.trans (congrArg C.reaction hba)⟩
  · exfalso
    let t : Fin n := ⟨(a.1 + 1) % n,
      Nat.mod_lt _ (by have := C.nontrivial; omega)⟩
    have hbt : b = t := Fin.ext hb1
    have hfr : (finRotate n a : Fin n) = t := by
      simp [t, finRotate_apply, Fin.add_def]
    have hpos := hcausal a
    rw [hfr] at hpos
    rw [hbt] at hneg'
    linarith


/-- **The directed chord into an off-cycle reaction class.**

Take a shortest *directed* causal path from a distinguished (`Good`, i.e. on-cycle) vertex to
the off-cycle class `q`, and extend it by the attachment edge `q → s`.  By
`exists_minimal_relPath` the path is injective and meets `Good` only at its start, so the
extension is injective too (the new vertex `Sum.inl s` is `Good`, hence not already on the
path) and its interior misses `Good` entirely.

Running the path *into* `q` rather than out of it is what makes the orientation work out: `q`
then has one incoming and one outgoing chord edge, so its two SR edges c-pair exactly when `σ`
changes sign, which is what `trueSRCycle_even_of_signChange` consumes.

The second alternative is the degenerate one: the shortest path may already start at `s`, in
which case the extension closes a loop rather than forming a chord. -/
private theorem exists_directed_chord (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    (hsource : ∀ a b : N.TrueInternalAggregateVertex α σ,
      N.TrueInternalAggregateCausalEdge a b → b ∈ T → a ∈ T)
    (Good : N.TrueInternalAggregateVertex α σ → Prop)
    {q : N.ActiveAggregateTrueReaction α σ} {s : AggregateActiveSpecies σ}
    (hqT : Sum.inr q ∈ T) (hsT : Sum.inl s ∈ T)
    (hqOff : ¬ Good (Sum.inr q)) (hsOn : Good (Sum.inl s))
    (hatt : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s))
    {a₀ : N.TrueInternalAggregateVertex α σ} (ha₀ : Good a₀)
    (hreach : Relation.ReflTransGen
      (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) a₀ (Sum.inr q)) :
    (∃ (m : ℕ) (P : CRNT.RelPath
        (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m),
      2 ≤ m ∧ Function.Injective P.vertex ∧ Good (P.vertex ⟨0, by omega⟩) ∧
        P.vertex ⟨m, by omega⟩ = Sum.inl s ∧
        (∃ i : Fin (m + 1), i.1 + 1 = m ∧ P.vertex i = Sum.inr q) ∧
        (∀ i : Fin (m + 1), i.1 ≠ 0 → i.1 ≠ m → ¬ Good (P.vertex i)) ∧
        (∀ (l : ℕ) (R : CRNT.RelPath
          (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T l),
          Good (R.vertex ⟨0, by omega⟩) → R.vertex ⟨l, by omega⟩ = Sum.inr q → m - 1 ≤ l))
    ∨ (∃ (m : ℕ) (Q : CRNT.RelPath
        (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m),
      Function.Injective Q.vertex ∧
      Q.vertex ⟨0, by omega⟩ = Sum.inl s ∧ Q.vertex ⟨m, by omega⟩ = Sum.inr q ∧
        (∀ i : Fin (m + 1), i.1 ≠ 0 → ¬ Good (Q.vertex i)) ∧
        (∀ (l : ℕ) (R : CRNT.RelPath
          (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T l),
          Good (R.vertex ⟨0, by omega⟩) → R.vertex ⟨l, by omega⟩ = Sum.inr q → m ≤ l)) := by
  classical
  obtain ⟨m, Q, hg0, hqm, hinj, hlate, hshortest⟩ :=
    CRNT.exists_shortest_relPath Good hsource hqT ha₀ hreach
  by_cases hstart : Q.vertex ⟨0, by omega⟩ = Sum.inl s
  · exact Or.inr ⟨m, Q, hinj, hstart, hqm, hlate, hshortest⟩
  · have hnew : ∀ i, Q.vertex i ≠ Sum.inl s := by
      intro i hi
      by_cases hi0 : i.1 = 0
      · refine hstart ?_
        rw [show (⟨0, by omega⟩ : Fin (m + 1)) = i from
          Fin.ext (by show (0 : ℕ) = i.1; omega)]
        exact hi
      · exact hlate i hi0 (by rw [hi]; exact hsOn)
    have hstep : N.TrueInternalAggregateCausalEdge (Q.vertex ⟨m, by omega⟩) (Sum.inl s) := by
      rw [hqm]; exact hatt
    have hmpos : 0 < m := by
      by_contra hmpos
      have hm0 : m = 0 := by omega
      subst m
      have hidx : (⟨0, by omega⟩ : Fin (0 + 1)) = ⟨0, by omega⟩ := rfl
      have hqeq : Q.vertex ⟨0, by omega⟩ = Sum.inr q := by
        rw [hidx]
        exact hqm
      exact hqOff (by rw [← hqeq]; exact hg0)
    refine Or.inl ⟨m + 1, Q.concat (Sum.inl s) hsT hstep, by omega,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Q.concat_injective (Sum.inl s) hsT hstep hinj hnew
    · rw [Q.concat_vertex_le (Sum.inl s) hsT hstep ⟨0, by omega⟩
        (show ((⟨0, by omega⟩ : Fin (m + 1 + 1))).1 ≤ m by show (0 : ℕ) ≤ m; omega)]
      exact hg0
    · exact Q.concat_vertex_last (Sum.inl s) hsT hstep
    · refine ⟨Fin.castSucc (Fin.last m), by simp, ?_⟩
      exact (Q.concat_vertex_le (Sum.inl s) hsT hstep
        (Fin.castSucc (Fin.last m)) (by simp)).trans hqm
    · intro i hi0 him
      have hilt := i.isLt
      rw [Q.concat_vertex_le (Sum.inl s) hsT hstep i (by omega)]
      exact hlate ⟨i.1, by omega⟩ (by simpa using hi0)
    · intro l R hRgood hRlast
      simpa using hshortest l R hRgood hRlast


/-- Each species-to-species glued cycle has exactly the edges of its two defining paths. -/
private theorem ssGlueCycle_containsEdge_iff_speciesPaths {N : Network S} {i j : ℕ}
    (P : N.TrueSRSSPath (2 * j + 2)) (Q : N.TrueSRSSPath (2 * i + 2))
    (h : TrueSRSSPath.SSGluable P Q) (e : N.TrueSREdge) :
    (TrueSRSSPath.ssGlueCycle P Q h).ContainsEdge e ↔
      (∃ p, e.SameIncidence (P.edge p)) ∨ (∃ q, e.SameIncidence (Q.edge q)) := by
  simp only [TrueSRSSPath.ssGlueCycle_eq, TrueSRPath.glueCycle_containsEdge_iff]
  constructor
  · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
    · left
      exact ⟨⟨p.1, by have := p.isLt; have := P.two_le_length; omega⟩, by
        simpa [TrueSRSSPath.toPath_edge] using hp⟩
    · by_cases hlt : q.1 < 2 * i + 2
      · right
        exact ⟨⟨q.1, hlt⟩, by
          have hq' := hq
          rw [TrueSRSSPath.partner,
            TrueSRSSPath.extend_edge_lt Q P.lastEdge
              (TrueSRSSPath.extend_hes P Q h)
              (TrueSRSSPath.extend_hnew P Q h)
              (TrueSRSSPath.extend_hedge P Q h) q (by omega)] at hq'
          simpa using hq'⟩
      · left
        have hlast : q.1 = 2 * i + 2 := by
          have := q.isLt
          omega
        have hqidx : q = ⟨2 * i + 2, by omega⟩ := Fin.ext hlast
        rw [hqidx] at hq
        refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
        rw [TrueSRSSPath.partner,
          TrueSRSSPath.extend_edge_last Q P.lastEdge
            (TrueSRSSPath.extend_hes P Q h)
            (TrueSRSSPath.extend_hnew P Q h)
            (TrueSRSSPath.extend_hedge P Q h) ⟨2 * i + 2, by omega⟩ (by omega),
          TrueSRSSPath.lastEdge] at hq
        simpa [hlast] using hq
  · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
    · by_cases hlt : p.1 < 2 * j + 1
      · left
        exact ⟨⟨p.1, by omega⟩, by
          simpa [TrueSRSSPath.toPath_edge] using hp⟩
      · right
        have hlast : p.1 = 2 * j + 1 := by
          have := p.isLt
          omega
        refine ⟨⟨2 * i + 2, by omega⟩, ?_⟩
        let r : Fin (2 * i + 2 + 1) := Fin.last (2 * i + 2)
        have hr : r = (⟨2 * i + 2, by omega⟩ : Fin (2 * i + 2 + 1)) := by
          apply Fin.ext
          rfl
        rw [← hr]
        rw [TrueSRSSPath.partner,
          TrueSRSSPath.extend_edge_last Q P.lastEdge
            (TrueSRSSPath.extend_hes P Q h)
            (TrueSRSSPath.extend_hnew P Q h)
            (TrueSRSSPath.extend_hedge P Q h) r (by simp [r]),
          TrueSRSSPath.lastEdge]
        have hlastEdge : p = ⟨2 * j + 1, by omega⟩ := Fin.ext hlast
        rw [hlastEdge] at hp
        simpa using hp
    · right
      have hqL : q.1 < 2 * i + 2 := q.isLt
      let r : Fin (2 * i + 2 + 1) := ⟨q.1, by omega⟩
      exact ⟨⟨q.1, by omega⟩, by
        rw [TrueSRSSPath.partner,
          TrueSRSSPath.extend_edge_lt Q P.lastEdge
            (TrueSRSSPath.extend_hes P Q h)
            (TrueSRSSPath.extend_hnew P Q h)
            (TrueSRSSPath.extend_hedge P Q h) r hqL]
        simpa [r] using hq⟩

/-- Two cycles glued from three pairwise compatible species-to-species paths have exactly
the first path as their common edge set. The common path's endpoints are both species. -/
private theorem speciesEar_glue_common_edges {N : Network S} {i j k : ℕ}
    (P : N.TrueSRSSPath (2 * j + 2))
    (Q : N.TrueSRSSPath (2 * i + 2))
    (R : N.TrueSRSSPath (2 * k + 2))
    (hPQ : TrueSRSSPath.SSGluable P Q)
    (hPR : TrueSRSSPath.SSGluable P R)
    (hQR : TrueSRSSPath.SSGluable Q R) :
    let D₁ := TrueSRSSPath.ssGlueCycle P Q hPQ
    let D₂ := TrueSRSSPath.ssGlueCycle P R hPR
    (∀ p : Fin (2 * j + 2), D₁.ContainsEdge (P.edge p) ∧ D₂.ContainsEdge (P.edge p)) ∧
    (∀ e, D₁.ContainsEdge e → D₂.ContainsEdge e →
      ∃ p : Fin (2 * j + 2), e.SameIncidence (P.edge p)) ∧
    (∃ s₀ s₁, P.vertex 0 = Sum.inl s₀ ∧
      P.vertex (Fin.last (2 * j + 2)) = Sum.inl s₁) := by
  classical
  let D₁ := TrueSRSSPath.ssGlueCycle P Q hPQ
  let D₂ := TrueSRSSPath.ssGlueCycle P R hPR
  change (∀ p : Fin (2 * j + 2), D₁.ContainsEdge (P.edge p) ∧ D₂.ContainsEdge (P.edge p)) ∧ _
  constructor
  · intro p
    constructor
    · exact (ssGlueCycle_containsEdge_iff_speciesPaths P Q hPQ (P.edge p)).2
        (Or.inl ⟨p, TrueSREdge.SameIncidence.refl _⟩)
    · exact (ssGlueCycle_containsEdge_iff_speciesPaths P R hPR (P.edge p)).2
        (Or.inl ⟨p, TrueSREdge.SameIncidence.refl _⟩)
  · constructor
    · intro e he₁ he₂
      rcases (ssGlueCycle_containsEdge_iff_speciesPaths P Q hPQ e).1 he₁ with hP | hQ
      · exact hP
      · rcases (ssGlueCycle_containsEdge_iff_speciesPaths P R hPR e).1 he₂ with hP | hR
        · exact False.elim (hPQ.edge_disjoint hP.choose hQ.choose
            (TrueSREdge.SameIncidence.trans (TrueSREdge.SameIncidence.symm hP.choose_spec)
              hQ.choose_spec))
        · exact False.elim (hQR.edge_disjoint hQ.choose hR.choose
            (TrueSREdge.SameIncidence.trans (TrueSREdge.SameIncidence.symm hQ.choose_spec)
              hR.choose_spec))
    · exact ⟨P.starts_at_species.choose, P.ends_at_species.choose,
        P.starts_at_species.choose_spec, P.ends_at_species.choose_spec⟩

/-- A c-pair at one of the reaction vertices of a species-to-species path. The index `r`
selects the reaction between path edges `2r` and `2r+1`, including the terminal reaction. -/
private def ssPathCPairAt {N : Network S} {j : ℕ} (P : N.TrueSRSSPath (2 * j + 2))
    (r : Fin (j + 1)) : Prop :=
  (P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).endpoint =
    (P.edge ⟨2 * r.1 + 1, by have := r.isLt; omega⟩).endpoint

private noncomputable def ssPathCPairs {N : Network S} {j : ℕ}
    (P : N.TrueSRSSPath (2 * j + 2)) : ℕ := by
  classical
  exact (Finset.univ.filter (ssPathCPairAt P)).card

/-- The glued cycle from two species-to-species paths has exactly the c-pairs internal to
those paths. There is no extra c-pair at either shared species endpoint. -/
private theorem ssGlueCycle_numCPairs {N : Network S} {i j : ℕ}
    (P : N.TrueSRSSPath (2 * j + 2)) (Q : N.TrueSRSSPath (2 * i + 2))
    (h : TrueSRSSPath.SSGluable P Q) :
    (TrueSRSSPath.ssGlueCycle P Q h).numCPairs = ssPathCPairs P + ssPathCPairs Q := by
  classical
  let Ppath := P.toPath
  let Qpath := TrueSRSSPath.partner P Q h
  let hPQ := TrueSRSSPath.gluable_of_ssGluable P Q h
  let hn : 2 ≤ (i + 1) + j + 1 := by omega
  let D := TrueSRPath.glueCycle Ppath Qpath hPQ hn
  have hsplit := TrueSRPath.glueCycle_numCPairs_split Ppath Qpath hPQ hn (by omega)
  have hPinternal :
      (Finset.univ.filter (TrueSRPath.CPairAt Ppath)).card +
        (if ssPathCPairAt P (Fin.last j) then 1 else 0) = ssPathCPairs P := by
    change (Finset.univ.filter (TrueSRPath.CPairAt (j := j) Ppath)).card +
        (if ssPathCPairAt P (Fin.last j) then 1 else 0) =
      (Finset.univ.filter (ssPathCPairAt P)).card
    let emb : Fin j → Fin (j + 1) := fun r => ⟨r.1, by omega⟩
    have hemb : ∀ r : Fin j,
        TrueSRPath.CPairAt Ppath r ↔
          (P.edge ⟨2 * (emb r).1, by have := (emb r).isLt; omega⟩).endpoint =
            (P.edge ⟨2 * (emb r).1 + 1, by have := (emb r).isLt; omega⟩).endpoint := by
      intro r
      simp [Ppath, emb, TrueSRPath.CPairAt, TrueSRSSPath.toPath_edge]
    have hinternalSet :
        (Finset.univ.filter (TrueSRPath.CPairAt Ppath)).image emb =
          Finset.univ.filter (fun r : Fin (j + 1) =>
            r.1 < j ∧ ssPathCPairAt P r) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, hkr⟩
        have hval := congrArg Fin.val hkr
        refine ⟨by dsimp [emb] at hval; have := k.isLt; omega, ?_⟩
        rw [← hkr]
        exact (hemb k).mp hk
      · rintro ⟨hr, hpair⟩
        refine ⟨⟨r.1, hr⟩, ?_, ?_⟩
        · exact (hemb ⟨r.1, hr⟩).mpr (by simpa [emb, ssPathCPairAt] using hpair)
        · apply Fin.ext
          rfl
    have hinj : Function.Injective emb := by
      intro a b hab
      apply Fin.ext
      exact congrArg (fun x : Fin (j + 1) => x.1) hab
    have hsplitSet :
        Finset.univ.filter (fun r : Fin (j + 1) => ssPathCPairAt P r) =
          (Finset.univ.filter (fun r : Fin (j + 1) =>
            r.1 < j ∧ ssPathCPairAt P r)) ∪
          (Finset.univ.filter (fun r : Fin (j + 1) =>
            r.1 = j ∧ ssPathCPairAt P r)) := by
      ext r
      by_cases hr : r.1 < j <;> simp [hr] <;> omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : Fin (j + 1) => r.1 < j ∧ ssPathCPairAt P r))
        (Finset.univ.filter (fun r : Fin (j + 1) => r.1 = j ∧ ssPathCPairAt P r)) := by
      apply Finset.disjoint_left.mpr
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      omega
    have htermCard :
        (Finset.univ.filter (fun r : Fin (j + 1) =>
          r.1 = j ∧ ssPathCPairAt P r)).card =
          if ssPathCPairAt P (Fin.last j) then 1 else 0 := by
      by_cases hp : ssPathCPairAt P (Fin.last j)
      · have hset : Finset.univ.filter (fun r : Fin (j + 1) =>
            r.1 = j ∧ ssPathCPairAt P r) = {Fin.last j} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hr, _⟩
            apply Fin.ext
            simpa using hr
          · intro hr
            subst r
            exact ⟨rfl, hp⟩
        rw [hset]
        simp [hp]
      · have hset : Finset.univ.filter (fun r : Fin (j + 1) =>
            r.1 = j ∧ ssPathCPairAt P r) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨hr, hpair⟩
          have heq : r = Fin.last j := Fin.ext (by simpa using hr)
          exact hp (heq ▸ hpair)
        rw [hset]
        simp [hp]
    have hcardInternal :
        (Finset.univ.filter (fun r : Fin (j + 1) => r.1 < j ∧ ssPathCPairAt P r)).card =
          (Finset.univ.filter (TrueSRPath.CPairAt Ppath)).card := by
      rw [← hinternalSet, Finset.card_image_of_injective _ hinj]
    rw [hsplitSet, Finset.card_union_of_disjoint hdisj, hcardInternal, htermCard]
  have hQpairs :
      (Finset.univ.filter (TrueSRPath.CPairAt (j := i + 1) Qpath)).card = ssPathCPairs Q := by
    change (Finset.univ.filter (TrueSRPath.CPairAt (j := i + 1) Qpath)).card =
      (Finset.univ.filter (ssPathCPairAt Q)).card
    apply congrArg Finset.card
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : 2 * r.1 < 2 * i + 2 := by have := r.isLt; omega
    have h1 : 2 * r.1 + 1 < 2 * i + 2 := by have := r.isLt; omega
    simp [Qpath, TrueSRSSPath.partner, TrueSRPath.CPairAt, ssPathCPairAt, h0, h1]
  have hseam :
      (if D.isCPair ⟨j, by omega⟩ then 1 else 0) =
        if ssPathCPairAt P (Fin.last j) then 1 else 0 := by
    change (if (TrueSRPath.glueCycle Ppath Qpath hPQ hn).isCPair ⟨j, by omega⟩
        then 1 else 0) = _
    rw [TrueSRPath.glueCycle_isCPair_seam Ppath Qpath hPQ hn (by omega)]
    simp only [Ppath, TrueSRSSPath.toPath_edge]
    rw [show Qpath = TrueSRSSPath.partner P Q h from rfl,
      TrueSRSSPath.partner, TrueSRSSPath.extend_edge_last]
    · rfl
    · change ¬ 2 * (i + 1) < 2 * i + 2
      omega
  have hcount : D.numCPairs = ssPathCPairs P + ssPathCPairs Q := by
    change (Finset.univ.filter D.isCPair).card = _
    rw [hsplit, ← hPinternal, hseam, ← hQpairs]
  simpa [D, Ppath, Qpath, hPQ, hn, TrueSRSSPath.ssGlueCycle_eq] using hcount

/-- For three pairwise gluable species-to-species paths, if the cycles from the first path
with each of the other two are even, then the cycle from the other two is even as well. This is
the S-to-S parity step used in the source-block ear classification. -/
private theorem ss_three_glued_even_of_two {N : Network S} {i j k : ℕ}
    (P : N.TrueSRSSPath (2 * j + 2)) (Q : N.TrueSRSSPath (2 * i + 2))
    (R : N.TrueSRSSPath (2 * k + 2))
    (hPQ : TrueSRSSPath.SSGluable P Q)
    (hPR : TrueSRSSPath.SSGluable P R)
    (hQR : TrueSRSSPath.SSGluable Q R)
    (hPQeven : (TrueSRSSPath.ssGlueCycle P Q hPQ).Even)
    (hPReven : (TrueSRSSPath.ssGlueCycle P R hPR).Even) :
    (TrueSRSSPath.ssGlueCycle Q R hQR).Even := by
  have hpq : Even (ssPathCPairs P + ssPathCPairs Q) := by
    rw [← ssGlueCycle_numCPairs P Q hPQ]
    exact hPQeven
  have hpr : Even (ssPathCPairs P + ssPathCPairs R) := by
    rw [← ssGlueCycle_numCPairs P R hPR]
    exact hPReven
  have hpq0 : (ssPathCPairs P + ssPathCPairs Q) % 2 = 0 := Nat.even_iff.mp hpq
  have hpr0 : (ssPathCPairs P + ssPathCPairs R) % 2 = 0 := Nat.even_iff.mp hpr
  have hqr0 : (ssPathCPairs Q + ssPathCPairs R) % 2 = 0 := by omega
  change Even (TrueSRSSPath.ssGlueCycle Q R hQR).numCPairs
  rw [ssGlueCycle_numCPairs Q R hQR]
  exact Nat.even_iff.mpr hqr0

/-- **A directed walk spliced onto a directed path.**

`exists_minimal_escape` (`TrueChemistrySRCriterion.lean:7585`) runs its strong induction on
`SimpleGraph.Walk`s of the *unoriented* aggregate source graph, so the orientation of each of
its steps is never recorded: `Adj u v` only says `E u.1 v.1 ∨ E v.1 u.1`, and the walk may run
either way along a given causal edge.  `CRNT.relPathOfWalk` is the lift that recovers a
`CRNT.RelPath` once that orientation is supplied as a separate hypothesis, and this lemma
records what the composite then looks like: a directed path of length `k + W.length` running
from `P`'s first vertex to `W`'s last one.

The positive length of `W` is a hypothesis rather than a deduction, which is exactly the datum
a `relationGraphOn` walk does not carry.  At the residue the orientation is unobtainable: the
only walks available there come from `exists_minimal_escape`, so this lemma is reachable only
after an orientation has been proved for those steps. -/
private theorem relPath_append_relPathOfWalk {V : Type*} {E : V → V → Prop}
    {T : Finset V} {k : ℕ} (P : CRNT.RelPath E T k)
    {a b : {v // v ∈ T}} (W : (CRNT.relationGraphOn E T).Walk a b)
    (hdir : ∀ i : Fin W.length, E (W.getVert i.1).1 (W.getVert i.1.succ).1)
    (hl : 0 < W.length) (hjoin : P.vertex ⟨k, by omega⟩ = a.1) :
    ∃ (R : CRNT.RelPath E T (k + W.length)),
      R.vertex ⟨0, by omega⟩ = P.vertex ⟨0, by omega⟩ ∧
      R.vertex ⟨k + W.length, by omega⟩ = b.1 := by
  have hjoin' : P.vertex ⟨k, by omega⟩ =
      (CRNT.relPathOfWalk W hdir).vertex ⟨0, by omega⟩ := by
    rw [CRNT.relPathOfWalk_vertex_zero]
    exact hjoin
  refine ⟨P.append (CRNT.relPathOfWalk W hdir) hl hjoin', ?_, ?_⟩
  · exact RelPath.append_vertex_le P (CRNT.relPathOfWalk W hdir) hl hjoin'
      ⟨0, by omega⟩ (by show (0 : ℕ) ≤ k; omega)
  · rw [RelPath.append_vertex_last]
    exact CRNT.relPathOfWalk_vertex_length W hdir

/-- **The composite ear: a directed species-to-species path with off-cycle interior.**

Let `P` be a directed aggregate-source path from an on-cycle species `s₀` to an off-cycle class
`q`, injective, and let `q → s` be a causal edge to a second on-cycle species `s`.  Then `P`
followed by that edge is a `TrueSRSSPath` of even length `m + 1` whose two endpoints are
`s₀` and `s`, and whose interior misses the cycle `C` entirely.

This is exactly the object the Shinar–Feinberg ear route consumes: an S-to-S path with off-cycle
interior.  Its evenness is not an extra datum — it is `TrueSRSSPath.even_length`, which is why
no flux bookkeeping is needed here. -/
private noncomputable def aggregateEar_TrueSRSSPath (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    {m : ℕ} (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m)
    (hPinj : Function.Injective P.vertex) (hmpos : 0 < m)
    {n : ℕ} (C : N.TrueSRCycle n)
    {s₀ s : AggregateActiveSpecies σ} {q : N.ActiveAggregateTrueReaction α σ}
    (h0 : P.vertex ⟨0, by omega⟩ = Sum.inl s₀)
    (hm : P.vertex ⟨m, by omega⟩ = Sum.inr q)
    (hsC : C.HasSpecies s.1) (hqC : ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (Sum.inr q)))
    (hclean : ∀ i : Fin (m + 1), i.1 ≠ 0 →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (P.vertex i)))
    (hs₀ne : s₀.1 ≠ s.1)
    (hsT : Sum.inl s ∈ T) (hqT : Sum.inr q ∈ T)
    (hstep : N.TrueInternalAggregateCausalEdge (Sum.inr q) (Sum.inl s)) :
    N.TrueSRSSPath (m + 1) := by
  have hstep' : N.TrueInternalAggregateCausalEdge (P.vertex ⟨m, by omega⟩) (Sum.inl s) := by
    rw [hm]
    exact hstep
  have hsC' : C.HasVertex (N.aggregateVertexToTrueSRVertex
      (Sum.inl s : N.TrueInternalAggregateVertex α σ)) := hsC
  have hnew : ∀ i : Fin (m + 1), P.vertex i ≠ Sum.inl s := by
    intro i hi
    by_cases hi0 : i.1 = 0
    · exfalso
      have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi', h0] at hi
      exact hs₀ne (congrArg Subtype.val (Sum.inl.inj hi))
    · by_cases him : i.1 = m
      · exfalso
        have hi' : i = ⟨m, by omega⟩ := Fin.ext him
        rw [hi', hm] at hi
        exact Sum.inr_ne_inl hi
      · exfalso
        refine hclean ⟨i.1, by omega⟩ hi0 ?_
        have hieq : P.vertex ⟨i.1, by omega⟩ = P.vertex i :=
          congrArg P.vertex (Fin.ext rfl)
        rw [hieq, hi]
        exact hsC'
  exact N.relPathToTrueSRSSPath T (P.concat (Sum.inl s) hsT hstep')
    (P.concat_injective (Sum.inl s) hsT hstep' hPinj hnew) (by omega)
    h0 (P.concat_vertex_last (Sum.inl s) hsT hstep')

/-- **The interior of the composite ear misses the cycle.**

Every vertex of `P.concat (Sum.inl s) hsT hstep` other than its two endpoints is either a
strictly interior vertex of `P` — off the cycle by `hclean` — or the terminal class `q`, which
is off the cycle by `hqC`. -/
private theorem aggregateEar_interior (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (T : Finset (N.TrueInternalAggregateVertex α σ))
    {m : ℕ} (P : CRNT.RelPath (N.TrueInternalAggregateCausalEdge (α := α) (σ := σ)) T m)
    {s : AggregateActiveSpecies σ} {q : N.ActiveAggregateTrueReaction α σ}
    {n : ℕ} (C : N.TrueSRCycle n)
    (hm : P.vertex ⟨m, by omega⟩ = Sum.inr q)
    (hsT : Sum.inl s ∈ T)
    (hstep : N.TrueInternalAggregateCausalEdge (P.vertex ⟨m, by omega⟩) (Sum.inl s))
    (hqC : ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (Sum.inr q)))
    (hclean : ∀ i : Fin (m + 1), i.1 ≠ 0 →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex (P.vertex i))) :
    ∀ i : Fin (m + 2), i.1 ≠ 0 → i.1 ≠ m + 1 →
      ¬ C.HasVertex (N.aggregateVertexToTrueSRVertex
        ((P.concat (Sum.inl s) hsT hstep).vertex i)) := by
  intro i hi0 hiL hV
  by_cases hle : i.1 ≤ m
  · have hV' := hV
    rw [P.concat_vertex_le (Sum.inl s) hsT hstep i hle] at hV'
    by_cases him : i.1 = m
    · have hidx : (⟨i.1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext him
      have hvv : P.vertex ⟨i.1, by omega⟩ = Sum.inr q := (congrArg P.vertex hidx).trans hm
      have hqV : C.HasVertex (N.aggregateVertexToTrueSRVertex (Sum.inr q)) :=
        (congrArg (fun z : N.TrueInternalAggregateVertex α σ =>
          C.HasVertex (N.aggregateVertexToTrueSRVertex z)) hvv).mp hV'
      exact (hqC hqV).elim
    · exact (hclean ⟨i.1, by omega⟩ hi0 hV').elim
  · have him : i.1 = m + 1 := by omega
    exact (hiL him).elim

/-- **The s-cycle identity is a flux-magnitude identity: the class scalars cancel.**

Under the shared-representative and scalar-vector hypotheses that every cycle in this file is
built with, each of `C`'s two edge labels at index `i` is the corresponding aggregate class-flux
magnitude divided by the *same* factor `|β i|`.  Since `SCycleNet` compares the two products
over the same index set, those factors cancel and the identity becomes an equality of products of
class-flux magnitudes at `C.species i` and at `C.species (finRotate n i)`.

This is the bridge between the two quantities the residue's hypotheses talk about: the strict
inequalities `hopp`, `hcausal` and `hattachment` constrain
`(trueInternalClassFlux α ρ s) * σ s`, and after this rewrite the `SCycleNet` identity constrains
exactly the products of the magnitudes of those very fluxes.  No flux-to-label theorem was needed:
the cancellation does the work. -/
private theorem sCycleNet_eq_fluxMagnitude_product (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n : ℕ} [NeZero n]
    (C : N.TrueSRCycle n) (β : Fin n → ℝ)
    (hrep : ∀ i, (C.leftEdge i).representative = (C.rightEdge i).representative)
    (hbeta : ∀ i t, N.trueInternalClassFlux α (C.reaction i) t =
      β i * N.reactionVector (C.rightEdge i).representative t)
    (hβne : ∀ i, β i ≠ 0) :
    C.SCycleNet ↔
      (∏ i : Fin n, |N.trueInternalClassFlux α (C.reaction i) (C.species i)|)
        = ∏ i : Fin n,
          |N.trueInternalClassFlux α (C.reaction i) (C.species (finRotate n i))| := by
  classical
  have hL (i : Fin n) : (C.leftEdge i).netCoeff =
      |N.trueInternalClassFlux α (C.reaction i) (C.species i)| * (|β i|)⁻¹ := by
    have hn : (C.leftEdge i).netCoeff =
        |N.reactionVector (C.rightEdge i).representative (C.species i)| := by
      rw [TrueSREdge.netCoeff, reactionVector_apply, hrep i, C.left_species i]
    have hb := hbeta i (C.species i)
    have heq : N.reactionVector (C.rightEdge i).representative (C.species i)
        = N.trueInternalClassFlux α (C.reaction i) (C.species i) / β i := by
      rw [eq_div_iff (hβne i)]
      exact (mul_comm _ _).symm.trans hb.symm
    rw [hn, heq, abs_div, div_eq_mul_inv]
  have hR (i : Fin n) : (C.rightEdge i).netCoeff =
      |N.trueInternalClassFlux α (C.reaction i) (C.species (finRotate n i))| * (|β i|)⁻¹ := by
    have hidx0 : (⟨(i.1 + 1) % n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = finRotate n i := by
      apply Fin.ext
      simpa [finRotate_apply, Fin.add_def] using congrArg Fin.val (finRotate_apply i)
    have hn : (C.rightEdge i).netCoeff =
        |N.reactionVector (C.rightEdge i).representative (C.species (finRotate n i))| := by
      rw [TrueSREdge.netCoeff, reactionVector_apply, C.right_species i, hidx0]
    have hb := hbeta i (C.species (finRotate n i))
    have heq : N.reactionVector (C.rightEdge i).representative (C.species (finRotate n i))
        = N.trueInternalClassFlux α (C.reaction i) (C.species (finRotate n i)) / β i := by
      rw [eq_div_iff (hβne i)]
      exact (mul_comm _ _).symm.trans hb.symm
    rw [hn, heq, abs_div, div_eq_mul_inv]
  have hB : (∏ i : Fin n, (|β i|)⁻¹) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact inv_ne_zero (abs_ne_zero.mpr (hβne i))
  have hprodL : (∏ i : Fin n, (C.leftEdge i).netCoeff) =
      (∏ i : Fin n, |N.trueInternalClassFlux α (C.reaction i) (C.species i)|) *
        (∏ i : Fin n, (|β i|)⁻¹) := by
    rw [Finset.prod_congr rfl (fun i _ => hL i), Finset.prod_mul_distrib]
  have hprodR : (∏ i : Fin n, (C.rightEdge i).netCoeff) =
      (∏ i : Fin n,
        |N.trueInternalClassFlux α (C.reaction i) (C.species (finRotate n i))|) *
        (∏ i : Fin n, (|β i|)⁻¹) := by
    rw [Finset.prod_congr rfl (fun i _ => hR i), Finset.prod_mul_distrib]
  constructor
  · intro h
    unfold TrueSRCycle.SCycleNet at h
    rw [hprodL, hprodR] at h
    have h3 := mul_right_cancel₀ hB h
    rw [mul_comm (∏ i : Fin n,
      |N.trueInternalClassFlux α (C.reaction i) (C.species i)|)
      (∏ i : Fin n, (|β i|)⁻¹)] at h
    exact h3
  · intro h
    unfold TrueSRCycle.SCycleNet
    rw [hprodL, hprodR, h, mul_comm]

/-- **An off-cycle-interior species-to-species ear glues to both species-arcs of its cycle.**

Let `C : N.TrueSRCycle n` be a cycle, `0 < m < n`, and let `P : N.TrueSRSSPath L` be a
species-to-species path whose two endpoint species are `C.species 0` and `C.species m`, with
every interior vertex off `C`.  Then `P` is gluable to `C.speciesArc m` and to
`C.speciesArcBwd m`, so both glued cycles `ssGlueCycle P (C.speciesArc m)` and
`ssGlueCycle P (C.speciesArcBwd m)` are genuine true-SR cycles containing every edge of the ear.

This is the *only* gluability ingredient the residue needs, and it is unconditional: the
edge-disjointness hypotheses of `TrueSRCycle.ssGluable_chord_arcFwd`/`_arcBwd` are free here,
because an edge with both endpoints on the cycle would put cycle vertices at two positions of
`P`, and a path of even length at least two has no position that is neither an endpoint nor
interior (`TrueSRSSPath.ss_edges_off_cycle`). -/
private theorem aggregateEar_ssGluable_arcs (N : Network S) {n m : ℕ} (C : N.TrueSRCycle n)
    (hmn : 0 < m) (hmnlt : m < n) {L : ℕ} (P : N.TrueSRSSPath L)
    (hstart : P.speciesAt ⟨0, by omega⟩ (by show (0 : ℕ) % 2 = 0; omega)
      = C.species ⟨0, by omega⟩)
    (hend : P.speciesAt ⟨L, by omega⟩ P.even_mod = C.species ⟨m, by omega⟩)
    (hint : ∀ p : Fin (L + 1), p.1 ≠ 0 → p.1 ≠ L → ¬ C.HasVertex (P.vertex p)) :
    TrueSRSSPath.SSGluable P (C.speciesArc m hmnlt hmn) ∧
      TrueSRSSPath.SSGluable P (C.speciesArcBwd m hmnlt hmn) :=
  ⟨TrueSRCycle.ssGluable_chord_arcFwd C m hmnlt hmn P hstart hend hint
      (P.ss_edges_off_cycle C hint).1 (P.ss_edges_off_cycle C hint).2,
    TrueSRCycle.ssGluable_chord_arcBwd C m hmnlt hmn P hstart hend hint
      (P.ss_edges_off_cycle C hint).1 (P.ss_edges_off_cycle C hint).2⟩

/-- **A species-arc's c-pairs are exactly the cycle's c-pairs at the corresponding indices.**

For `r < k + 1`, `ssCPairAt (C.speciesArc (k+1) …) r` compares the arc's `2r`-th edge, which is
`C.leftEdge r`, with its `2r+1`-st edge, which is `C.rightEdge r`.  So the two are equal exactly
when `C.isCPair r`.  This is the species-path counterpart of `TrueSRCycle.glueCycle_arcs_isCPair`
(`TrueSRCycleSplit.lean:328`), which does the same job for the reaction-flavour arcs `arcFwd`
and `arcBwd`.  There is no such statement for `speciesArc`/`speciesArcBwd` elsewhere in the tree.

The arc index is `k + 1` rather than a bare `m` because `ssCPairAt` is typed at the length
`2 * j + 2`, and `speciesArc (k+1)` has length `2 * (k+1)`, which is *definitionally* `2 * k + 2`;
at a bare `m` the length is `2 * m` and Lean will not unify it, and `TrueSRSSPath` is not
injectively typed in its length so the structure cannot simply be transported. -/
private theorem ssPathCPairAt_speciesArc_iff {S : Type} [DecidableEq S] [Fintype S]
    {M : Network S} {n : ℕ} (C : M.TrueSRCycle n) (k : ℕ) (hk : k + 1 < n)
    (r : Fin (k + 1)) :
    ssPathCPairAt (C.speciesArc (k + 1) hk (by omega)) r
      ↔ C.isCPair ⟨r.1, by have := hk; omega⟩ := by
  unfold ssPathCPairAt
  have hE := C.speciesArc_edge_even (k + 1) hk (by omega : 0 < k + 1)
    ⟨2 * r.1, by have := r.isLt; omega⟩ (by show 2 * r.1 % 2 = 0; omega)
  have hO := C.speciesArc_edge_odd (k + 1) hk (by omega : 0 < k + 1)
    ⟨2 * r.1 + 1, by have := r.isLt; omega⟩ (by show (2 * r.1 + 1) % 2 ≠ 0; omega)
  rw [hE, hO]
  show (C.leftEdge (show Fin n from ⟨(2*r.1)/2, by have := hk; have := r.isLt; omega⟩)).endpoint
      = (C.rightEdge (show Fin n from ⟨(2*r.1+1)/2, by have := hk; have := r.isLt; omega⟩)).endpoint
    ↔ _
  unfold TrueSRCycle.isCPair
  have hrlt : r.1 < n := by have := hk; omega
  have hA : (show Fin n from ⟨(2*r.1)/2, by have := hk; have := r.isLt; omega⟩)
      = (⟨r.1, hrlt⟩ : Fin n) := by
    apply Fin.eq_of_val_eq
    simp only [show (2*r.1)/2 = r.1 by omega]
  have hB : (show Fin n from ⟨(2*r.1+1)/2, by have := hk; have := r.isLt; omega⟩)
      = (⟨r.1, hrlt⟩ : Fin n) := by
    apply Fin.eq_of_val_eq
    simp only [show (2*r.1+1)/2 = r.1 by omega]
  rw [hA, hB]

/-- **The species-to-species glue count identity reduces the evenness of an ear-glued cycle to
the parity of the ear's own c-pair count.**

Let `C` be an e-cycle and `P` a species-to-species path gluable to `C`'s forward species-arc.
Because `ssGlueCycle_numCPairs` has no seam term, the glued cycle's evenness reads
`(ssNumCPairs P + ssNumCPairs (C.speciesArc (k+1))) % 2 = 0`.  Substituting the two arc counts
by `cPairsBelow C (k+1)` and `cPairsAbove C (k+1)`, and using that the two sum to `C.numCPairs`
which is even, gives the stated equivalence: **the ear's own c-pair count has the same parity as
the complementary arc's** — and nothing else is left over.

This is the sharp form of the obligation; it says the residue's endgame is exactly
`ssNumCPairs P % 2 = ssNumCPairsH (C.speciesArcBwd (k+1)) % 2`. -/
private theorem ssGlueCycle_even_iff_parity_of_cycleEven (N : Network S)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {n k j : ℕ}
    (C : N.TrueSRCycle n) (hC : C.Even) (hk : k + 1 < n)
    (P : N.TrueSRSSPath (2 * j + 2))
    (h₁ : TrueSRSSPath.SSGluable P (C.speciesArc (k + 1) hk (by omega))) :
    (TrueSRSSPath.ssGlueCycle P (C.speciesArc (k + 1) hk (by omega)) h₁).Even
      ↔ (TrueSRSSPath.ssNumCPairs P) % 2
          = (TrueSRSSPath.ssNumCPairsH (C.speciesArcBwd (k + 1) hk (by omega))) % 2 := by
  have hsplit := TrueSRSSPath.ssGlueCycle_numCPairs P (C.speciesArc (k + 1) hk (by omega)) h₁
  have hfwd := TrueSRCycle.ssNumCPairs_speciesArc_succ C k hk
  have hbwd := TrueSRCycle.ssNumCPairsH_speciesArcBwd_eq_cPairsAbove C (k + 1) hk (by omega)
  have htot := TrueSRCycle.cPairsBelow_card_add C (k + 1)
  have hCeven : C.numCPairs % 2 = 0 := Nat.even_iff.mp hC
  have hsumpair : ((TrueSRCycle.cPairsBelow C (k + 1)).card
      + (TrueSRCycle.cPairsAbove C (k + 1)).card) % 2 = 0 := by rw [htot]; exact hCeven
  unfold TrueSRCycle.Even
  rw [Nat.even_iff]
  constructor
  · intro h
    rw [hbwd]
    rw [hsplit, hfwd] at h
    omega
  · intro h
    rw [hbwd] at h
    rw [hsplit, hfwd]
    omega


/-- **Any two labelled edges witnessing the same aggregate adjacency carry the *same* endpoint
complex.  The choice of edge at an ear vertex is therefore not free after all.**

This refutes the parity-steering plan.  `aggregateSourceAdj_has_trueSREdge` (:5022) returns a bare
existential, and the edge fed to it by `aggregateEar_TrueSRSSPath` is
`Classical.choose (edgeWitness i)`, so the *proof term* is opaque and the `endpoint` field is not
syntactically pinned.  But opacity of a choice term is not freedom of the value: for an aggregate
adjacency `u ~ v`, `TrueSREdge.Connects` forces `e.species` and `e.reaction` from `u.1` and `v.1`
(that is exactly what `Connects` says, and `aggregateVertexToTrueSRVertex` (:4986) reads its
argument off the `Sum` summands), and then `trueSREdge_endpoint_eq_of_same_class_and_species`
(:1808) forces `e.endpoint` from the pair `(reaction, species)` under reactant/product separation.

Hence the c-pair indicator `ssCPairAt P r` — which compares `endpoint`s of the two edges at ear
vertex `r` — is a function of the *aggregate vertex sequence alone*.  No choice among valid edges
can flip it, so `ssNumCPairs P % 2` is not a free parameter: it is determined by `Q0` and the
attachment edge.  Route A of the steering plan is dead, and Route B inherits the same obstruction,
because reparametrising the builder by an edge sequence only supplies *some* admissible sequence,
and every admissible sequence yields the same c-pair count.

The residual freedom in the construction is real but is of a different kind: it lies in the
*representative channel* and in which `Species` a `RelPath` visits, not in the endpoint label. -/
private theorem aggregateAdj_edge_endpoint_forced (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ}
    (u v : N.TrueInternalAggregateVertex α σ) (e f : N.TrueSREdge)
    (he : e.Connects (N.aggregateVertexToTrueSRVertex u)
      (N.aggregateVertexToTrueSRVertex v))
    (hf : f.Connects (N.aggregateVertexToTrueSRVertex u)
      (N.aggregateVertexToTrueSRVertex v)) :
    e.endpoint = f.endpoint := by
  -- `Connects e x y` says `{x, y} = {Sum.inl e.species, Sum.inr ⟨e.reaction, e.internal⟩}`:
  -- the *unordered pair* of vertices already determines `(species, reaction)`.
  have key : ∀ (c : N.TrueSREdge) {x y : N.TrueSRVertex},
      c.Connects x y →
      (x = Sum.inl c.species ∧ y = Sum.inr ⟨c.reaction, c.internal⟩) ∨
      (x = Sum.inr ⟨c.reaction, c.internal⟩ ∧ y = Sum.inl c.species) := by
    intro c x y h
    exact h
  -- `Sum.inl_ne_inr` makes the two mixed orientations of `he` and `hf` incompatible, so
  -- `e` and `f` agree on which slot is the species slot and which the reaction slot.
  set U := N.aggregateVertexToTrueSRVertex u with hU
  set V := N.aggregateVertexToTrueSRVertex v with hV
  have ke := key e (x := U) (y := V) he
  have kf := key f (x := U) (y := V) hf
  rcases ke with ⟨hEs, hEr⟩ | ⟨hEr, hEs⟩
  · rcases kf with ⟨hFs, hFr⟩ | ⟨hFr, hFs⟩
    · exact trueSREdge_endpoint_eq_of_same_class_and_species N hsep e f
        (congrArg Subtype.val (Sum.inr.inj (hEr.symm.trans hFr)))
        (Sum.inl.inj (hEs.symm.trans hFs))
    · exact absurd (hEs.symm.trans hFr) Sum.inl_ne_inr
  · rcases kf with ⟨hFs, hFr⟩ | ⟨hFr, hFs⟩
    · exact absurd (hFs.symm.trans hEr) Sum.inl_ne_inr
    · exact trueSREdge_endpoint_eq_of_same_class_and_species N hsep e f
        (congrArg Subtype.val (Sum.inr.inj (hEr.symm.trans hFr)))
        (Sum.inl.inj (hEs.symm.trans hFs))

/-- **Two edges incident to the same two true-SR vertices carry the same endpoint complex.**

`Connects` reads both `species` and `reaction` off the unordered vertex pair, and
`trueSREdge_endpoint_eq_of_same_class_and_species` then reads `endpoint` off those.  So an edge
is determined, as far as its c-pair label is concerned, by its two endpoints. -/
private theorem trueSREdge_endpoint_eq_of_sameConnects (N : Network S)
    (hsep : N.ReactantProductSeparated) (e f : N.TrueSREdge)
    {x y : N.TrueSRVertex}
    (he : e.Connects x y) (hf : f.Connects x y) :
    e.endpoint = f.endpoint := by
  classical
  -- `Connects c p q` says `{p, q} = {Sum.inl c.species, Sum.inr ⟨c.reaction, c.internal⟩}`.
  -- Routing both hypotheses through one polymorphic `key` keeps `rcases` from attempting
  -- dependent substitution into `e` and `f`, which their fields make ill-founded.
  have key : ∀ (c : N.TrueSREdge) {p q : N.TrueSRVertex},
      c.Connects p q →
      (p = Sum.inl c.species ∧ q = Sum.inr ⟨c.reaction, c.internal⟩) ∨
      (p = Sum.inr ⟨c.reaction, c.internal⟩ ∧ q = Sum.inl c.species) := by
    intro c p q h
    exact h
  set U := x with hU
  set V := y with hV
  have ke := key e (p := U) (q := V) he
  have kf := key f (p := U) (q := V) hf
  -- `Sum.inl_ne_inr` makes the two mixed orientations of `he` and `hf` incompatible, so
  -- `e` and `f` agree on which slot is the species slot and which the reaction slot.
  rcases ke with ⟨hEs, hEr⟩ | ⟨hEr, hEs⟩
  · rcases kf with ⟨hFs, hFr⟩ | ⟨hFr, hFs⟩
    · exact trueSREdge_endpoint_eq_of_same_class_and_species N hsep e f
        (congrArg Subtype.val (Sum.inr.inj (hEr.symm.trans hFr)))
        (Sum.inl.inj (hEs.symm.trans hFs))
    · exact absurd (hEs.symm.trans hFr) Sum.inl_ne_inr
  · rcases kf with ⟨hFs, hFr⟩ | ⟨hFr, hFs⟩
    · exact absurd (hFs.symm.trans hEr) Sum.inl_ne_inr
    · exact trueSREdge_endpoint_eq_of_same_class_and_species N hsep e f
        (congrArg Subtype.val (Sum.inr.inj (hEr.symm.trans hFr)))
        (Sum.inl.inj (hEs.symm.trans hFs))

/-- **Two species-to-species paths that agree on every vertex have the same c-pair count.**

This is the path-level form of `aggregateAdj_edge_endpoint_forced`, and it is what actually
disposes of the parity-steering plan.  The proposed manoeuvre was: since the ear's edges come
from `Classical.choose (edgeWitness i)` and the witnesses are existentials, the c-pair count
`ssNumCPairs P` should be a free parameter that one could steer by choosing edges differently at
one vertex.  The above lemma shows the steering has no handle — the vertex sequence of `P`
already fixes each `P.edge i`'s `endpoint`, hence fixes every `ssCPairAt P r`, hence fixes
`ssNumCPairs P`.

So `ssGlueCycle_even_iff_parity_of_cycleEven` has no free parameter to be steered: the quantity
it computes is already determined before the glue.  Recomputing it by any other admissible edge
choice returns the same value.  This kills Route A (flip one c-pair) and Route B (reparametrise
the builder by an edge sequence or a parity argument) together, since Route B only supplies a
different *admissible* edge sequence and all of those give the same count. -/
private theorem ssNumCPairs_eq_of_vertex_eq (N : Network S)
    (hsep : N.ReactantProductSeparated) {j : ℕ}
    (P Q : N.TrueSRSSPath (2 * j + 2))
    (hv : ∀ m : Fin (2 * j + 2 + 1), P.vertex m = Q.vertex m) :
    TrueSRSSPath.ssNumCPairs P = TrueSRSSPath.ssNumCPairs Q := by
  classical
  -- every edge's `endpoint` is a function of the two vertices it connects
  have hedge : ∀ i : Fin (2 * j + 2), (P.edge i).endpoint = (Q.edge i).endpoint := by
    intro i
    exact trueSREdge_endpoint_eq_of_sameConnects N hsep (P.edge i) (Q.edge i)
      (P.connects i) (by rw [hv (Fin.castSucc i), hv i.succ]; exact Q.connects i)
  -- the two counts are counts of the same predicate on the same index type, under a
  -- pointwise-equal set of predicates
  have hiff : ∀ r : Fin (j + 1), TrueSRSSPath.ssCPairAt P r ↔ TrueSRSSPath.ssCPairAt Q r := by
    intro r
    unfold TrueSRSSPath.ssCPairAt
    constructor
    · intro hc
      rw [← hedge _, ← hedge _]
      exact hc
    · intro hc
      rw [hedge _, hedge _]
      exact hc
  have hset : (Finset.univ.filter (TrueSRSSPath.ssCPairAt P))
      = Finset.univ.filter (TrueSRSSPath.ssCPairAt Q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff r
  unfold TrueSRSSPath.ssNumCPairs
  rw [hset]

/-- **Two labelled edges at one true-reaction class form a c-pair exactly when the two species
carry opposite `σ` signs — provided the class flux is carried by a single channel.**

This is the edge-level form of the species-path sign characterisation that the residue needs,
and it isolates exactly which datum the cycle-level statement at `trueSRCycle_of_simple_aggregate_cycle`
uses and a species-to-species ear cannot supply.

The cycle-level lemma `C.isCPair i ↔ σ (C.species i) * σ (C.species (finRotate n i)) < 0` gets its
machinery from two facts that are available for a *cycle* and are **not** available for an ear:

* **one common representative.** `C.leftEdge i` and `C.rightEdge i` are both
  `trueSREdgeOfReactionVectorNe (rep i)`, so `hcommon` is automatic there; a path built by
  `relPathToTrueSRSSPath` picks its two edges *independently* out of `relationGraphOn`, so nothing
  forces a common representative;
* **one common channel carrying the whole class flux**, `hbeta`. `trueInternalClassFlux` is a
  *sum* over the channels of the class, so `hbeta` says the sum has a single nonzero summand
  pattern. This is the real content: a c-pair compares endpoint complexes, which is a
  *per-channel* condition, while `hneg`/`hpos` are *sum* conditions on the class flux. With two
  or more contributing channels the two can be moved independently, and the equivalence is lost.

`hbeta` is the missing input, not a tactic: nothing in the tree implies it, and
`exists_finset_term_same_sign` (which only guarantees the *existence* of a same-sign summand) is
far too weak. -/
private theorem cPair_of_twoClassEdges_iff_signChange (N : Network S)
    (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {ρ : N.TrueReaction}
    (e f : N.TrueSREdge)
    (her : e.reaction = ρ) (hfr : f.reaction = ρ)
    (hrep : e.representative = f.representative)
    (hnf : ¬ N.IsFlowChannel e.representative)
    (β : ℝ) (hbeta : ∀ t : S,
      N.trueInternalClassFlux α ρ t = β * N.reactionVector e.representative t)
    (u w : S) (heu : e.species = u) (hfw : f.species = w)
    (hneg : N.trueInternalClassFlux α ρ u * σ u < 0)
    (hpos : 0 < N.trueInternalClassFlux α ρ w * σ w) :
    f.endpoint = e.endpoint ↔ σ u * σ w < 0 := by
  have hνu : N.reactionVector e.representative u ≠ 0 := by
    intro hz
    have h := hneg
    rw [hbeta u, hz] at h
    simp at h
  have hνw : N.reactionVector e.representative w ≠ 0 := by
    intro hz
    have h := hpos
    rw [hbeta w, hz] at h
    simp at h
  let R := e.representative
  let cE : N.TrueSREdge := N.trueSREdgeOfReactionVectorNe R hnf u hνu
  let cF : N.TrueSREdge := N.trueSREdgeOfReactionVectorNe R hnf w hνw
  have hrepR : cE.representative = R := by
    dsimp [cE]; exact N.trueSREdgeOfReactionVectorNe_rep R hnf u hνu
  have hrepF : cF.representative = R := by
    dsimp [cF]; exact N.trueSREdgeOfReactionVectorNe_rep R hnf w hνw
  have hrew : f.representative = R := hrep ▸ rfl
  have hfrep : f.representative = cF.representative := hrew.trans hrepF.symm
  have hesp : e.representative = cE.representative := hrepR.symm
  have hfsp : f.species = cF.species :=
    hfw.trans (N.trueSREdgeOfReactionVectorNe_species R hnf w hνw).symm
  have hesp' : e.species = cE.species :=
    heu.trans (N.trueSREdgeOfReactionVectorNe_species R hnf u hνu).symm
  have hsplit : f.endpoint = cF.endpoint ∧ e.endpoint = cE.endpoint :=
    ⟨N.trueSREdge_endpoint_eq_of_same_representative_and_species hsep f cF hfrep hfsp,
      N.trueSREdge_endpoint_eq_of_same_representative_and_species hsep e cE hesp hesp'⟩
  have hkey := class_flux_pair_iff_signChange N hsep ρ R hnf β w u hbeta hpos hneg
  rw [hsplit.1, hsplit.2]
  dsimp only [cE, cF]
  rw [eq_comm, hkey]

/-- **Species-path counterpart of the cycle-level c-pair/sign lemma.**  A c-pair of a
species-to-species path at its `r`-th reaction vertex is exactly a sign change of `σ` between
the two species flanking that vertex — under the two hypotheses
`cPair_of_twoClassEdges_iff_signChange` isolates: a common channel representative at that
vertex, and that channel carrying the entire class flux.

Write `u = P.speciesAt 2r` and `w = P.speciesAt (2r + 2)` for the two flanking species.
`hneg`/`hpos` are exactly the two rows of the causal-edge table
(`TrueInternalAggregateCausalEdge`): an `inl → inr` step forces `flux · σ < 0`, an `inr → inl`
step forces `0 < flux · σ`.  Both are available at the residue for every step of the ear, so
*nothing* about the off-cycle `σ` signs is missing here — the two hypotheses that remain are
about the **representative channels**, not about `σ`. -/
private theorem ear_cPair_iff_signChange (N : Network S) (hsep : N.ReactantProductSeparated)
    {α : N.fullyOpen.R → ℝ} {σ : S → ℝ} {j : ℕ} (P : N.TrueSRSSPath (2 * j + 2))
    (hcommon : ∀ r : Fin (j + 1),
      (P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).representative
        = (P.edge ⟨2 * r.1 + 1, by have := r.isLt; omega⟩).representative)
    (hnf : ∀ r : Fin (j + 1),
      ¬ N.IsFlowChannel ((P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).representative))
    (hβ : ∀ r : Fin (j + 1), ∃ β : ℝ, ∀ t : S,
      N.trueInternalClassFlux α ((P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).reaction) t
        = β * N.reactionVector ((P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).representative) t)
    (hneg : ∀ r : Fin (j + 1),
      N.trueInternalClassFlux α ((P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).reaction)
          (P.speciesAt ⟨2 * r.1, by have := r.isLt; omega⟩ (by show (2 * r.1) % 2 = 0; omega))
        * σ (P.speciesAt ⟨2 * r.1, by have := r.isLt; omega⟩ (by show (2 * r.1) % 2 = 0; omega))
        < 0)
    (hpos : ∀ r : Fin (j + 1),
      0 < N.trueInternalClassFlux α ((P.edge ⟨2 * r.1, by have := r.isLt; omega⟩).reaction)
          (P.speciesAt ⟨2 * r.1 + 2, by have := r.isLt; omega⟩
            (by show (2 * r.1 + 2) % 2 = 0; omega))
        * σ (P.speciesAt ⟨2 * r.1 + 2, by have := r.isLt; omega⟩
            (by show (2 * r.1 + 2) % 2 = 0; omega)))
    (r : Fin (j + 1)) :
    TrueSRSSPath.ssCPairAt P r
      ↔ σ (P.speciesAt ⟨2 * r.1, by have := r.isLt; omega⟩ (by show (2 * r.1) % 2 = 0; omega))
          * σ (P.speciesAt ⟨2 * r.1 + 2, by have := r.isLt; omega⟩
            (by show (2 * r.1 + 2) % 2 = 0; omega)) < 0 := by
  have hrl := r.isLt
  have hq0 : (2 * r.1) % 2 = 0 := by omega
  have hq1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hq2 : (2 * r.1 + 2) % 2 = 0 := by omega
  have hq1' : (2 * r.1 + 1) % 2 ≠ 0 := hq1
  have hes0 : (P.edge ⟨2 * r.1, by omega⟩).species
      = P.speciesAt ⟨2 * r.1, by omega⟩ hq0 := P.edge_species_of_even _ hq0
  have hes1 : (P.edge ⟨2 * r.1 + 1, by omega⟩).species
      = P.speciesAt ⟨2 * r.1 + 2, by omega⟩ hq2 := P.edge_species_of_odd _ hq1'
  have her0 : (P.edge ⟨2 * r.1, by omega⟩).reaction
      = (P.reactionAt ⟨2 * r.1 + 1, by omega⟩ hq1').1 := P.edge_reaction_of_even _ hq0
  have her1 : (P.edge ⟨2 * r.1 + 1, by omega⟩).reaction
      = (P.reactionAt ⟨2 * r.1 + 1, by omega⟩ hq1').1 := P.edge_reaction_of_odd _ hq1'
  obtain ⟨β, hβ⟩ := hβ r
  have her1' : (P.edge ⟨2 * r.1 + 1, by omega⟩).reaction
      = (P.edge ⟨2 * r.1, by omega⟩).reaction := her1.trans her0.symm
  have hkey := cPair_of_twoClassEdges_iff_signChange N hsep
    (P.edge ⟨2 * r.1, by omega⟩) (P.edge ⟨2 * r.1 + 1, by omega⟩)
    rfl her1' (hcommon r) (hnf r) β hβ _ _ hes0 hes1 (hneg r) (hpos r)
  unfold TrueSRSSPath.ssCPairAt
  rw [eq_comm, hkey]

/-- **Shinar--Feinberg true-SR strong-concordance theorem.**

Reactant/product separation is required to identify true-SR edge labels with net stoichiometric
coefficients. The hypothesis is necessary; see `CRNT/Examples/TrueSRNetCoeffCounterexample.lean`.
-/
theorem stronglyConcordant_fullyOpen_of_trueSRCriterion
    (N : Network S) (hsep : N.ReactantProductSeparated)
    (hflow : N.ZeroComplexReactionsAreFlows)
    (hSR : N.TrueSRStrongCriterion) :
    N.fullyOpen.StronglyConcordant :=
  -- The Banaji--Craciun determinant argument (`CRNT.Multistationarity.BCFullyOpen`).  The
  -- earlier sign-causality proof stopped at a residue that the in-scope hypotheses could not
  -- exclude; the determinant route needs only conditions (i) and (ii) of the criterion.
  N.stronglyConcordant_fullyOpen_of_trueSRCriterion_bc hsep hflow hSR

/-- For weakly normal/nondegenerate networks, the same SR condition implies strong
concordance of the original network. -/
theorem stronglyConcordant_of_trueSRCriterion_of_weaklyNormal
    (N : Network S) (hsep : N.ReactantProductSeparated) (hwn : N.WeaklyNormal)
    (hflow : N.ZeroComplexReactionsAreFlows)
    (hSR : N.TrueSRStrongCriterion) : N.StronglyConcordant := by
  exact N.stronglyConcordant_of_fullyOpen_of_weaklyNormal hsep hwn
    (N.stronglyConcordant_fullyOpen_of_trueSRCriterion hsep hflow hSR)

/-- In particular this applies to every weakly reversible network. -/
theorem stronglyConcordant_of_trueSRCriterion_of_weaklyReversible
    (N : Network S) (hsep : N.ReactantProductSeparated) (hwr : N.WeaklyReversible)
    (hflow : N.ZeroComplexReactionsAreFlows)
    (hSR : N.TrueSRStrongCriterion) : N.StronglyConcordant :=
  N.stronglyConcordant_of_trueSRCriterion_of_weaklyNormal hsep
    (N.weaklyNormal_of_weaklyReversible hwr) hflow hSR

/-- Strong concordance yields injectivity for two-way weakly monotonic kinetics. -/
theorem injective_of_trueSRCriterion
    (N : Network S) (hsep : N.ReactantProductSeparated) (hwn : N.WeaklyNormal)
    (hflow : N.ZeroComplexReactionsAreFlows)
    (hSR : N.TrueSRStrongCriterion)
    {K : Kinetics N} (hK : K.TwoWayWeaklyMonotonic) : K.Injective :=
  StronglyConcordant.injective_of_twoWayWeaklyMonotonic
    (N.stronglyConcordant_of_trueSRCriterion_of_weaklyNormal hsep hwn hflow hSR) hK

end Network
end CRNT
