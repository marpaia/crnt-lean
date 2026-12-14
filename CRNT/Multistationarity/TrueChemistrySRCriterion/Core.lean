import Mathlib.Logic.Equiv.Fin.Rotate
import CRNT.Multistationarity.TrueChemistrySRGraph
import CRNT.Multistationarity.StrongConcordance
import CRNT.Multistationarity.WeakNormality
import CRNT.Multistationarity.GainPotential
import CRNT.Graph.FiniteSource
import CRNT.Graph.RelPath
import CRNT.Multistationarity.TrueSRSingleSharedEdge
import CRNT.Multistationarity.TrueSRCycleChord
import CRNT.Multistationarity.TrueSRMinimalChord
import CRNT.Multistationarity.TrueSRChordParity
import CRNT.Multistationarity.TrueSREdgePath
import CRNT.Multistationarity.TrueSRGlueCPairs
import CRNT.Multistationarity.TrueSRCycleReverse
import CRNT.Multistationarity.TrueSRNoArcChord
import CRNT.Multistationarity.TrueSRChordExtraction
import CRNT.Multistationarity.TrueSRSpeciesPath
import CRNT.Multistationarity.TrueSRReactionInteriorPath
import CRNT.Multistationarity.TrueSRCPairThirdEdge
import CRNT.Multistationarity.TrueSRDegreeTwoNoSToR
import CRNT.Multistationarity.TrueSRSSGlueCPairs
import CRNT.Multistationarity.TrueSRParityRR
import CRNT.Graph.RelPathWalk
import CRNT.Multistationarity.TrueSRSSArcEven
import CRNT.Multistationarity.BCFullyOpen

/-!
# True-chemistry SR criteria for concordance and strong concordance

This module states the classical orientation-free SR theorem using the chemically
faithful SR graph of `TrueChemistrySRGraph.lean`.

For a reactant/product-separated network, if every e-cycle is an s-cycle and no two e-cycles
have an S-to-R intersection, then its fully open extension is strongly concordant. More
generally the same graphical condition gives strong concordance for a nondegenerate/weakly-normal
network by passing through its fully open extension. Separation is essential: without it, the
SR-graph labels need not equal the net coefficients constrained by the stoichiometric kernel.

The graph-to-sign-causality proof is long and intentionally isolated in one theorem.
-/

namespace CRNT

/-- A directed ear adjoined to an existing vertex set. Its path is simple, has distinct old
endpoints, and has no old interior vertices; `covers_new` says the enlarged vertex set is exactly
the old set together with the ear vertices. -/
structure DirectedEar {V : Type*} (E : V → V → Prop)
    (old new : Finset V) where
  length : ℕ
  path : RelPath E new length
  injective : Function.Injective path.vertex
  endpoints_distinct :
    path.vertex ⟨0, by omega⟩ ≠ path.vertex ⟨length, by omega⟩
  start_mem : path.vertex ⟨0, by omega⟩ ∈ old
  end_mem : path.vertex ⟨length, by omega⟩ ∈ old
  old_subset : old ⊆ new
  interior_new : ∀ i : Fin (length + 1), i.1 ≠ 0 → i.1 ≠ length →
    path.vertex i ∉ old
  covers_new : ∀ v, v ∈ new → v ∈ old ∨ ∃ i : Fin (length + 1), path.vertex i = v

/-- Adding a directed ear to a strongly connected directed subgraph preserves strong
connectivity. The route from an ear vertex to the end follows the ear; the route from the end to
an ear vertex returns to its start through the old strongly connected subgraph. -/
theorem DirectedEar.stronglyConnected {V : Type*} {E : V → V → Prop}
    {old new : Finset V} (D : DirectedEar E old new)
    (hsc : ∀ a ∈ old, ∀ b ∈ old, Relation.ReflTransGen E a b) :
    ∀ a ∈ new, ∀ b ∈ new, Relation.ReflTransGen E a b := by
  let start : V := D.path.vertex ⟨0, by omega⟩
  let finish : V := D.path.vertex ⟨D.length, by omega⟩
  have hpath : Relation.ReflTransGen E start finish := by
    exact relPath_reflTransGen D.path
  have hprefix (i : Fin (D.length + 1)) :
      Relation.ReflTransGen E start (D.path.vertex i) := by
    let Q := D.path.take i.1 (by omega)
    have hQ := relPath_reflTransGen Q
    have hQstart : Q.vertex ⟨0, by omega⟩ = start := by
      change (D.path.take i.1 (by omega)).vertex ⟨0, by omega⟩ = _
      rw [RelPath.take_vertex_zero]
    have hQfinish : Q.vertex ⟨i.1, by omega⟩ = D.path.vertex i := by
      change (D.path.take i.1 (by omega)).vertex ⟨i.1, by omega⟩ = _
      rw [RelPath.take_vertex_last]
    rw [hQstart, hQfinish] at hQ
    exact hQ
  have hsuffix (i : Fin (D.length + 1)) :
      Relation.ReflTransGen E (D.path.vertex i) finish := by
    let Q := D.path.tail i.1 (by omega)
    have hQ := relPath_reflTransGen Q
    have hQstart : Q.vertex ⟨0, by omega⟩ = D.path.vertex i := by
      change (D.path.tail i.1 (by omega)).vertex ⟨0, by omega⟩ = _
      rw [RelPath.tail_vertex]
      exact congrArg D.path.vertex (Fin.ext (by simp))
    have hQfinish : Q.vertex ⟨D.length - i.1, by omega⟩ = finish := by
      change (D.path.tail i.1 (by omega)).vertex ⟨D.length - i.1, by omega⟩ = _
      rw [RelPath.tail_vertex]
      change D.path.vertex ⟨i.1 + (D.length - i.1), by omega⟩ =
        D.path.vertex ⟨D.length, by omega⟩
      apply congrArg D.path.vertex
      have hi : i.1 ≤ D.length := by omega
      have hidx : i.1 + (D.length - i.1) = D.length := by omega
      exact Fin.ext hidx
    rw [hQstart, hQfinish] at hQ
    exact hQ
  have htoFinish (a : V) (ha : a ∈ new) :
      Relation.ReflTransGen E a finish := by
    rcases D.covers_new a ha with haOld | ⟨i, hi⟩
    · have htoStart : Relation.ReflTransGen E a start := hsc a haOld start D.start_mem
      exact htoStart.trans hpath
    · rw [← hi]
      exact hsuffix i
  have hfromFinish (b : V) (hb : b ∈ new) :
      Relation.ReflTransGen E finish b := by
    rcases D.covers_new b hb with hbOld | ⟨i, hi⟩
    · exact hsc finish D.end_mem b hbOld
    · rw [← hi]
      exact (hsc finish D.end_mem start D.start_mem).trans (hprefix i)
  intro a ha b hb
  exact (htoFinish a ha).trans (hfromFinish b hb)

/-- A directed ear in a bipartite relation preserves strong connectivity, and its endpoints are
in the same part exactly when its length is even. This is the first S/R classification step for
an ear extension; excluding mixed-part ears still needs the even-cycle intersection hypothesis. -/
theorem DirectedEar.stronglyConnected_and_bipartite_endpoint_parity
    {A B : Type*} {E : Sum A B → Sum A B → Prop}
    {old new : Finset (Sum A B)} (D : DirectedEar E old new)
    (hsc : ∀ a ∈ old, ∀ b ∈ old, Relation.ReflTransGen E a b)
    (hcrossover : ∀ a b, E a b →
      (match a with | Sum.inl _ => true | Sum.inr _ => false) ≠
        (match b with | Sum.inl _ => true | Sum.inr _ => false)) :
    (∀ a ∈ new, ∀ b ∈ new, Relation.ReflTransGen E a b) ∧
      ((match D.path.vertex ⟨0, by omega⟩ with
        | Sum.inl _ => true | Sum.inr _ => false) =
       (match D.path.vertex ⟨D.length, by omega⟩ with
        | Sum.inl _ => true | Sum.inr _ => false) ↔ D.length % 2 = 0) := by
  constructor
  · exact D.stronglyConnected hsc
  · have hside : ∀ (m : ℕ) (hm : m ≤ D.length),
        (match D.path.vertex ⟨m, by omega⟩ with
          | Sum.inl _ => true | Sum.inr _ => false) =
          if m % 2 = 0 then
            (match D.path.vertex ⟨0, by omega⟩ with
              | Sum.inl _ => true | Sum.inr _ => false)
          else ! (match D.path.vertex ⟨0, by omega⟩ with
              | Sum.inl _ => true | Sum.inr _ => false) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have hmlt : m < D.length := by omega
          have hstep := D.path.step ⟨m, hmlt⟩
          change E (D.path.vertex ⟨m, by omega⟩)
            (D.path.vertex ⟨m + 1, by omega⟩) at hstep
          have hcross := hcrossover _ _ hstep
          have hflip :
              (match D.path.vertex ⟨m + 1, by omega⟩ with
                | Sum.inl _ => true | Sum.inr _ => false) =
              ! (match D.path.vertex ⟨m, by omega⟩ with
                | Sum.inl _ => true | Sum.inr _ => false) := by
            cases hprev : D.path.vertex ⟨m, by omega⟩ <;>
              cases hnext : D.path.vertex ⟨m + 1, by omega⟩ <;>
              simp_all
          rw [hflip, ih (by omega)]
          by_cases heven : m % 2 = 0
          · have hnext : (m + 1) % 2 = 1 := by omega
            simp [heven, hnext]
          · have hodd : m % 2 = 1 := by omega
            have hnext : (m + 1) % 2 = 0 := by omega
            simp [heven, hodd, hnext]
    have hlast := hside D.length le_rfl
    constructor
    · intro heq
      rw [hlast] at heq
      by_cases hpar : D.length % 2 = 0
      · exact hpar
      · cases hstart : (match D.path.vertex ⟨0, by omega⟩ with
            | Sum.inl _ => true | Sum.inr _ => false) <;>
          simp [hpar, hstart] at heq
    · intro hpar
      rw [hlast, hpar]
      rfl

/-- A directed-ear decomposition records a starting subgraph and a finite sequence of ear
extensions. Existence of such a decomposition is a separate graph-theoretic theorem; this
inductive witness exposes the strong-connectivity induction used after the decomposition is
constructed. -/
inductive DirectedEarDecomposition {V : Type*} (E : V → V → Prop)
    (base : Finset V) : Finset V → Prop where
  | refl : DirectedEarDecomposition E base base
  | add {old new : Finset V} : DirectedEarDecomposition E base old →
      DirectedEar E old new → DirectedEarDecomposition E base new

/-- Strong connectivity propagates through every stage of a directed-ear decomposition. -/
theorem stronglyConnected_of_directedEarDecomposition {V : Type*} {E : V → V → Prop}
    {base final : Finset V}
    (hbase : ∀ a ∈ base, ∀ b ∈ base, Relation.ReflTransGen E a b)
    (D : DirectedEarDecomposition E base final) :
    ∀ a ∈ final, ∀ b ∈ final, Relation.ReflTransGen E a b := by
  induction D with
  | refl => exact hbase
  | @add old new previous ear ih => exact ear.stronglyConnected ih


/-- A finite directed subgraph of an ambient relation.  Keeping its edge relation explicit is
needed to distinguish a genuine ear from a path that reuses an old edge. -/
structure DirectedSubgraph {V : Type*} (E : V → V → Prop) where
  vertexSet : Finset V
  edge : V → V → Prop
  edge_in_ambient : ∀ {a b}, edge a b → E a b
  edge_src_mem : ∀ {a b}, edge a b → a ∈ vertexSet
  edge_tgt_mem : ∀ {a b}, edge a b → b ∈ vertexSet

/-- An ear extension records both old and new directed edges.  Its path is simple, has distinct
old endpoints, has no old interior vertices, and every ear edge is fresh in the old subgraph. -/
structure DirectedEarExtension {V : Type*} {E : V → V → Prop}
    (old : DirectedSubgraph E) (new : Finset V) where
  length : ℕ
  path : RelPath E new length
  injective : Function.Injective path.vertex
  endpoints_distinct :
    path.vertex ⟨0, by omega⟩ ≠ path.vertex ⟨length, by omega⟩
  start_mem : path.vertex ⟨0, by omega⟩ ∈ old.vertexSet
  end_mem : path.vertex ⟨length, by omega⟩ ∈ old.vertexSet
  old_subset : old.vertexSet ⊆ new
  interior_new : ∀ i : Fin (length + 1), i.1 ≠ 0 → i.1 ≠ length →
    path.vertex i ∉ old.vertexSet
  edge_fresh : ∀ i : Fin length,
    ¬ old.edge (path.vertex (Fin.castSucc i)) (path.vertex i.succ)
  covers_new : ∀ v, v ∈ new → v ∈ old.vertexSet ∨
    ∃ i : Fin (length + 1), path.vertex i = v

/-- The edge relation after adjoining an ear is exactly the old edges plus its path edges. -/
def DirectedEarExtension.edge {V : Type*} {E : V → V → Prop}
    {old : DirectedSubgraph E} {new : Finset V}
    (D : DirectedEarExtension old new) (a b : V) : Prop :=
  old.edge a b ∨ ∃ i : Fin D.length,
    D.path.vertex (Fin.castSucc i) = a ∧ D.path.vertex i.succ = b

/-- Adjoining a directed ear gives a subgraph of the same ambient relation. -/
def DirectedEarExtension.toSubgraph {V : Type*} {E : V → V → Prop}
    {old : DirectedSubgraph E} {new : Finset V}
    (D : DirectedEarExtension old new) : DirectedSubgraph E where
  vertexSet := new
  edge := D.edge
  edge_in_ambient := by
    intro a b h
    rcases h with hold | ⟨i, ha, hb⟩
    · exact old.edge_in_ambient hold
    · have hstep := D.path.step i
      rw [← ha, ← hb]
      exact hstep
  edge_src_mem := by
    intro a b h
    rcases h with hold | ⟨i, ha, hb⟩
    · exact D.old_subset (old.edge_src_mem hold)
    · rw [← ha]
      exact D.path.mem _
  edge_tgt_mem := by
    intro a b h
    rcases h with hold | ⟨i, ha, hb⟩
    · exact D.old_subset (old.edge_tgt_mem hold)
    · rw [← hb]
      exact D.path.mem _

/-- Forgetting which edges were old turns an edge-aware extension into a directed ear in the
adjoined subgraph. -/
def DirectedEarExtension.toDirectedEar {V : Type*} {E : V → V → Prop}
    {old : DirectedSubgraph E} {new : Finset V}
    (D : DirectedEarExtension old new) :
    DirectedEar D.edge old.vertexSet new where
  length := D.length
  path := {
    vertex := D.path.vertex
    mem := D.path.mem
    step := by
      intro i
      exact Or.inr ⟨i, rfl, rfl⟩
  }
  injective := D.injective
  endpoints_distinct := D.endpoints_distinct
  start_mem := D.start_mem
  end_mem := D.end_mem
  old_subset := D.old_subset
  interior_new := D.interior_new
  covers_new := D.covers_new

/-- Strong connectivity survives adjoining an ear, when connectivity in the old graph is
witnessed using only old edges. -/
theorem DirectedEarExtension.stronglyConnected {V : Type*} {E : V → V → Prop}
    {old : DirectedSubgraph E} {new : Finset V}
    (D : DirectedEarExtension old new)
    (hsc : ∀ a ∈ old.vertexSet, ∀ b ∈ old.vertexSet,
      Relation.ReflTransGen old.edge a b) :
    ∀ a ∈ new, ∀ b ∈ new, Relation.ReflTransGen D.edge a b := by
  have hsc' : ∀ a ∈ old.vertexSet, ∀ b ∈ old.vertexSet,
      Relation.ReflTransGen D.edge a b := by
    intro a ha b hb
    have lift : ∀ {x y}, Relation.ReflTransGen old.edge x y →
        Relation.ReflTransGen D.edge x y := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v hprev hedge ih =>
          exact Relation.ReflTransGen.tail ih (Or.inl hedge)
    exact lift (hsc a ha b hb)
  exact D.toDirectedEar.stronglyConnected hsc'


/-- A simple directed path whose endpoints lie in an old subgraph and whose interior avoids its
vertices defines a genuine ear extension.  Freshness follows from the endpoint membership
recorded by `DirectedSubgraph`: every path edge touches an interior vertex. -/
noncomputable def DirectedEarExtension.ofRelPath {V : Type*} [DecidableEq V]
    {E : V → V → Prop} (old : DirectedSubgraph E) {base : Finset V} {k : ℕ}
    (P : RelPath E base k) (hinj : Function.Injective P.vertex)
    (hk : 2 ≤ k)
    (hendpoints : P.vertex ⟨0, by omega⟩ ≠ P.vertex ⟨k, by omega⟩)
    (hstart : P.vertex ⟨0, by omega⟩ ∈ old.vertexSet)
    (hend : P.vertex ⟨k, by omega⟩ ∈ old.vertexSet)
    (hint : ∀ i : Fin (k + 1), i.1 ≠ 0 → i.1 ≠ k →
      P.vertex i ∉ old.vertexSet) :
    DirectedEarExtension old (old.vertexSet ∪ Finset.univ.image P.vertex) where
  length := k
  path := {
    vertex := P.vertex
    mem := by
      intro i
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    step := P.step
  }
  injective := hinj
  endpoints_distinct := hendpoints
  start_mem := hstart
  end_mem := hend
  old_subset := Finset.subset_union_left
  interior_new := hint
  edge_fresh := by
    intro i hedge
    have hsrc := old.edge_src_mem hedge
    have htgt := old.edge_tgt_mem hedge
    by_cases hi0 : i.1 = 0
    · have hs0 : i.succ.1 ≠ 0 := by
        simp only [Fin.val_succ]
        omega
      have hsk : i.succ.1 ≠ k := by
        simp only [Fin.val_succ]
        have hi := i.isLt
        omega
      exact hint i.succ hs0 hsk htgt
    · have hs0 : (Fin.castSucc i).1 ≠ 0 := by
        simpa using hi0
      have hsk : (Fin.castSucc i).1 ≠ k := by
        simpa using Nat.ne_of_lt i.isLt
      exact hint (Fin.castSucc i) hs0 hsk hsrc
  covers_new := by
    intro v hv
    rcases Finset.mem_union.mp hv with hold | hpath
    · exact Or.inl hold
    · rcases Finset.mem_image.mp hpath with ⟨i, _, hi⟩
      exact Or.inr ⟨i, hi⟩


namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Side condition repairing the true-chemistry SR criterion when the original network
already contains reactions incident to the zero complex.  Such a channel must literally be one of
the singleton inflow/outflow channels added by `fullyOpen`; otherwise omitting it from the true SR
graph can hide a genuine sign-causality edge. -/
def ZeroComplexReactionsAreFlows (N : Network S) : Prop :=
  ∀ r, N.IsFlowChannel r →
    (∃ s : S, N.reaction r = inflowReaction s) ∨
    (∃ s : S, N.reaction r = outflowReaction s)

private def liftTrueReaction (N : Network S) : N.TrueReaction → N.fullyOpen.TrueReaction :=
  Quotient.map Sum.inl (by
    intro r q h
    exact h)

private theorem liftTrueReaction_mk (N : Network S) (r : N.R) :
    liftTrueReaction N (N.trueReaction r) = N.fullyOpen.trueReaction (Sum.inl r) := rfl

private theorem internal_liftTrueReaction (N : Network S) {ρ : N.TrueReaction}
    (hρ : TrueReaction.Internal N ρ) :
    TrueReaction.Internal N.fullyOpen (liftTrueReaction N ρ) := by
  induction ρ using Quotient.inductionOn with
  | _ r =>
    exact hρ

private theorem liftTrueReaction_injective (N : Network S) :
    Function.Injective (liftTrueReaction N) := by
  intro ρ σ h
  induction ρ using Quotient.inductionOn with
  | _ r =>
    induction σ using Quotient.inductionOn with
    | _ q =>
      apply Quotient.sound
      have hf : N.fullyOpen.SameTrueReaction (Sum.inl r) (Sum.inl q) := Quotient.exact h
      exact hf

private theorem internalFullyOpen_exists_original (N : Network S)
    (ρ : N.fullyOpen.InternalTrueReaction) :
    ∃ r : N.R, N.fullyOpen.trueReaction (Sum.inl r) = ρ.1 := by
  rcases Quotient.exists_rep ρ.1 with ⟨q, hq⟩
  have hi : TrueReaction.Internal N.fullyOpen (N.fullyOpen.trueReaction q) := by
    change TrueReaction.Internal N.fullyOpen (Quotient.mk N.fullyOpen.trueReactionSetoid q)
    rw [hq]
    exact ρ.2
  rcases q with r | q
  · exact ⟨r, hq⟩
  · rcases q with s | s
    · exfalso
      apply hi
      exact Or.inl rfl
    · exfalso
      apply hi
      exact Or.inr rfl

private theorem internal_original_of_internal_lift (N : Network S) (r : N.R)
    (h : TrueReaction.Internal N.fullyOpen (N.fullyOpen.trueReaction (Sum.inl r))) :
    TrueReaction.Internal N (N.trueReaction r) := by
  exact h

private noncomputable def internalTrueReactionEquiv (N : Network S) :
    N.InternalTrueReaction ≃ N.fullyOpen.InternalTrueReaction := by
  let f : N.InternalTrueReaction → N.fullyOpen.InternalTrueReaction := fun ρ =>
    ⟨liftTrueReaction N ρ.1, internal_liftTrueReaction N ρ.2⟩
  let g : N.fullyOpen.InternalTrueReaction → N.InternalTrueReaction := fun ρ =>
    let r := Classical.choose (internalFullyOpen_exists_original N ρ)
    ⟨N.trueReaction r, internal_original_of_internal_lift N r (by
      rw [Classical.choose_spec (internalFullyOpen_exists_original N ρ)]
      exact ρ.2)⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · intro ρ
    apply Subtype.ext
    apply liftTrueReaction_injective N
    change liftTrueReaction N (g (f ρ)).1 = liftTrueReaction N ρ.1
    change N.fullyOpen.trueReaction (Sum.inl (Classical.choose (internalFullyOpen_exists_original N (f ρ)))) = liftTrueReaction N ρ.1
    exact Classical.choose_spec (internalFullyOpen_exists_original N (f ρ))
  · intro ρ
    apply Subtype.ext
    change liftTrueReaction N (g ρ).1 = ρ.1
    change N.fullyOpen.trueReaction (Sum.inl (Classical.choose (internalFullyOpen_exists_original N ρ))) = ρ.1
    exact Classical.choose_spec (internalFullyOpen_exists_original N ρ)



private def liftTrueSREdge (N : Network S) (e : N.TrueSREdge) :
    N.fullyOpen.TrueSREdge where
  species := e.species
  reaction := liftTrueReaction N e.reaction
  internal := internal_liftTrueReaction N e.internal
  endpoint := e.endpoint
  representative := Sum.inl e.representative
  representative_class := by
    change N.fullyOpen.trueReaction (Sum.inl e.representative) = liftTrueReaction N e.reaction
    rw [← e.representative_class]
    rfl
  endpoint_is_source_or_target := by
    simpa using e.endpoint_is_source_or_target
  occurs := e.occurs

@[simp] private theorem liftTrueSREdge_species (N : Network S) (e : N.TrueSREdge) :
    (liftTrueSREdge N e).species = e.species := rfl

@[simp] private theorem liftTrueSREdge_endpoint (N : Network S) (e : N.TrueSREdge) :
    (liftTrueSREdge N e).endpoint = e.endpoint := rfl

@[simp] private theorem liftTrueSREdge_reaction (N : Network S) (e : N.TrueSREdge) :
    (liftTrueSREdge N e).reaction = liftTrueReaction N e.reaction := rfl

@[simp] private theorem liftTrueSREdge_coeff (N : Network S) (e : N.TrueSREdge) :
    (liftTrueSREdge N e).coeff = e.coeff := rfl

private theorem liftTrueSREdge_sameIncidence_iff (N : Network S) (e f : N.TrueSREdge) :
    (liftTrueSREdge N e).SameIncidence (liftTrueSREdge N f) ↔ e.SameIncidence f := by
  simp only [TrueSREdge.SameIncidence, liftTrueSREdge_species, liftTrueSREdge_reaction,
    liftTrueSREdge_endpoint]
  constructor
  · rintro ⟨hs, hr, he⟩
    exact ⟨hs, liftTrueReaction_injective N hr, he⟩
  · rintro ⟨hs, hr, he⟩
    exact ⟨hs, congrArg (liftTrueReaction N) hr, he⟩

private theorem liftTrueSREdge_shareVertex_iff (N : Network S) (e f : N.TrueSREdge) :
    (liftTrueSREdge N e).ShareVertex (liftTrueSREdge N f) ↔ e.ShareVertex f := by
  simp only [TrueSREdge.ShareVertex, liftTrueSREdge_species, liftTrueSREdge_reaction]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (liftTrueReaction_injective N h)
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg (liftTrueReaction N) h)

private noncomputable def liftTrueSRVertex (N : Network S) :
    N.TrueSRVertex → N.fullyOpen.TrueSRVertex
  | Sum.inl s => Sum.inl s
  | Sum.inr ρ => Sum.inr (internalTrueReactionEquiv N ρ)

private theorem liftTrueSRVertex_injective (N : Network S) :
    Function.Injective (liftTrueSRVertex N) := by
  intro u v h
  rcases u with s | ρ <;> rcases v with t | σ
  · cases h
    rfl
  · simp [liftTrueSRVertex] at h
  · simp [liftTrueSRVertex] at h
  · simp only [liftTrueSRVertex, Sum.inr.injEq] at h
    exact congrArg Sum.inr ((internalTrueReactionEquiv N).injective h)

private theorem liftTrueSREdge_connects (N : Network S) (e : N.TrueSREdge)
    (u v : N.TrueSRVertex) (h : e.Connects u v) :
    (liftTrueSREdge N e).Connects (liftTrueSRVertex N u) (liftTrueSRVertex N v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private def liftTrueSRCycle (N : Network S) {n : ℕ} (C : N.TrueSRCycle n) :
    N.fullyOpen.TrueSRCycle n where
  nontrivial := C.nontrivial
  species := C.species
  reaction := fun i => liftTrueReaction N (C.reaction i)
  leftEdge := fun i => liftTrueSREdge N (C.leftEdge i)
  rightEdge := fun i => liftTrueSREdge N (C.rightEdge i)
  left_species := C.left_species
  left_reaction := by intro i; exact congrArg (liftTrueReaction N) (C.left_reaction i)
  right_species := C.right_species
  right_reaction := by intro i; exact congrArg (liftTrueReaction N) (C.right_reaction i)
  species_injective := C.species_injective
  reaction_injective := by
    intro i j h
    exact C.reaction_injective (liftTrueReaction_injective N h)

private theorem liftTrueSRCycle_isCPair (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) (i : Fin n) :
    (liftTrueSRCycle N C).isCPair i ↔ C.isCPair i := by
  rfl

private theorem liftTrueSRCycle_numCPairs (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) :
    (liftTrueSRCycle N C).numCPairs = C.numCPairs := by
  rfl

private theorem liftTrueSRCycle_even_iff (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) :
    (liftTrueSRCycle N C).Even ↔ C.Even := by
  rw [TrueSRCycle.Even, TrueSRCycle.Even, liftTrueSRCycle_numCPairs]

private theorem liftTrueSRCycle_sCycle_iff (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) :
    (liftTrueSRCycle N C).SCycle ↔ C.SCycle := by
  simp [TrueSRCycle.SCycle, liftTrueSRCycle, liftTrueSREdge, TrueSREdge.coeff]

/-- The net-coefficient s-cycle condition transfers across the fully open lift, exactly as the
label version does.  Needed if the criterion is ever read with `SCycleNet`; proved now because
it is independent of that decision. -/
private theorem liftTrueSRCycle_sCycleNet_iff (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) :
    (liftTrueSRCycle N C).SCycleNet ↔ C.SCycleNet := by
  simp [TrueSRCycle.SCycleNet, liftTrueSRCycle, liftTrueSREdge, TrueSREdge.netCoeff]

private theorem containsEdge_lift (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) (e : N.TrueSREdge) (h : C.ContainsEdge e) :
    (liftTrueSRCycle N C).ContainsEdge (liftTrueSREdge N e) := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, (liftTrueSREdge_sameIncidence_iff N e (C.leftEdge i)).2 hi⟩
  · exact Or.inr ⟨i, (liftTrueSREdge_sameIncidence_iff N e (C.rightEdge i)).2 hi⟩



private theorem fullyOpenEdge_rep_not_flow (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    ¬ N.fullyOpen.IsFlowChannel e.representative := by
  change TrueReaction.Internal N.fullyOpen (N.fullyOpen.trueReaction e.representative)
  rw [e.representative_class]
  exact e.internal

private theorem fullyOpenEdge_rep_exists_original (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    ∃ r : N.R, e.representative = Sum.inl r := by
  have hnf := fullyOpenEdge_rep_not_flow N e
  cases hrep : e.representative with
  | inl r => exact ⟨r, rfl⟩
  | inr q =>
      cases q with
      | inl s =>
          exfalso
          apply hnf
          simp [hrep, Network.IsFlowChannel, inflowReaction]
      | inr s =>
          exfalso
          apply hnf
          simp [hrep, Network.IsFlowChannel, outflowReaction]

private noncomputable def lowerTrueSREdge (N : Network S)
    (e : N.fullyOpen.TrueSREdge) : N.TrueSREdge := by
  let ρ : N.InternalTrueReaction :=
    (internalTrueReactionEquiv N).symm ⟨e.reaction, e.internal⟩
  let r : N.R := Classical.choose (fullyOpenEdge_rep_exists_original N e)
  have hr : e.representative = Sum.inl r :=
    Classical.choose_spec (fullyOpenEdge_rep_exists_original N e)
  refine {
    species := e.species
    reaction := ρ.1
    internal := ρ.2
    endpoint := e.endpoint
    representative := r
    representative_class := ?_
    endpoint_is_source_or_target := ?_
    occurs := e.occurs }
  · apply liftTrueReaction_injective N
    have hρ : liftTrueReaction N ρ.1 = e.reaction := by
      have heq := (internalTrueReactionEquiv N).apply_symm_apply ⟨e.reaction, e.internal⟩
      exact congrArg Subtype.val heq
    rw [hρ]
    change N.fullyOpen.trueReaction (Sum.inl r) = e.reaction
    rw [← hr]
    exact e.representative_class
  · have h := e.endpoint_is_source_or_target
    rw [hr] at h
    simpa using h

@[simp] private theorem lowerTrueSREdge_species (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).species = e.species := rfl

@[simp] private theorem lowerTrueSREdge_endpoint (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).endpoint = e.endpoint := rfl

@[simp] private theorem lowerTrueSREdge_coeff (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).coeff = e.coeff := rfl

private theorem lift_lowerTrueSREdge_reaction (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    liftTrueReaction N (lowerTrueSREdge N e).reaction = e.reaction := by
  let ρ : N.InternalTrueReaction :=
    (internalTrueReactionEquiv N).symm ⟨e.reaction, e.internal⟩
  change liftTrueReaction N ρ.1 = e.reaction
  have heq := (internalTrueReactionEquiv N).apply_symm_apply ⟨e.reaction, e.internal⟩
  exact congrArg Subtype.val heq

private theorem lowerTrueSREdge_sameIncidence_iff (N : Network S)
    (e f : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).SameIncidence (lowerTrueSREdge N f) ↔
      e.SameIncidence f := by
  simp only [TrueSREdge.SameIncidence, lowerTrueSREdge_species, lowerTrueSREdge_endpoint]
  constructor
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    have := congrArg (liftTrueReaction N) hr
    simpa [lift_lowerTrueSREdge_reaction] using this
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    apply liftTrueReaction_injective N
    rw [lift_lowerTrueSREdge_reaction, lift_lowerTrueSREdge_reaction]
    exact hr

private theorem lowerTrueSREdge_shareVertex_iff (N : Network S)
    (e f : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).ShareVertex (lowerTrueSREdge N f) ↔
      e.ShareVertex f := by
  simp only [TrueSREdge.ShareVertex, lowerTrueSREdge_species]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · right
      have := congrArg (liftTrueReaction N) h
      simpa [lift_lowerTrueSREdge_reaction] using this
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · right
      apply liftTrueReaction_injective N
      rw [lift_lowerTrueSREdge_reaction, lift_lowerTrueSREdge_reaction]
      exact h

private theorem edge_sameIncidence_lift_lower (N : Network S)
    (e : N.fullyOpen.TrueSREdge) :
    e.SameIncidence (liftTrueSREdge N (lowerTrueSREdge N e)) := by
  refine ⟨rfl, ?_, rfl⟩
  symm
  exact lift_lowerTrueSREdge_reaction N e

private noncomputable def lowerTrueSRVertex (N : Network S) :
    N.fullyOpen.TrueSRVertex → N.TrueSRVertex
  | Sum.inl s => Sum.inl s
  | Sum.inr ρ => Sum.inr ((internalTrueReactionEquiv N).symm ρ)

private theorem lowerTrueSRVertex_injective (N : Network S) :
    Function.Injective (lowerTrueSRVertex N) := by
  intro u v h
  rcases u with s | ρ <;> rcases v with t | σ
  · cases h
    rfl
  · simp [lowerTrueSRVertex] at h
  · simp [lowerTrueSRVertex] at h
  · simp only [lowerTrueSRVertex, Sum.inr.injEq] at h
    exact congrArg Sum.inr ((internalTrueReactionEquiv N).symm.injective h)

private theorem lower_liftTrueSRVertex (N : Network S) (u : N.TrueSRVertex) :
    lowerTrueSRVertex N (liftTrueSRVertex N u) = u := by
  rcases u with s | ρ
  · rfl
  · simp [liftTrueSRVertex, lowerTrueSRVertex]

private theorem lift_lowerTrueSRVertex (N : Network S) (u : N.fullyOpen.TrueSRVertex) :
    liftTrueSRVertex N (lowerTrueSRVertex N u) = u := by
  rcases u with s | ρ
  · rfl
  · simp [liftTrueSRVertex, lowerTrueSRVertex]

private theorem lowerTrueSREdge_connects (N : Network S) (e : N.fullyOpen.TrueSREdge)
    (u v : N.fullyOpen.TrueSRVertex) (h : e.Connects u v) :
    (lowerTrueSREdge N e).Connects (lowerTrueSRVertex N u) (lowerTrueSRVertex N v) := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · subst u
    subst v
    exact Or.inl ⟨rfl, rfl⟩
  · subst u
    subst v
    exact Or.inr ⟨rfl, rfl⟩




private theorem cycleReaction_internal {N : Network S} {n : ℕ}
    (C : N.TrueSRCycle n) (i : Fin n) :
    TrueReaction.Internal N (C.reaction i) := by
  rw [← C.left_reaction i]
  exact (C.leftEdge i).internal

private noncomputable def lowerCycleReaction (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (i : Fin n) : N.TrueReaction :=
  ((internalTrueReactionEquiv N).symm
    ⟨C.reaction i, cycleReaction_internal C i⟩).1

private theorem lift_lowerCycleReaction (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (i : Fin n) :
    liftTrueReaction N (lowerCycleReaction N C i) = C.reaction i := by
  have h := (internalTrueReactionEquiv N).apply_symm_apply
    ⟨C.reaction i, cycleReaction_internal C i⟩
  exact congrArg Subtype.val h

private noncomputable def lowerTrueSRCycle (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) : N.TrueSRCycle n where
  nontrivial := C.nontrivial
  species := C.species
  reaction := lowerCycleReaction N C
  leftEdge := fun i => lowerTrueSREdge N (C.leftEdge i)
  rightEdge := fun i => lowerTrueSREdge N (C.rightEdge i)
  left_species := C.left_species
  left_reaction := by
    intro i
    apply liftTrueReaction_injective N
    rw [lift_lowerTrueSREdge_reaction, lift_lowerCycleReaction]
    exact C.left_reaction i
  right_species := C.right_species
  right_reaction := by
    intro i
    apply liftTrueReaction_injective N
    rw [lift_lowerTrueSREdge_reaction, lift_lowerCycleReaction]
    exact C.right_reaction i
  species_injective := C.species_injective
  reaction_injective := by
    intro i j h
    apply C.reaction_injective
    rw [← lift_lowerCycleReaction N C i, ← lift_lowerCycleReaction N C j]
    exact congrArg (liftTrueReaction N) h

private theorem lowerTrueSRCycle_isCPair (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (i : Fin n) :
    (lowerTrueSRCycle N C).isCPair i ↔ C.isCPair i := by
  rfl

private theorem lowerTrueSRCycle_numCPairs (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) :
    (lowerTrueSRCycle N C).numCPairs = C.numCPairs := by
  rfl

private theorem lowerTrueSRCycle_even_iff (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) :
    (lowerTrueSRCycle N C).Even ↔ C.Even := by
  rw [TrueSRCycle.Even, TrueSRCycle.Even, lowerTrueSRCycle_numCPairs]

private theorem lowerTrueSRCycle_sCycle_iff (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) :
    (lowerTrueSRCycle N C).SCycle ↔ C.SCycle := by
  simp [TrueSRCycle.SCycle, lowerTrueSRCycle, lowerTrueSREdge, TrueSREdge.coeff]

/-- Lowering an edge preserves its net coefficient: the chosen original representative has the
same reaction as the fully open one it came from. -/
private theorem lowerTrueSREdge_netCoeff (N : Network S) (e : N.fullyOpen.TrueSREdge) :
    (lowerTrueSREdge N e).netCoeff = e.netCoeff := by
  have hsp : (lowerTrueSREdge N e).species = e.species := rfl
  have hrep : (lowerTrueSREdge N e).representative =
      Classical.choose (fullyOpenEdge_rep_exists_original N e) := rfl
  have hr : e.representative =
      Sum.inl (Classical.choose (fullyOpenEdge_rep_exists_original N e)) :=
    Classical.choose_spec (fullyOpenEdge_rep_exists_original N e)
  have h1 : N.fullyOpen.reaction e.representative =
      N.fullyOpen.reaction
        (Sum.inl (Classical.choose (fullyOpenEdge_rep_exists_original N e))) :=
    congrArg _ hr
  rw [fullyOpen_reaction_inl] at h1
  have hre : N.reaction (lowerTrueSREdge N e).representative =
      N.fullyOpen.reaction e.representative := by
    rw [hrep, h1]
  simp only [TrueSREdge.netCoeff, hsp, hre]

/-- The net-coefficient s-cycle condition transfers back down the fully open lift. -/
private theorem lowerTrueSRCycle_sCycleNet_iff (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) :
    (lowerTrueSRCycle N C).SCycleNet ↔ C.SCycleNet := by
  unfold TrueSRCycle.SCycleNet
  rw [Finset.prod_congr rfl (fun i _ =>
      show ((lowerTrueSRCycle N C).leftEdge i).netCoeff = (C.leftEdge i).netCoeff from by
        simpa [lowerTrueSRCycle] using N.lowerTrueSREdge_netCoeff (C.leftEdge i)),
    Finset.prod_congr rfl (fun i _ =>
      show ((lowerTrueSRCycle N C).rightEdge i).netCoeff = (C.rightEdge i).netCoeff from by
        simpa [lowerTrueSRCycle] using N.lowerTrueSREdge_netCoeff (C.rightEdge i))]

private theorem containsEdge_lower (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (e : N.fullyOpen.TrueSREdge)
    (h : C.ContainsEdge e) :
    (lowerTrueSRCycle N C).ContainsEdge (lowerTrueSREdge N e) := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, (lowerTrueSREdge_sameIncidence_iff N e (C.leftEdge i)).2 hi⟩
  · exact Or.inr ⟨i, (lowerTrueSREdge_sameIncidence_iff N e (C.rightEdge i)).2 hi⟩

private theorem containsEdge_lift_iff_lower (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (e : N.fullyOpen.TrueSREdge) :
    C.ContainsEdge e ↔
      (lowerTrueSRCycle N C).ContainsEdge (lowerTrueSREdge N e) := by
  constructor
  · exact containsEdge_lower N C e
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · left
      refine ⟨i, ?_⟩
      exact (lowerTrueSREdge_sameIncidence_iff N e (C.leftEdge i)).1 hi
    · right
      refine ⟨i, ?_⟩
      exact (lowerTrueSREdge_sameIncidence_iff N e (C.rightEdge i)).1 hi



private theorem full_sameIncidence_lift_iff_lower (N : Network S)
    (e : N.fullyOpen.TrueSREdge) (f : N.TrueSREdge) :
    e.SameIncidence (liftTrueSREdge N f) ↔
      (lowerTrueSREdge N e).SameIncidence f := by
  simp only [TrueSREdge.SameIncidence, liftTrueSREdge_species,
    liftTrueSREdge_reaction, liftTrueSREdge_endpoint,
    lowerTrueSREdge_species, lowerTrueSREdge_endpoint]
  constructor
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    apply liftTrueReaction_injective N
    rw [lift_lowerTrueSREdge_reaction]
    exact hr
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    have h := congrArg (liftTrueReaction N) hr
    rw [lift_lowerTrueSREdge_reaction] at h
    exact h

private theorem lift_sameIncidence_full_iff_lower (N : Network S)
    (f : N.TrueSREdge) (e : N.fullyOpen.TrueSREdge) :
    (liftTrueSREdge N f).SameIncidence e ↔
      f.SameIncidence (lowerTrueSREdge N e) := by
  simp only [TrueSREdge.SameIncidence, liftTrueSREdge_species,
    liftTrueSREdge_reaction, liftTrueSREdge_endpoint,
    lowerTrueSREdge_species, lowerTrueSREdge_endpoint]
  constructor
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    apply liftTrueReaction_injective N
    rw [lift_lowerTrueSREdge_reaction]
    exact hr
  · rintro ⟨hs, hr, he⟩
    refine ⟨hs, ?_, he⟩
    have h := congrArg (liftTrueReaction N) hr
    rw [lift_lowerTrueSREdge_reaction] at h
    exact h

private theorem containsEdge_liftCycle_iff_lowerEdge (N : Network S) {n : ℕ}
    (C : N.TrueSRCycle n) (e : N.fullyOpen.TrueSREdge) :
    (liftTrueSRCycle N C).ContainsEdge e ↔
      C.ContainsEdge (lowerTrueSREdge N e) := by
  constructor
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, (full_sameIncidence_lift_iff_lower N e (C.leftEdge i)).1 hi⟩
    · exact Or.inr ⟨i, (full_sameIncidence_lift_iff_lower N e (C.rightEdge i)).1 hi⟩
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, (full_sameIncidence_lift_iff_lower N e (C.leftEdge i)).2 hi⟩
    · exact Or.inr ⟨i, (full_sameIncidence_lift_iff_lower N e (C.rightEdge i)).2 hi⟩

private theorem containsEdge_lowerCycle_iff_liftEdge (N : Network S) {n : ℕ}
    (C : N.fullyOpen.TrueSRCycle n) (e : N.TrueSREdge) :
    (lowerTrueSRCycle N C).ContainsEdge e ↔
      C.ContainsEdge (liftTrueSREdge N e) := by
  constructor
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, (lift_sameIncidence_full_iff_lower N e (C.leftEdge i)).2 hi⟩
    · exact Or.inr ⟨i, (lift_sameIncidence_full_iff_lower N e (C.rightEdge i)).2 hi⟩
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, (lift_sameIncidence_full_iff_lower N e (C.leftEdge i)).1 hi⟩
    · exact Or.inr ⟨i, (lift_sameIncidence_full_iff_lower N e (C.rightEdge i)).1 hi⟩



private noncomputable def liftSToRIntersection (N : Network S) {m n : ℕ}
    {C : N.TrueSRCycle m} {D : N.TrueSRCycle n}
    (I : C.SToRIntersection D) :
    (liftTrueSRCycle N C).SToRIntersection (liftTrueSRCycle N D) where
  componentCount := I.componentCount
  componentCount_pos := I.componentCount_pos
  componentLength := I.componentLength
  componentLength_pos := I.componentLength_pos
  edge := fun c i => liftTrueSREdge N (I.edge c i)
  vertex := fun c i => liftTrueSRVertex N (I.vertex c i)
  edge_on_C := by
    intro c i
    exact containsEdge_lift N C (I.edge c i) (I.edge_on_C c i)
  edge_on_D := by
    intro c i
    exact containsEdge_lift N D (I.edge c i) (I.edge_on_D c i)
  connects := by
    intro c i
    exact liftTrueSREdge_connects N (I.edge c i)
      (I.vertex c (Fin.castSucc i)) (I.vertex c i.succ) (I.connects c i)
  edge_simple := by
    intro c i j h
    exact I.edge_simple c ((liftTrueSREdge_sameIncidence_iff N _ _).1 h)
  vertex_simple := by
    intro c i j h
    apply I.vertex_simple c
    exact liftTrueSRVertex_injective N h
  starts_at_species := by
    intro c
    rcases I.starts_at_species c with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change liftTrueSRVertex N (I.vertex c 0) = Sum.inl s
    rw [hs]
    rfl
  ends_at_reaction := by
    intro c
    rcases I.ends_at_reaction c with ⟨ρ, hρ⟩
    refine ⟨internalTrueReactionEquiv N ρ, ?_⟩
    change liftTrueSRVertex N (I.vertex c (Fin.last (I.componentLength c))) =
      Sum.inr (internalTrueReactionEquiv N ρ)
    rw [hρ]
    rfl
  covers_common := by
    intro e heC heD
    have hC : C.ContainsEdge (lowerTrueSREdge N e) :=
      (containsEdge_liftCycle_iff_lowerEdge N C e).1 heC
    have hD : D.ContainsEdge (lowerTrueSREdge N e) :=
      (containsEdge_liftCycle_iff_lowerEdge N D e).1 heD
    rcases I.covers_common (lowerTrueSREdge N e) hC hD with ⟨c, i, hi⟩
    exact ⟨c, i, (full_sameIncidence_lift_iff_lower N e (I.edge c i)).2 hi⟩
  components_separated := by
    intro c d hcd i j hshare
    apply I.components_separated hcd i j
    exact (liftTrueSREdge_shareVertex_iff N _ _).1 hshare

private noncomputable def lowerSToRIntersection (N : Network S) {m n : ℕ}
    {C : N.fullyOpen.TrueSRCycle m} {D : N.fullyOpen.TrueSRCycle n}
    (I : C.SToRIntersection D) :
    (lowerTrueSRCycle N C).SToRIntersection (lowerTrueSRCycle N D) where
  componentCount := I.componentCount
  componentCount_pos := I.componentCount_pos
  componentLength := I.componentLength
  componentLength_pos := I.componentLength_pos
  edge := fun c i => lowerTrueSREdge N (I.edge c i)
  vertex := fun c i => lowerTrueSRVertex N (I.vertex c i)
  edge_on_C := by
    intro c i
    exact containsEdge_lower N C (I.edge c i) (I.edge_on_C c i)
  edge_on_D := by
    intro c i
    exact containsEdge_lower N D (I.edge c i) (I.edge_on_D c i)
  connects := by
    intro c i
    exact lowerTrueSREdge_connects N (I.edge c i)
      (I.vertex c (Fin.castSucc i)) (I.vertex c i.succ) (I.connects c i)
  edge_simple := by
    intro c i j h
    exact I.edge_simple c ((lowerTrueSREdge_sameIncidence_iff N _ _).1 h)
  vertex_simple := by
    intro c i j h
    apply I.vertex_simple c
    exact lowerTrueSRVertex_injective N h
  starts_at_species := by
    intro c
    rcases I.starts_at_species c with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change lowerTrueSRVertex N (I.vertex c 0) = Sum.inl s
    rw [hs]
    rfl
  ends_at_reaction := by
    intro c
    rcases I.ends_at_reaction c with ⟨ρ, hρ⟩
    refine ⟨(internalTrueReactionEquiv N).symm ρ, ?_⟩
    change lowerTrueSRVertex N (I.vertex c (Fin.last (I.componentLength c))) =
      Sum.inr ((internalTrueReactionEquiv N).symm ρ)
    rw [hρ]
    rfl
  covers_common := by
    intro e heC heD
    have hC : C.ContainsEdge (liftTrueSREdge N e) :=
      (containsEdge_lowerCycle_iff_liftEdge N C e).1 heC
    have hD : D.ContainsEdge (liftTrueSREdge N e) :=
      (containsEdge_lowerCycle_iff_liftEdge N D e).1 heD
    rcases I.covers_common (liftTrueSREdge N e) hC hD with ⟨c, i, hi⟩
    exact ⟨c, i, (lift_sameIncidence_full_iff_lower N e (I.edge c i)).1 hi⟩
  components_separated := by
    intro c d hcd i j hshare
    apply I.components_separated hcd i j
    exact (lowerTrueSREdge_shareVertex_iff N _ _).1 hshare

/-- The true chemistry of a fully-open extension has the same internal SR data as the
original network.  Flow reactions contribute no true-chemistry vertices. -/
theorem fullyOpen_trueSRCriterion_iff (N : Network S) :
    N.fullyOpen.TrueSRStrongCriterion ↔ N.TrueSRStrongCriterion := by
  constructor
  · rintro ⟨hcycle, hinter⟩
    constructor
    · intro n C hEven
      have hLiftEven : (liftTrueSRCycle N C).Even :=
        (liftTrueSRCycle_even_iff N C).2 hEven
      have hLiftS := hcycle (liftTrueSRCycle N C) hLiftEven
      exact (liftTrueSRCycle_sCycle_iff N C).1 hLiftS
    · intro m n C D hCEven hDEven hI
      apply hinter (liftTrueSRCycle N C) (liftTrueSRCycle N D)
        ((liftTrueSRCycle_even_iff N C).2 hCEven)
        ((liftTrueSRCycle_even_iff N D).2 hDEven)
      rcases hI with ⟨I⟩
      exact ⟨liftSToRIntersection N I⟩
  · rintro ⟨hcycle, hinter⟩
    constructor
    · intro n C hEven
      have hLowEven : (lowerTrueSRCycle N C).Even :=
        (lowerTrueSRCycle_even_iff N C).2 hEven
      have hLowS := hcycle (lowerTrueSRCycle N C) hLowEven
      exact (lowerTrueSRCycle_sCycle_iff N C).1 hLowS
    · intro m n C D hCEven hDEven hI
      apply hinter (lowerTrueSRCycle N C) (lowerTrueSRCycle N D)
        ((lowerTrueSRCycle_even_iff N C).2 hCEven)
        ((lowerTrueSRCycle_even_iff N D).2 hDEven)
      rcases hI with ⟨I⟩
      exact ⟨lowerSToRIntersection N I⟩



end Network
end CRNT
