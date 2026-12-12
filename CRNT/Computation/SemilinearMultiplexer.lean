import CRNT.Computation.SemilinearPredicates

/-!
# Chen–Doty–Soloveichik 4-Reaction Conditional Multiplexer (Leaf C2)

This module formalizes the 4-reaction conditional multiplexer of Chen–Doty–Soloveichik
(*Deterministic function computation with chemical reaction networks*, Natural Computing 13, 2014,
§3.2): given a CRN `N_P` that stably decides a predicate `P` (dual-rail `(p₀, p₁)`), and two
output-oblivious CRNs `N_f`, `N_g` that stably compute `f` and `g` (e.g. `affineCRN`, `divCRN`,
`minCRN`), the combined network `iteCRN` stably computes `fun x => if P x then f x else g x`.
-/

namespace CRNT
namespace Computation

/-- A network `N` is **output-nonconsuming** for output species `o` when no reaction consumes `o`.
(Every `affineCRN`, `divCRN`, and `minCRN` satisfies this property.) -/
def OutputNonConsuming {S : Type} [DecidableEq S] [Fintype S] (N : Network S) (o : S) : Prop :=
  ∀ r : N.R, (N.reaction r).source o = 0

/-- Species of the 4-reaction CDS multiplexer `iteCRN`:
- `Sum.inl (Sum.inl s)` : predicate species `S_P`
- `Sum.inl (Sum.inr (Sum.inl s))` : `f`-branch species `S_f`
- `Sum.inl (Sum.inr (Sum.inr s))` : `g`-branch species `S_g`
- `Sum.inr 0` : `o_f'` (transferred `f`-output)
- `Sum.inr 1` : `o_g'` (transferred `g`-output)
- `Sum.inr 2` : `Y` (combined output) -/
abbrev IteSpecies (S_P S_f S_g : Type) := (S_P ⊕ (S_f ⊕ S_g)) ⊕ Fin 3

/-- The 4-reaction CDS conditional multiplexer network:
- `0` : `p₁ + o_f → p₁ + o_f' + Y`
- `1` : `p₀ + o_f' + Y → p₀ + o_f`
- `2` : `p₀ + o_g → p₀ + o_g' + Y`
- `3` : `p₁ + o_g' + Y → p₁ + o_g` -/
def iteCRN {S_P S_f S_g : Type} [DecidableEq S_P] [Fintype S_P]
    [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    (N_P : Network S_P) (N_f : Network S_f) (N_g : Network S_g)
    (p₀ p₁ : S_P) (o_f : S_f) (o_g : S_g) :
    Network (IteSpecies S_P S_f S_g) where
  R := (N_P.R ⊕ (N_f.R ⊕ N_g.R)) ⊕ Fin 4
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun
    | Sum.inl (Sum.inl r) =>
      { source := fun
          | Sum.inl (Sum.inl s) => (N_P.reaction r).source s
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s) => (N_P.reaction r).target s
          | _ => 0 }
    | Sum.inl (Sum.inr (Sum.inl r)) =>
      { source := fun
          | Sum.inl (Sum.inr (Sum.inl s)) => (N_f.reaction r).source s
          | _ => 0
        target := fun
          | Sum.inl (Sum.inr (Sum.inl s)) => (N_f.reaction r).target s
          | _ => 0 }
    | Sum.inl (Sum.inr (Sum.inr r)) =>
      { source := fun
          | Sum.inl (Sum.inr (Sum.inr s)) => (N_g.reaction r).source s
          | _ => 0
        target := fun
          | Sum.inl (Sum.inr (Sum.inr s)) => (N_g.reaction r).target s
          | _ => 0 }
    | Sum.inr 0 => -- `p₁ + o_f → p₁ + o_f' + Y`
      { source := fun
          | Sum.inl (Sum.inl s) => if s = p₁ then 1 else 0
          | Sum.inl (Sum.inr (Sum.inl s)) => if s = o_f then 1 else 0
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s) => if s = p₁ then 1 else 0
          | Sum.inr 0 => 1
          | Sum.inr 2 => 1
          | _ => 0 }
    | Sum.inr 1 => -- `p₀ + o_f' + Y → p₀ + o_f`
      { source := fun
          | Sum.inl (Sum.inl s) => if s = p₀ then 1 else 0
          | Sum.inr 0 => 1
          | Sum.inr 2 => 1
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s) => if s = p₀ then 1 else 0
          | Sum.inl (Sum.inr (Sum.inl s)) => if s = o_f then 1 else 0
          | _ => 0 }
    | Sum.inr 2 => -- `p₀ + o_g → p₀ + o_g' + Y`
      { source := fun
          | Sum.inl (Sum.inl s) => if s = p₀ then 1 else 0
          | Sum.inl (Sum.inr (Sum.inr s)) => if s = o_g then 1 else 0
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s) => if s = p₀ then 1 else 0
          | Sum.inr 1 => 1
          | Sum.inr 2 => 1
          | _ => 0 }
    | Sum.inr 3 => -- `p₁ + o_g' + Y → p₁ + o_g`
      { source := fun
          | Sum.inl (Sum.inl s) => if s = p₁ then 1 else 0
          | Sum.inr 1 => 1
          | Sum.inr 2 => 1
          | _ => 0
        target := fun
          | Sum.inl (Sum.inl s) => if s = p₁ then 1 else 0
          | Sum.inl (Sum.inr (Sum.inr s)) => if s = o_g then 1 else 0
          | _ => 0 }

/-- Initial configuration for `iteCRN`. -/
def iteInit {S_P S_f S_g : Type} {α : Type*}
    (init_P : α → Config S_P) (init_f : α → Config S_f) (init_g : α → Config S_g)
    (x : α) : Config (IteSpecies S_P S_f S_g)
  | Sum.inl (Sum.inl s) => init_P x s
  | Sum.inl (Sum.inr (Sum.inl s)) => init_f x s
  | Sum.inl (Sum.inr (Sum.inr s)) => init_g x s
  | Sum.inr _ => 0

private def iteProjP {S_P S_f S_g : Type} (c : Config (IteSpecies S_P S_f S_g)) : Config S_P :=
  fun s => c (Sum.inl (Sum.inl s))

private def iteShadowF {S_P S_f S_g : Type} [DecidableEq S_f] (o_f : S_f)
    (c : Config (IteSpecies S_P S_f S_g)) : Config S_f :=
  fun s => if s = o_f then c (Sum.inl (Sum.inr (Sum.inl o_f))) + c (Sum.inr 0)
    else c (Sum.inl (Sum.inr (Sum.inl s)))

private def iteShadowG {S_P S_f S_g : Type} [DecidableEq S_g] (o_g : S_g)
    (c : Config (IteSpecies S_P S_f S_g)) : Config S_g :=
  fun s => if s = o_g then c (Sum.inl (Sum.inr (Sum.inr o_g))) + c (Sum.inr 1)
    else c (Sum.inl (Sum.inr (Sum.inr s)))

private theorem iteCRN_proj_reach {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    (N_P : Network S_P) (N_f : Network S_f) (N_g : Network S_g)
    (p₀ p₁ : S_P) (o_f : S_f) (o_g : S_g)
    (hf_nc : OutputNonConsuming N_f o_f) (hg_nc : OutputNonConsuming N_g o_g)
    {c c' : Config (IteSpecies S_P S_f S_g)}
    (hY : c (Sum.inr 2) = c (Sum.inr 0) + c (Sum.inr 1))
    (h : Reach (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) c c') :
    Reach N_P (iteProjP c) (iteProjP c') ∧
    Reach N_f (iteShadowF o_f c) (iteShadowF o_f c') ∧
    Reach N_g (iteShadowG o_g c) (iteShadowG o_g c') ∧
    c' (Sum.inr 2) = c' (Sum.inr 0) + c' (Sum.inr 1) := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hY⟩
  | @tail b d _ hstep ih =>
    obtain ⟨r, happ, rfl⟩ := hstep
    rcases r with (rP | (rf | rg)) | k
    · have happP : Applicable N_P rP (iteProjP b) := fun s => happ (Sum.inl (Sum.inl s))
      have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inl rP)) b) =
          fire N_P rP (iteProjP b) := by funext s; simp [iteProjP, fire, iteCRN]
      have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inl rP)) b) =
          iteShadowF o_f b := by funext s; by_cases hs : s = o_f <;> simp [iteShadowF, fire, iteCRN, hs]
      have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inl rP)) b) =
          iteShadowG o_g b := by funext s; by_cases hs : s = o_g <;> simp [iteShadowG, fire, iteCRN, hs]
      refine ⟨ih.1.tail ⟨rP, happP, hpP⟩, hpF ▸ ih.2.1, hpG ▸ ih.2.2.1, ?_⟩
      simpa [fire, iteCRN] using ih.2.2.2
    · have happF : Applicable N_f rf (iteShadowF o_f b) := by
        intro s
        by_cases hs : s = o_f
        · subst s; simp [hf_nc rf]
        · simpa [iteShadowF, hs, iteCRN] using happ (Sum.inl (Sum.inr (Sum.inl s)))
      have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inl rf))) b) =
          iteProjP b := by funext s; simp [iteProjP, fire, iteCRN]
      have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inl rf))) b) =
          fire N_f rf (iteShadowF o_f b) := by
        funext s; by_cases hs : s = o_f
        · subst s; simp [iteShadowF, fire, iteCRN, hf_nc rf]; omega
        · simp [iteShadowF, fire, iteCRN, hs]
      have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inl rf))) b) =
          iteShadowG o_g b := by funext s; by_cases hs : s = o_g <;> simp [iteShadowG, fire, iteCRN, hs]
      refine ⟨hpP ▸ ih.1, ih.2.1.tail ⟨rf, happF, hpF⟩, hpG ▸ ih.2.2.1, ?_⟩
      simpa [fire, iteCRN] using ih.2.2.2
    · have happG : Applicable N_g rg (iteShadowG o_g b) := by
        intro s
        by_cases hs : s = o_g
        · subst s; simp [hg_nc rg]
        · simpa [iteShadowG, hs, iteCRN] using happ (Sum.inl (Sum.inr (Sum.inr s)))
      have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inr rg))) b) =
          iteProjP b := by funext s; simp [iteProjP, fire, iteCRN]
      have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inr rg))) b) =
          iteShadowF o_f b := by funext s; by_cases hs : s = o_f <;> simp [iteShadowF, fire, iteCRN, hs]
      have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inr rg))) b) =
          fire N_g rg (iteShadowG o_g b) := by
        funext s; by_cases hs : s = o_g
        · subst s; simp [iteShadowG, fire, iteCRN, hg_nc rg]; omega
        · simp [iteShadowG, fire, iteCRN, hs]
      refine ⟨hpP ▸ ih.1, hpF ▸ ih.2.1, ih.2.2.1.tail ⟨rg, happG, hpG⟩, ?_⟩
      simpa [fire, iteCRN] using ih.2.2.2
    · fin_cases k
      · -- `0`: `p₁ + o_f → p₁ + o_f' + Y`
        have hp1 : 1 ≤ b (Sum.inl (Sum.inl p₁)) := by simpa [iteCRN] using happ (Sum.inl (Sum.inl p₁))
        have hof : 1 ≤ b (Sum.inl (Sum.inr (Sum.inl o_f))) := by
          simpa [iteCRN] using happ (Sum.inl (Sum.inr (Sum.inl o_f)))
        have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 0) b) = iteProjP b := by
          funext s; by_cases hs : s = p₁
          · subst s; simp [iteProjP, fire, iteCRN]; omega
          · simp [iteProjP, fire, iteCRN, hs]
        have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 0) b) =
            iteShadowF o_f b := by
          funext s; by_cases hs : s = o_f
          · subst s; simp [iteShadowF, fire, iteCRN]; omega
          · simp [iteShadowF, fire, iteCRN, hs]
        have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 0) b) =
            iteShadowG o_g b := by
          funext s; by_cases hs : s = o_g <;> simp [iteShadowG, fire, iteCRN, hs]
        refine ⟨hpP ▸ ih.1, hpF ▸ ih.2.1, hpG ▸ ih.2.2.1, ?_⟩
        simp only [fire, iteCRN]; omega
      · -- `1`: `p₀ + o_f' + Y → p₀ + o_f`
        have hp0 : 1 ≤ b (Sum.inl (Sum.inl p₀)) := by simpa [iteCRN] using happ (Sum.inl (Sum.inl p₀))
        have hof' : 1 ≤ b (Sum.inr 0) := by simpa [iteCRN] using happ (Sum.inr 0)
        have hY1 : 1 ≤ b (Sum.inr 2) := by simpa [iteCRN] using happ (Sum.inr 2)
        have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 1) b) = iteProjP b := by
          funext s; by_cases hs : s = p₀
          · subst s; simp [iteProjP, fire, iteCRN]; omega
          · simp [iteProjP, fire, iteCRN, hs]
        have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 1) b) =
            iteShadowF o_f b := by
          funext s; by_cases hs : s = o_f
          · subst s; simp [iteShadowF, fire, iteCRN]; omega
          · simp [iteShadowF, fire, iteCRN, hs]
        have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 1) b) =
            iteShadowG o_g b := by
          funext s; by_cases hs : s = o_g <;> simp [iteShadowG, fire, iteCRN, hs]
        refine ⟨hpP ▸ ih.1, hpF ▸ ih.2.1, hpG ▸ ih.2.2.1, ?_⟩
        simp only [fire, iteCRN]; omega
      · -- `2`: `p₀ + o_g → p₀ + o_g' + Y`
        have hp0 : 1 ≤ b (Sum.inl (Sum.inl p₀)) := by simpa [iteCRN] using happ (Sum.inl (Sum.inl p₀))
        have hog : 1 ≤ b (Sum.inl (Sum.inr (Sum.inr o_g))) := by
          simpa [iteCRN] using happ (Sum.inl (Sum.inr (Sum.inr o_g)))
        have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 2) b) = iteProjP b := by
          funext s; by_cases hs : s = p₀
          · subst s; simp [iteProjP, fire, iteCRN]; omega
          · simp [iteProjP, fire, iteCRN, hs]
        have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 2) b) =
            iteShadowF o_f b := by
          funext s; by_cases hs : s = o_f <;> simp [iteShadowF, fire, iteCRN, hs]
        have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 2) b) =
            iteShadowG o_g b := by
          funext s; by_cases hs : s = o_g
          · subst s; simp [iteShadowG, fire, iteCRN]; omega
          · simp [iteShadowG, fire, iteCRN, hs]
        refine ⟨hpP ▸ ih.1, hpF ▸ ih.2.1, hpG ▸ ih.2.2.1, ?_⟩
        simp only [fire, iteCRN]; omega
      · -- `3`: `p₁ + o_g' + Y → p₁ + o_g`
        have hp1 : 1 ≤ b (Sum.inl (Sum.inl p₁)) := by simpa [iteCRN] using happ (Sum.inl (Sum.inl p₁))
        have hog' : 1 ≤ b (Sum.inr 1) := by simpa [iteCRN] using happ (Sum.inr 1)
        have hY1 : 1 ≤ b (Sum.inr 2) := by simpa [iteCRN] using happ (Sum.inr 2)
        have hpP : iteProjP (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 3) b) = iteProjP b := by
          funext s; by_cases hs : s = p₁
          · subst s; simp [iteProjP, fire, iteCRN]; omega
          · simp [iteProjP, fire, iteCRN, hs]
        have hpF : iteShadowF o_f (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 3) b) =
            iteShadowF o_f b := by
          funext s; by_cases hs : s = o_f <;> simp [iteShadowF, fire, iteCRN, hs]
        have hpG : iteShadowG o_g (fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inr 3) b) =
            iteShadowG o_g b := by
          funext s; by_cases hs : s = o_g
          · subst s; simp [iteShadowG, fire, iteCRN]; omega
          · simp [iteShadowG, fire, iteCRN, hs]
        refine ⟨hpP ▸ ih.1, hpF ▸ ih.2.1, hpG ▸ ih.2.2.1, ?_⟩
        simp only [fire, iteCRN]; omega

private theorem iteCRN_liftP {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    (N_P : Network S_P) (N_f : Network S_f) (N_g : Network S_g)
    (p₀ p₁ : S_P) (o_f : S_f) (o_g : S_g)
    {c : Config (IteSpecies S_P S_f S_g)} {cP' : Config S_P}
    (h : Reach N_P (iteProjP c) cP') :
    ∃ c', Reach (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) c c' ∧
      iteProjP c' = cP' ∧ iteShadowF o_f c' = iteShadowF o_f c ∧
      iteShadowG o_g c' = iteShadowG o_g c ∧
      (∀ k, c' (Sum.inr k) = c (Sum.inr k)) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl, rfl, rfl, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c', hrc', hpP, hpF, hpG, hk⟩ := ih
    obtain ⟨rP, happP, rfl⟩ := hstep
    have happ : Applicable (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inl rP)) c' := by
      rintro ((s | (s | s)) | k)
      · simpa [iteCRN, ← hpP, iteProjP] using happP s
      · simp [iteCRN]
      · simp [iteCRN]
      · simp [iteCRN]
    refine ⟨fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inl rP)) c',
      hrc'.tail ⟨Sum.inl (Sum.inl rP), happ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · funext s; simp [iteProjP, fire, iteCRN, ← hpP]
    · funext s; by_cases hs : s = o_f <;> simpa [iteShadowF, fire, iteCRN, hs] using congrFun hpF s
    · funext s; by_cases hs : s = o_g <;> simpa [iteShadowG, fire, iteCRN, hs] using congrFun hpG s
    · intro k; simpa [fire, iteCRN] using hk k

private theorem iteCRN_liftF {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    (N_P : Network S_P) (N_f : Network S_f) (N_g : Network S_g)
    (p₀ p₁ : S_P) (o_f : S_f) (o_g : S_g)
    (hf_nc : OutputNonConsuming N_f o_f)
    {c : Config (IteSpecies S_P S_f S_g)} {cF' : Config S_f}
    (h : Reach N_f (iteShadowF o_f c) cF') :
    ∃ c', Reach (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) c c' ∧
      iteProjP c' = iteProjP c ∧ iteShadowF o_f c' = cF' ∧
      iteShadowG o_g c' = iteShadowG o_g c ∧
      (∀ k, c' (Sum.inr k) = c (Sum.inr k)) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl, rfl, rfl, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c', hrc', hpP, hpF, hpG, hk⟩ := ih
    obtain ⟨rf, happF, rfl⟩ := hstep
    have happ : Applicable (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inl rf))) c' := by
      rintro ((s | (s | s)) | k)
      · simp [iteCRN]
      · by_cases hs : s = o_f
        · subst s; simp [iteCRN, hf_nc rf]
        · simpa [iteCRN, ← hpF, iteShadowF, hs] using happF s
      · simp [iteCRN]
      · simp [iteCRN]
    refine ⟨fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inl rf))) c',
      hrc'.tail ⟨Sum.inl (Sum.inr (Sum.inl rf)), happ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · funext s; simpa [iteProjP, fire, iteCRN] using congrFun hpP s
    · funext s; by_cases hs : s = o_f
      · subst s; simp [iteShadowF, fire, iteCRN, hf_nc rf, ← hpF]; omega
      · simp [iteShadowF, fire, iteCRN, hs, ← hpF]
    · funext s; by_cases hs : s = o_g <;> simpa [iteShadowG, fire, iteCRN, hs] using congrFun hpG s
    · intro k; simpa [fire, iteCRN] using hk k

private theorem iteCRN_liftG {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    (N_P : Network S_P) (N_f : Network S_f) (N_g : Network S_g)
    (p₀ p₁ : S_P) (o_f : S_f) (o_g : S_g)
    (hg_nc : OutputNonConsuming N_g o_g)
    {c : Config (IteSpecies S_P S_f S_g)} {cG' : Config S_g}
    (h : Reach N_g (iteShadowG o_g c) cG') :
    ∃ c', Reach (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) c c' ∧
      iteProjP c' = iteProjP c ∧ iteShadowF o_f c' = iteShadowF o_f c ∧
      iteShadowG o_g c' = cG' ∧
      (∀ k, c' (Sum.inr k) = c (Sum.inr k)) := by
  induction h with
  | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl, rfl, rfl, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c', hrc', hpP, hpF, hpG, hk⟩ := ih
    obtain ⟨rg, happG, rfl⟩ := hstep
    have happ : Applicable (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inr rg))) c' := by
      rintro ((s | (s | s)) | k)
      · simp [iteCRN]
      · simp [iteCRN]
      · by_cases hs : s = o_g
        · subst s; simp [iteCRN, hg_nc rg]
        · simpa [iteCRN, ← hpG, iteShadowG, hs] using happG s
      · simp [iteCRN]
    refine ⟨fire (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (Sum.inl (Sum.inr (Sum.inr rg))) c',
      hrc'.tail ⟨Sum.inl (Sum.inr (Sum.inr rg)), happ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · funext s; simpa [iteProjP, fire, iteCRN] using congrFun hpP s
    · funext s; by_cases hs : s = o_f <;> simpa [iteShadowF, fire, iteCRN, hs] using congrFun hpF s
    · funext s; by_cases hs : s = o_g
      · subst s; simp [iteShadowG, fire, iteCRN, hg_nc rg, ← hpG]; omega
      · simp [iteShadowG, fire, iteCRN, hs, ← hpG]
    · intro k; simpa [fire, iteCRN] using hk k

/-- **Chen–Doty–Soloveichik Conditional Multiplexer Theorem (CDS 2014, §3.2)**:
If `N_P` stably decides `P`, and `N_f`, `N_g` are output-nonconsuming CRNs that stably compute
`f` and `g`, then `iteCRN N_P N_f N_g p₀ p₁ o_f o_g` stably computes
`fun x => if P x then f x else g x`. -/
theorem stablyComputes_ite {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    {α : Type*}
    {N_P : Network S_P} {init_P : α → Config S_P} {p₀ p₁ : S_P} {P : α → Prop} [DecidablePred P]
    {N_f : Network S_f} {init_f : α → Config S_f} {o_f : S_f} {f : α → ℕ}
    {N_g : Network S_g} {init_g : α → Config S_g} {o_g : S_g} {g : α → ℕ}
    (hP : StablyDecides N_P init_P p₀ p₁ P)
    (hf : StablyComputes N_f init_f o_f f) (hf_nc : OutputNonConsuming N_f o_f)
    (hg : StablyComputes N_g init_g o_g g) (hg_nc : OutputNonConsuming N_g o_g) :
    StablyComputes (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) (iteInit init_P init_f init_g)
      (Sum.inr 2) (fun x => if P x then f x else g x) := by
  let N := iteCRN N_P N_f N_g p₀ p₁ o_f o_g
  intro x c hreach
  have hY0 : iteInit init_P init_f init_g x (Sum.inr 2) =
      iteInit init_P init_f init_g x (Sum.inr 0) + iteInit init_P init_f init_g x (Sum.inr 1) := rfl
  have ⟨hrP, hrF, hrG, hYc⟩ := iteCRN_proj_reach N_P N_f N_g p₀ p₁ o_f o_g hf_nc hg_nc hY0 hreach
  have hinitP : iteProjP (iteInit init_P init_f init_g x) = init_P x := rfl
  have hinitF : iteShadowF o_f (iteInit init_P init_f init_g x) = init_f x := by
    funext s; by_cases hs : s = o_f <;> simp [iteShadowF, iteInit, hs]
  have hinitG : iteShadowG o_g (iteInit init_P init_f init_g x) = init_g x := by
    funext s; by_cases hs : s = o_g <;> simp [iteShadowG, iteInit, hs]
  -- Stabilize `P`, then `f`, then `g`.
  obtain ⟨cP', hcP', hsP0, hsP1, hvP⟩ := hP x (iteProjP c) (hinitP ▸ hrP)
  obtain ⟨c₁, hcc₁, hpP1, hpF1, hpG1, hk1⟩ := iteCRN_liftP N_P N_f N_g p₀ p₁ o_f o_g hcP'
  obtain ⟨cF', hcF', hsF, hvF⟩ := hf x (iteShadowF o_f c₁) (hpF1 ▸ hinitF ▸ hrF)
  obtain ⟨c₂, hc₁c₂, hpP2, hpF2, hpG2, hk2⟩ := iteCRN_liftF N_P N_f N_g p₀ p₁ o_f o_g hf_nc hcF'
  obtain ⟨cG', hcG', hsG, hvG⟩ := hg x (iteShadowG o_g c₂) (hpG2 ▸ hpG1 ▸ hinitG ▸ hrG)
  obtain ⟨c₃, hc₂c₃, hpP3, hpF3, hpG3, hk3⟩ := iteCRN_liftG N_P N_f N_g p₀ p₁ o_f o_g hg_nc hcG'
  have hcc₃ : Reach N c c₃ := (hcc₁.trans hc₁c₂).trans hc₂c₃
  have hpP_c₃ : iteProjP c₃ = cP' := hpP3.trans (hpP2.trans hpP1)
  have hpF_c₃ : iteShadowF o_f c₃ = cF' := hpF3.trans hpF2
  have hpG_c₃ : iteShadowG o_g c₃ = cG' := hpG3
  have hY_c₃ : c₃ (Sum.inr 2) = c₃ (Sum.inr 0) + c₃ (Sum.inr 1) := by
    rw [hk3, hk3, hk3, hk2, hk2, hk2, hk1, hk1, hk1]; exact hYc
  rcases hvP with ⟨hPx, hp1_eq, hp0_eq⟩ | ⟨hnPx, hp1_eq, hp0_eq⟩
  · -- Case `P x`: drain `o_f` via rxn `0` and drain `o_g'` via rxn `3`.
    have hdrain_f : ∀ n : ℕ, ∀ d : Config (IteSpecies S_P S_f S_g),
        d (Sum.inl (Sum.inl p₁)) = 1 → d (Sum.inl (Sum.inr (Sum.inl o_f))) = n →
        ∃ d', Reach N d d' ∧ d' (Sum.inl (Sum.inr (Sum.inl o_f))) = 0 ∧
          d' (Sum.inl (Sum.inl p₁)) = 1 ∧ d' (Sum.inr 1) = d (Sum.inr 1) ∧
          d' (Sum.inr 0) = d (Sum.inr 0) + n ∧
          d' (Sum.inr 2) = d (Sum.inr 2) + n := by
      intro n
      induction n with
      | zero => intro d hp1 hof; exact ⟨d, Relation.ReflTransGen.refl, hof, hp1, rfl, rfl, rfl⟩
      | succ n ih =>
        intro d hp1 hof
        have happ0 : Applicable N (Sum.inr 0) d := by
          rintro ((s | (s | s)) | k)
          · by_cases hs : s = p₁
            · subst s; simp [N, iteCRN, hp1]
            · simp [N, iteCRN, hs]
          · by_cases hs : s = o_f
            · subst s; simp [N, iteCRN, hof]
            · simp [N, iteCRN, hs]
          · simp [N, iteCRN]
          · fin_cases k <;> simp [N, iteCRN]
        let d₁ := fire N (Sum.inr 0) d
        have hd1_p1 : d₁ (Sum.inl (Sum.inl p₁)) = 1 := by simp [d₁, N, fire, iteCRN, hp1]
        have hd1_of : d₁ (Sum.inl (Sum.inr (Sum.inl o_f))) = n := by simp [d₁, N, fire, iteCRN, hof]
        have hd1_1 : d₁ (Sum.inr 1) = d (Sum.inr 1) := by simp [d₁, N, fire, iteCRN]
        have hd1_0 : d₁ (Sum.inr 0) = d (Sum.inr 0) + 1 := by simp [d₁, N, fire, iteCRN]
        have hd1_2 : d₁ (Sum.inr 2) = d (Sum.inr 2) + 1 := by simp [d₁, N, fire, iteCRN]
        obtain ⟨d', hdd', h0, hp1', h1, h0', h2'⟩ := ih d₁ hd1_p1 hd1_of
        exact ⟨d', Relation.ReflTransGen.head ⟨Sum.inr 0, happ0, rfl⟩ hdd', h0, hp1',
          h1.trans hd1_1, by omega, by omega⟩
    have hdrain_g' : ∀ n : ℕ, ∀ d : Config (IteSpecies S_P S_f S_g),
        d (Sum.inl (Sum.inl p₁)) = 1 → d (Sum.inr 1) = n →
        d (Sum.inr 2) = d (Sum.inr 0) + n →
        ∃ d', Reach N d d' ∧ d' (Sum.inr 1) = 0 ∧
          d' (Sum.inr 0) = d (Sum.inr 0) ∧ d' (Sum.inr 2) = d (Sum.inr 0) := by
      intro n
      induction n with
      | zero => intro d _ h1 hY; exact ⟨d, Relation.ReflTransGen.refl, h1, rfl, by omega⟩
      | succ n ih =>
        intro d hp1 h1 hY
        have happ3 : Applicable N (Sum.inr 3) d := by
          rintro ((s | (s | s)) | k)
          · by_cases hs : s = p₁
            · subst s; simp [N, iteCRN, hp1]
            · simp [N, iteCRN, hs]
          · simp [N, iteCRN]
          · simp [N, iteCRN]
          · fin_cases k
            · simp [N, iteCRN]
            · simp [N, iteCRN, h1]
            · simp [N, iteCRN]; omega
        let d₁ := fire N (Sum.inr 3) d
        have hd1_p1 : d₁ (Sum.inl (Sum.inl p₁)) = 1 := by simp [d₁, N, fire, iteCRN, hp1]
        have hd1_1 : d₁ (Sum.inr 1) = n := by simp [d₁, N, fire, iteCRN, h1]
        have hd1_0 : d₁ (Sum.inr 0) = d (Sum.inr 0) := by simp [d₁, N, fire, iteCRN]
        have hd1_2 : d₁ (Sum.inr 2) = d (Sum.inr 0) + n := by simp [d₁, N, fire, iteCRN]; omega
        obtain ⟨d', hdd', h1', h0', h2'⟩ := ih d₁ hd1_p1 hd1_1 hd1_2
        exact ⟨d', Relation.ReflTransGen.head ⟨Sum.inr 3, happ3, rfl⟩ hdd', h1',
          h0'.trans hd1_0, h2'.trans hd1_0⟩
    have hc₃_p1 : c₃ (Sum.inl (Sum.inl p₁)) = 1 := by
      simpa [iteProjP] using (congrFun hpP_c₃ p₁).trans hp1_eq
    obtain ⟨c₄, hc₃c₄, hc₄_of, hc₄_p1, hc₄_1, hc₄_0, hc₄_2⟩ :=
      hdrain_f (c₃ (Sum.inl (Sum.inr (Sum.inl o_f)))) c₃ hc₃_p1 rfl
    have hc₄_Y : c₄ (Sum.inr 2) = c₄ (Sum.inr 0) + c₄ (Sum.inr 1) := by omega
    obtain ⟨c₅, hc₄c₅, hc₅_1, hc₅_0, hc₅_2⟩ := hdrain_g' (c₄ (Sum.inr 1)) c₄ hc₄_p1 rfl hc₄_Y
    have hc₃c₅ : Reach N c₃ c₅ := hc₃c₄.trans hc₄c₅
    have hY_c₅ : c₅ (Sum.inr 2) = f x := by
      have hof_c₅ : c₅ (Sum.inr 0) = iteShadowF o_f c₃ o_f := by
        have : iteShadowF o_f c₃ o_f = c₃ (Sum.inl (Sum.inr (Sum.inl o_f))) + c₃ (Sum.inr 0) := by
          simp [iteShadowF]
        omega
      rw [hc₅_2, ← hc₅_0, hof_c₅, hpF_c₃, hvF]
    -- Show `OutputStable N (Sum.inr 2) c₅`.
    have hstab : OutputStable N (Sum.inr 2) c₅ := by
      intro d hc₅d
      have hconst : d (Sum.inr 0) = c₅ (Sum.inr 0) ∧ d (Sum.inr 1) = 0 ∧ d (Sum.inr 2) = c₅ (Sum.inr 2) := by
        induction hc₅d with
        | refl => exact ⟨rfl, hc₅_1, rfl⟩
        | @tail m d' hm hstep ih =>
          have hreach_m := iteCRN_proj_reach N_P N_f N_g p₀ p₁ o_f o_g hf_nc hg_nc hY_c₃ (hc₃c₅.trans hm)
          have hm_p0 : m (Sum.inl (Sum.inl p₀)) = 0 := by
            have := hsP0 _ (hpP_c₃ ▸ hreach_m.1)
            simpa [iteProjP, hp0_eq] using this
          have hm_of : m (Sum.inl (Sum.inr (Sum.inl o_f))) = 0 := by
            have hsh := hsF _ (hpF_c₃ ▸ hreach_m.2.1)
            have h1 : iteShadowF o_f m o_f = m (Sum.inl (Sum.inr (Sum.inl o_f))) + m (Sum.inr 0) := by
              simp [iteShadowF]
            have h2 : c₅ (Sum.inr 0) = cF' o_f := by
              have : iteShadowF o_f c₃ o_f = c₃ (Sum.inl (Sum.inr (Sum.inl o_f))) + c₃ (Sum.inr 0) := by
                simp [iteShadowF]
              rw [← hpF_c₃]; omega
            omega
          obtain ⟨r, happ, rfl⟩ := hstep
          rcases r with (rP | (rf | rg)) | k
          · simpa [N, fire, iteCRN] using ih
          · simpa [N, fire, iteCRN] using ih
          · simpa [N, fire, iteCRN] using ih
          · fin_cases k
            · have : 1 ≤ m (Sum.inl (Sum.inr (Sum.inl o_f))) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inr (Sum.inl o_f)))
              omega
            · have : 1 ≤ m (Sum.inl (Sum.inl p₀)) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inl p₀))
              omega
            · have : 1 ≤ m (Sum.inl (Sum.inl p₀)) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inl p₀))
              omega
            · have : 1 ≤ m (Sum.inr 1) := by simpa [N, iteCRN] using happ (Sum.inr 1)
              omega
      exact hconst.2.2
    exact ⟨c₅, hcc₃.trans hc₃c₅, hstab, by simp [hPx, hY_c₅]⟩
  · -- Case `¬ P x`: drain `o_g` via rxn `2` and drain `o_f'` via rxn `1`.
    have hdrain_g : ∀ n : ℕ, ∀ d : Config (IteSpecies S_P S_f S_g),
        d (Sum.inl (Sum.inl p₀)) = 1 → d (Sum.inl (Sum.inr (Sum.inr o_g))) = n →
        ∃ d', Reach N d d' ∧ d' (Sum.inl (Sum.inr (Sum.inr o_g))) = 0 ∧
          d' (Sum.inl (Sum.inl p₀)) = 1 ∧ d' (Sum.inr 0) = d (Sum.inr 0) ∧
          d' (Sum.inr 1) = d (Sum.inr 1) + n ∧
          d' (Sum.inr 2) = d (Sum.inr 2) + n := by
      intro n
      induction n with
      | zero => intro d hp0 hog; exact ⟨d, Relation.ReflTransGen.refl, hog, hp0, rfl, rfl, rfl⟩
      | succ n ih =>
        intro d hp0 hog
        have happ2 : Applicable N (Sum.inr 2) d := by
          rintro ((s | (s | s)) | k)
          · by_cases hs : s = p₀
            · subst s; simp [N, iteCRN, hp0]
            · simp [N, iteCRN, hs]
          · simp [N, iteCRN]
          · by_cases hs : s = o_g
            · subst s; simp [N, iteCRN, hog]
            · simp [N, iteCRN, hs]
          · fin_cases k <;> simp [N, iteCRN]
        let d₁ := fire N (Sum.inr 2) d
        have hd1_p0 : d₁ (Sum.inl (Sum.inl p₀)) = 1 := by simp [d₁, N, fire, iteCRN, hp0]
        have hd1_og : d₁ (Sum.inl (Sum.inr (Sum.inr o_g))) = n := by simp [d₁, N, fire, iteCRN, hog]
        have hd1_0 : d₁ (Sum.inr 0) = d (Sum.inr 0) := by simp [d₁, N, fire, iteCRN]
        have hd1_1 : d₁ (Sum.inr 1) = d (Sum.inr 1) + 1 := by simp [d₁, N, fire, iteCRN]
        have hd1_2 : d₁ (Sum.inr 2) = d (Sum.inr 2) + 1 := by simp [d₁, N, fire, iteCRN]
        obtain ⟨d', hdd', h0, hp0', h0', h1', h2'⟩ := ih d₁ hd1_p0 hd1_og
        exact ⟨d', Relation.ReflTransGen.head ⟨Sum.inr 2, happ2, rfl⟩ hdd', h0, hp0',
          h0'.trans hd1_0, by omega, by omega⟩
    have hdrain_f' : ∀ n : ℕ, ∀ d : Config (IteSpecies S_P S_f S_g),
        d (Sum.inl (Sum.inl p₀)) = 1 → d (Sum.inr 0) = n →
        d (Sum.inr 2) = n + d (Sum.inr 1) →
        ∃ d', Reach N d d' ∧ d' (Sum.inr 0) = 0 ∧
          d' (Sum.inr 1) = d (Sum.inr 1) ∧ d' (Sum.inr 2) = d (Sum.inr 1) := by
      intro n
      induction n with
      | zero => intro d _ h0 hY; exact ⟨d, Relation.ReflTransGen.refl, h0, rfl, by omega⟩
      | succ n ih =>
        intro d hp0 h0 hY
        have happ1 : Applicable N (Sum.inr 1) d := by
          rintro ((s | (s | s)) | k)
          · by_cases hs : s = p₀
            · subst s; simp [N, iteCRN, hp0]
            · simp [N, iteCRN, hs]
          · simp [N, iteCRN]
          · simp [N, iteCRN]
          · fin_cases k
            · simp [N, iteCRN, h0]
            · simp [N, iteCRN]
            · simp [N, iteCRN]; omega
        let d₁ := fire N (Sum.inr 1) d
        have hd1_p0 : d₁ (Sum.inl (Sum.inl p₀)) = 1 := by simp [d₁, N, fire, iteCRN, hp0]
        have hd1_0 : d₁ (Sum.inr 0) = n := by simp [d₁, N, fire, iteCRN, h0]
        have hd1_1 : d₁ (Sum.inr 1) = d (Sum.inr 1) := by simp [d₁, N, fire, iteCRN]
        have hd1_2 : d₁ (Sum.inr 2) = n + d (Sum.inr 1) := by simp [d₁, N, fire, iteCRN]; omega
        obtain ⟨d', hdd', h0', h1', h2'⟩ := ih d₁ hd1_p0 hd1_0 hd1_2
        exact ⟨d', Relation.ReflTransGen.head ⟨Sum.inr 1, happ1, rfl⟩ hdd', h0',
          h1'.trans hd1_1, h2'.trans hd1_1⟩
    have hc₃_p0 : c₃ (Sum.inl (Sum.inl p₀)) = 1 := by
      simpa [iteProjP] using (congrFun hpP_c₃ p₀).trans hp0_eq
    obtain ⟨c₄, hc₃c₄, hc₄_og, hc₄_p0, hc₄_0, hc₄_1, hc₄_2⟩ :=
      hdrain_g (c₃ (Sum.inl (Sum.inr (Sum.inr o_g)))) c₃ hc₃_p0 rfl
    have hc₄_Y : c₄ (Sum.inr 2) = c₄ (Sum.inr 0) + c₄ (Sum.inr 1) := by omega
    obtain ⟨c₅, hc₄c₅, hc₅_0, hc₅_1, hc₅_2⟩ := hdrain_f' (c₄ (Sum.inr 0)) c₄ hc₄_p0 rfl hc₄_Y
    have hc₃c₅ : Reach N c₃ c₅ := hc₃c₄.trans hc₄c₅
    have hY_c₅ : c₅ (Sum.inr 2) = g x := by
      have hog_c₅ : c₅ (Sum.inr 1) = iteShadowG o_g c₃ o_g := by
        have : iteShadowG o_g c₃ o_g = c₃ (Sum.inl (Sum.inr (Sum.inr o_g))) + c₃ (Sum.inr 1) := by
          simp [iteShadowG]
        omega
      rw [hc₅_2, ← hc₅_1, hog_c₅, hpG_c₃, hvG]
    have hstab : OutputStable N (Sum.inr 2) c₅ := by
      intro d hc₅d
      have hconst : d (Sum.inr 1) = c₅ (Sum.inr 1) ∧ d (Sum.inr 0) = 0 ∧ d (Sum.inr 2) = c₅ (Sum.inr 2) := by
        induction hc₅d with
        | refl => exact ⟨rfl, hc₅_0, rfl⟩
        | @tail m d' hm hstep ih =>
          have hreach_m := iteCRN_proj_reach N_P N_f N_g p₀ p₁ o_f o_g hf_nc hg_nc hY_c₃ (hc₃c₅.trans hm)
          have hm_p1 : m (Sum.inl (Sum.inl p₁)) = 0 := by
            have := hsP1 _ (hpP_c₃ ▸ hreach_m.1)
            simpa [iteProjP, hp1_eq] using this
          have hm_og : m (Sum.inl (Sum.inr (Sum.inr o_g))) = 0 := by
            have hsh := hsG _ (hpG_c₃ ▸ hreach_m.2.2.1)
            have h1 : iteShadowG o_g m o_g = m (Sum.inl (Sum.inr (Sum.inr o_g))) + m (Sum.inr 1) := by
              simp [iteShadowG]
            have h2 : c₅ (Sum.inr 1) = cG' o_g := by
              have : iteShadowG o_g c₃ o_g = c₃ (Sum.inl (Sum.inr (Sum.inr o_g))) + c₃ (Sum.inr 1) := by
                simp [iteShadowG]
              rw [← hpG_c₃]; omega
            omega
          obtain ⟨r, happ, rfl⟩ := hstep
          rcases r with (rP | (rf | rg)) | k
          · simpa [N, fire, iteCRN] using ih
          · simpa [N, fire, iteCRN] using ih
          · simpa [N, fire, iteCRN] using ih
          · fin_cases k
            · have : 1 ≤ m (Sum.inl (Sum.inl p₁)) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inl p₁))
              omega
            · have : 1 ≤ m (Sum.inr 0) := by simpa [N, iteCRN] using happ (Sum.inr 0)
              omega
            · have : 1 ≤ m (Sum.inl (Sum.inr (Sum.inr o_g))) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inr (Sum.inr o_g)))
              omega
            · have : 1 ≤ m (Sum.inl (Sum.inl p₁)) := by
                simpa [N, iteCRN] using happ (Sum.inl (Sum.inl p₁))
              omega
      exact hconst.2.2
    exact ⟨c₅, hcc₃.trans hc₃c₅, hstab, by simp [hnPx, hY_c₅]⟩

/-- **Single-copy standard-input conditional multiplexer**:
if `P` is stably decided under a standard single-copy input encoding (`IsStandardInit`), and
`f, g` are stably computed by output-nonconsuming CRNs under standard single-copy input encodings,
then `fun x => if P x then f x else g x` is stably computed by an explicit CRN under a **single-copy
standard input encoding** (using input fan-out reactions `X_i → X_{i,P} + X_{i,f} + X_{i,g}`). -/
theorem stablyComputes_ite_standard {S_P S_f S_g : Type}
    [DecidableEq S_P] [Fintype S_P] [DecidableEq S_f] [Fintype S_f] [DecidableEq S_g] [Fintype S_g]
    {d : ℕ}
    {N_P : Network S_P} {init_P : (Fin d → ℕ) → Config S_P} {p₀ p₁ : S_P}
    {P : (Fin d → ℕ) → Prop} [DecidablePred P]
    {N_f : Network S_f} {init_f : (Fin d → ℕ) → Config S_f} {o_f : S_f} {f : (Fin d → ℕ) → ℕ}
    {N_g : Network S_g} {init_g : (Fin d → ℕ) → Config S_g} {o_g : S_g} {g : (Fin d → ℕ) → ℕ}
    (hP_std : IsStandardInit init_P) (hP : StablyDecides N_P init_P p₀ p₁ P)
    (hf_std : IsStandardInit init_f) (hf : StablyComputes N_f init_f o_f f)
    (hf_nc : OutputNonConsuming N_f o_f)
    (hg_std : IsStandardInit init_g) (hg : StablyComputes N_g init_g o_g g)
    (hg_nc : OutputNonConsuming N_g o_g) :
    ∃ (S : Type) (_ : DecidableEq S) (_ : Fintype S) (N : Network S)
      (init : (Fin d → ℕ) → Config S) (o : S),
      IsStandardInit init ∧ StablyComputes N init o (fun x => if P x then f x else g x) := by
  obtain ⟨inp_P, base_P, _, _, rfl⟩ := hP_std
  obtain ⟨inp_f, base_f, _, _, rfl⟩ := hf_std
  obtain ⟨inp_g, base_g, _, _, rfl⟩ := hg_std
  let target : Fin d → Complex (IteSpecies S_P S_f S_g) := fun i =>
    fun
      | Sum.inl (Sum.inl s) => if s = inp_P i then 1 else 0
      | Sum.inl (Sum.inr (Sum.inl s)) => if s = inp_f i then 1 else 0
      | Sum.inl (Sum.inr (Sum.inr s)) => if s = inp_g i then 1 else 0
      | Sum.inr _ => 0
  let base : Config (IteSpecies S_P S_f S_g) := fun
    | Sum.inl (Sum.inl s) => base_P s
    | Sum.inl (Sum.inr (Sum.inl s)) => base_f s
    | Sum.inl (Sum.inr (Sum.inr s)) => base_g s
    | Sum.inr _ => 0
  have hinit_eq : (fun x s => base s + ∑ i : Fin d, x i * target i s) =
      iteInit (StandardInit inp_P base_P) (StandardInit inp_f base_f) (StandardInit inp_g base_g) := by
    funext x s
    rcases s with (s | (s | s)) | k
    · simp [base, target, iteInit, StandardInit]
    · simp [base, target, iteInit, StandardInit]
    · simp [base, target, iteInit, StandardInit]
    · simp [base, target, iteInit]
  have hite := stablyComputes_ite hP hf hf_nc hg hg_nc
  rw [← hinit_eq] at hite
  exact ⟨IteSpecies S_P S_f S_g ⊕ Fin d, inferInstance, inferInstance,
    fanoutCRN (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) target,
    fanoutInit base, Sum.inl (Sum.inr 2),
    fanoutInit_isStandard base,
    fanoutCRN_stablyComputes (iteCRN N_P N_f N_g p₀ p₁ o_f o_g) target base hite⟩

end Computation
end CRNT
