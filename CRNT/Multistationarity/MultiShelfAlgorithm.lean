import CRNT.Multistationarity.MultiShelfMoments
import CRNT.Deficiency.ShelfFluxConstruction
import CRNT.Deficiency.ADACoplanar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Arbitrary k-shelf converse, Vandermonde moment criterion, and decidable rational DOA/ADA certificates

This module advances leaves **M7** (Deficiency One Algorithm) and **M8** (Advanced Deficiency
Algorithm) in three directions:

1. **Arbitrary `k`-shelf converse** (`kShelf_decomposition`, `kShelf_adaFeasible`,
   `kShelf_hasMultistationarityCapacity`, `kShelf_shelfDependenceFamily`): generalizes
   `twoShelf_decomposition` and `threeShelf_decomposition` from `k = 2, 3` to any `k : ℕ`.
   Whenever a network's reactions are partitioned into `k` pairing-constant shelves with a
   strictly positive flux satisfying `k` linearly independent moment equations (nonsingular
   `k × k` moment matrix), every shelf balances individually at both the lower and upper states,
   yielding `ShelfDependenceFamily`, `ADAFeasible`, `DOAFeasible`, and
   `HasMultistationarityCapacity`.
2. **Automatic Vandermonde nonsingularity** (`vandermondeExpMatrix_det_ne_zero`,
   `kShelf_vandermonde_decomposition`): when the `k` shelf pairing values `c : Fin k → ℝ` are
   pairwise distinct, the `k × k` exponential Vandermonde matrix `V j i = (exp (c i)) ^ j` is
   automatically nonsingular (`V.det ≠ 0`), so the `k` global exponential moment balances
   `∑ r, α r * (exp ⟨y_r, μ⟩)^j * (y'_r - y_r) = 0` (`j < k`) force individual shelf balances.
3. **Decidable finite rational DOA/ADA certificate verifier** (`ShelfRationalCert`,
   `ShelfRationalCert.isValid`) with proved soundness theorems
   (`ShelfRationalCert.sound_doaFeasible`, `ShelfRationalCert.sound_adaFeasible`,
   `ShelfRationalCert.sound_hasMultistationarityCapacity`,
   `ShelfRationalCert.sound_shelfDependenceFamily`) and kernel-verified concrete 1-shelf and
   2-shelf instances (`DOARationalExample.cert_valid`, `DOARationalExample.hasCapacity`,
   `TwoShelfRationalExample.cert_valid`, `TwoShelfRationalExample.hasCapacity`).
-/

namespace CRNT

namespace Network

open scoped BigOperators
open Finset

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## Part 1: Arbitrary `k`-shelf decomposition under a nonsingular `k × k` moment matrix -/

/-- A `k`-shelf partition of the reaction set `N.R` into nonempty, pairwise disjoint,
pairing-constant shelves. -/
structure KShelfPartition (N : Network S) (k : ℕ) (μ : S → ℝ) where
  /-- The `i`-th shelf of reactions. -/
  shelf : Fin k → Finset N.R
  /-- Every shelf is nonempty. -/
  nonempty : ∀ i : Fin k, (shelf i).Nonempty
  /-- Every reaction belongs to some shelf. -/
  cover : ∀ r : N.R, ∃ i : Fin k, r ∈ shelf i
  /-- Distinct shelves are disjoint. -/
  disjoint : ∀ i j : Fin k, i ≠ j → Disjoint (shelf i) (shelf j)
  /-- The common pairing value `⟨y_r, μ⟩` on shelf `i`. -/
  pairingVal : Fin k → ℝ
  /-- Every reaction on shelf `i` has source pairing equal to `pairingVal i`. -/
  pairing_const : ∀ i : Fin k, ∀ r ∈ shelf i,
    complexPairing (N.reaction r).source μ = pairingVal i

namespace KShelfPartition

/-- The `Finset` of distinct shelves of a `k`-shelf partition. -/
def shelvesFinset {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) : Finset (Finset N.R) :=
  Finset.univ.image P.shelf

/-- `P.shelf` is injective because shelves are nonempty and pairwise disjoint. -/
theorem shelf_injective {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) : Function.Injective P.shelf := by
  intro i j hij
  by_contra hne
  obtain ⟨r, hr⟩ := P.nonempty i
  have hr' : r ∈ P.shelf j := hij ▸ hr
  exact Finset.disjoint_left.mp (P.disjoint i j hne) hr hr'

/-- Convert a `k`-shelf partition to an `ADAShelfDecomposition`. -/
def toADAShelfDecomposition {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) : N.ADAShelfDecomposition where
  shelves := P.shelvesFinset
  cover := fun r => by
    obtain ⟨i, hi⟩ := P.cover r
    exact ⟨P.shelf i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩
  disjoint := fun sh hsh sh' hsh' hne => by
    rcases Finset.mem_image.mp hsh with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hsh' with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (congrArg P.shelf h)
    exact Finset.disjoint_iff_inter_eq_empty.mp (P.disjoint i j hij)

end KShelfPartition

/-- **Arbitrary `k`-shelf decomposition theorem.**
If `N.R` is partitioned into `k` pairing-constant shelves `P`, `α` is a strictly positive flux,
and `M : Matrix (Fin k) (Fin k) ℝ` is a nonsingular moment matrix (`M.det ≠ 0`) such that the
`M`-weighted sums of the shelf partial balances vanish for every species `s`, then **every
individual shelf balances** at both the lower state and the upper state `e^μ`. -/
theorem kShelf_decomposition {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ)
    (α : N.R → ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0)
    (hmoments : ∀ j : Fin k, ∀ s : S,
      ∑ i : Fin k, M j i * (∑ r ∈ P.shelf i, α r * N.reactionVector r s) = 0) :
    (∀ i : Fin k, ∀ s : S, ∑ r ∈ P.shelf i, α r * N.reactionVector r s = 0) ∧
    (∀ i : Fin k, ∀ s : S,
      ∑ r ∈ P.shelf i,
        α r * Real.exp (complexPairing (N.reaction r).source μ) * N.reactionVector r s = 0) := by
  have hlower : ∀ i : Fin k, ∀ s : S, ∑ r ∈ P.shelf i, α r * N.reactionVector r s = 0 := by
    intro i s
    let v : Fin k → ℝ := fun idx => ∑ r ∈ P.shelf idx, α r * N.reactionVector r s
    have hMv : M.mulVec v = 0 := by
      ext j
      change ∑ i : Fin k, M j i * v i = 0
      exact hmoments j s
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM hMv
    exact congrFun hv0 i
  refine ⟨hlower, fun i s => ?_⟩
  have hpull : (∑ r ∈ P.shelf i,
      α r * Real.exp (complexPairing (N.reaction r).source μ) * N.reactionVector r s) =
      Real.exp (P.pairingVal i) * (∑ r ∈ P.shelf i, α r * N.reactionVector r s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [P.pairing_const i r hr]
    ring
  rw [hpull, hlower i s, mul_zero]

/-- Assemble `ADAConfluences` from a `k`-shelf partition whose individual shelves are balanced. -/
noncomputable def kShelf_toADAConfluences {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) (α : N.R → ℝ) (hα : ∀ r : N.R, 0 < α r)
    (hlower : ∀ i : Fin k, ∀ s : S, ∑ r ∈ P.shelf i, α r * N.reactionVector r s = 0) :
    N.ADAConfluences P.toADAShelfDecomposition where
  μ := μ
  flux := fun sh r => if r ∈ sh then α r else 0
  support := fun _ _ r hr => by simp [hr]
  positive := fun _ _ r hr => by simp [hr, hα r]
  lower_balance := fun sh hsh s => by
    rcases Finset.mem_image.mp hsh with ⟨i, _, rfl⟩
    have hcongr : (∑ r ∈ P.shelf i, (if r ∈ P.shelf i then α r else 0) * N.reactionVector r s) =
        ∑ r ∈ P.shelf i, α r * N.reactionVector r s :=
      Finset.sum_congr rfl fun r hr => by simp [hr]
    rw [hcongr]
    exact hlower i s
  upper_balance := fun sh hsh s => by
    rcases Finset.mem_image.mp hsh with ⟨i, _, rfl⟩
    have hcongr : (∑ r ∈ P.shelf i,
        (if r ∈ P.shelf i then α r else 0) *
          Real.exp (complexPairing (N.reaction r).source μ) * N.reactionVector r s) =
        Real.exp (P.pairingVal i) * (∑ r ∈ P.shelf i, α r * N.reactionVector r s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [hr, ↓reduceIte, P.pairing_const i r hr]
      ring
    rw [hcongr, hlower i s, mul_zero]

/-- Assemble a `ShelfDependenceFamily` (leaf **M7**) from a `k`-shelf partition with balanced
shelves. -/
noncomputable def kShelf_shelfDependenceFamily {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) (α : N.R → ℝ) (hα : ∀ r : N.R, 0 < α r)
    (hlower : ∀ i : Fin k, ∀ s : S, ∑ r ∈ P.shelf i, α r * N.reactionVector r s = 0) :
    N.ShelfDependenceFamily where
  shelves := P.shelvesFinset
  cover := P.toADAShelfDecomposition.cover
  disjoint := P.toADAShelfDecomposition.disjoint
  lam := fun sh r => if r ∈ sh then α r else 0
  dependence := fun sh hsh => by
    rcases Finset.mem_image.mp hsh with ⟨i, _, rfl⟩
    refine ⟨fun r hr => by simp [hr], fun r hr => by simp [hr, hα r], fun s => ?_⟩
    have hcongr : (∑ r ∈ P.shelf i, (if r ∈ P.shelf i then α r else 0) * N.reactionVector r s) =
        ∑ r ∈ P.shelf i, α r * N.reactionVector r s :=
      Finset.sum_congr rfl fun r hr => by simp [hr]
    rw [hcongr]
    exact hlower i s

/-- **Arbitrary `k`-shelf ADA feasibility and multistationarity capacity.** -/
theorem kShelf_adaFeasible {N : Network S} {k : ℕ} {μ : S → ℝ}
    (hμ0 : μ ≠ 0) (hsc : N.SignCompatibleWithStoich μ)
    (P : N.KShelfPartition k μ)
    (α : N.R → ℝ) (hα : ∀ r : N.R, 0 < α r)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0)
    (hmoments : ∀ j : Fin k, ∀ s : S,
      ∑ i : Fin k, M j i * (∑ r ∈ P.shelf i, α r * N.reactionVector r s) = 0) :
    N.ADAFeasible := by
  have hbal := (kShelf_decomposition P α M hM hmoments).1
  exact ⟨P.toADAShelfDecomposition, kShelf_toADAConfluences P α hα hbal, hμ0, hsc⟩

/-- **Arbitrary `k`-shelf multistationarity capacity.** -/
theorem kShelf_hasMultistationarityCapacity {N : Network S} {k : ℕ} {μ : S → ℝ}
    (hμ0 : μ ≠ 0) (hsc : N.SignCompatibleWithStoich μ)
    (P : N.KShelfPartition k μ)
    (α : N.R → ℝ) (hα : ∀ r : N.R, 0 < α r)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0)
    (hmoments : ∀ j : Fin k, ∀ s : S,
      ∑ i : Fin k, M j i * (∑ r ∈ P.shelf i, α r * N.reactionVector r s) = 0) :
    N.HasMultistationarityCapacity :=
  adaFeasible_implies_capacity N (kShelf_adaFeasible hμ0 hsc P α hα M hM hmoments)

/-! ## Part 2: Exponential Vandermonde moment matrix for `k` distinct shelf pairings -/

/-- The `k × k` exponential Vandermonde matrix `V j i = (exp (c i)) ^ j`. -/
noncomputable def vandermondeExpMatrix {k : ℕ} (c : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.transpose (Matrix.vandermonde (fun i : Fin k => Real.exp (c i)))

/-- **Automatic nonsingularity of the exponential Vandermonde matrix** for pairwise distinct
shelf pairing values `c : Fin k → ℝ`. -/
theorem vandermondeExpMatrix_det_ne_zero {k : ℕ} {c : Fin k → ℝ}
    (hinj : Function.Injective c) :
    (vandermondeExpMatrix c).det ≠ 0 := by
  rw [vandermondeExpMatrix, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hlt : i < j := Finset.mem_Ioi.mp hj
  have hne : c j ≠ c i := fun h => hlt.ne (hinj h).symm
  exact sub_ne_zero.mpr (fun h => hne (Real.exp_injective h))

/-- Sum over `N.R` splits as the sum over the `k` disjoint covering shelves of `P`. -/
private theorem sum_over_kShelves {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) (f : N.R → ℝ) :
    (∑ r : N.R, f r) = ∑ i : Fin k, ∑ r ∈ P.shelf i, f r := by
  have hunion : Finset.univ.biUnion P.shelf = (Finset.univ : Finset N.R) := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact P.cover r
  rw [← hunion, Finset.sum_biUnion]
  intro i _ j _ hij
  exact P.disjoint i j hij

/-- **Vandermonde `k`-shelf decomposition theorem.**
If `N.R` is partitioned into `k` pairing-constant shelves with **pairwise distinct** pairing
values `P.pairingVal`, and a strictly positive flux `α` satisfies the `k` global exponential
moment balances `∑ r, α r * (exp ⟨y_r, μ⟩)^j * (y'_r - y_r) = 0` for all `j : Fin k` (where
`j = 0` is the lower balance and `j = 1` is the upper balance), then **every shelf balances
individually**, yielding `ADAFeasible` and `HasMultistationarityCapacity`. -/
theorem kShelf_vandermonde_decomposition {N : Network S} {k : ℕ} {μ : S → ℝ}
    (P : N.KShelfPartition k μ) (hinj : Function.Injective P.pairingVal)
    (α : N.R → ℝ)
    (hglobal : ∀ j : Fin k, ∀ s : S,
      ∑ r : N.R,
        α r * (Real.exp (complexPairing (N.reaction r).source μ)) ^ (j : ℕ) *
          N.reactionVector r s = 0) :
    (∀ i : Fin k, ∀ s : S, ∑ r ∈ P.shelf i, α r * N.reactionVector r s = 0) ∧
    (∀ i : Fin k, ∀ s : S,
      ∑ r ∈ P.shelf i,
        α r * Real.exp (complexPairing (N.reaction r).source μ) * N.reactionVector r s = 0) := by
  refine kShelf_decomposition P α (vandermondeExpMatrix P.pairingVal)
    (vandermondeExpMatrix_det_ne_zero hinj) fun j s => ?_
  have hrew : (∑ i : Fin k,
      vandermondeExpMatrix P.pairingVal j i * (∑ r ∈ P.shelf i, α r * N.reactionVector r s)) =
      ∑ r : N.R,
        α r * (Real.exp (complexPairing (N.reaction r).source μ)) ^ (j : ℕ) *
          N.reactionVector r s := by
    rw [sum_over_kShelves P]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [vandermondeExpMatrix, Matrix.transpose_apply, Matrix.vandermonde_apply,
      P.pairing_const i r hr]
    ring
  rw [hrew]
  exact hglobal j s

/-! ## Part 3: Decidable finite rational DOA / ADA shelf certificate verifier -/

/-- Exact rational reaction vector `(target s : ℚ) - (source s : ℚ)`. -/
def reactionVectorQ (N : Network S) (r : N.R) (s : S) : ℚ :=
  ((N.reaction r).target s : ℚ) - ((N.reaction r).source s : ℚ)

/-- Casting the rational reaction vector to `ℝ` recovers `N.reactionVector r s`. -/
theorem reactionVectorQ_cast (N : Network S) (r : N.R) (s : S) :
    (N.reactionVectorQ r s : ℝ) = N.reactionVector r s := by
  simp [reactionVectorQ, Network.reactionVector_apply]

/-- Exact rational source pairing `∑ s, (source s : ℚ) * μ s`. -/
def complexPairingQ (c : Complex S) (μ : S → ℚ) : ℚ :=
  ∑ s : S, (c s : ℚ) * μ s

omit [DecidableEq S] in
/-- Casting the rational complex pairing to `ℝ` recovers `complexPairing`. -/
theorem complexPairingQ_cast (c : Complex S) (μ : S → ℚ) :
    (complexPairingQ c μ : ℝ) = complexPairing c (fun s => (μ s : ℝ)) := by
  simp [complexPairingQ, complexPairing]

/-- A finite rational DOA / ADA shelf certificate for a network `N` with `k` shelves. -/
structure ShelfRationalCert (N : Network S) (k : ℕ) where
  /-- Rational log-ratio `μ : S → ℚ`. -/
  μ : S → ℚ
  /-- Rational coefficients witnessing a stoichiometric vector `σ = ∑ r, σCoeff r • v_r`. -/
  σCoeff : N.R → ℚ
  /-- Strictly positive rational reaction flux. -/
  flux : N.R → ℚ
  /-- Shelf index `0 ≤ shelfOf r < k` for each reaction. -/
  shelfOf : N.R → Fin k
  /-- Common rational pairing value `c i` on shelf `i`. -/
  pairingVal : Fin k → ℚ

namespace ShelfRationalCert

/-- The rational stoichiometric witness vector `σ s = ∑ r, σCoeff r * v_r s`. -/
def stoichVec {N : Network S} {k : ℕ} (cert : N.ShelfRationalCert k) (s : S) : ℚ :=
  ∑ r : N.R, cert.σCoeff r * N.reactionVectorQ r s

/-- The `i`-th shelf as a computable `Finset N.R`. -/
def shelf {N : Network S} {k : ℕ} (cert : N.ShelfRationalCert k) (i : Fin k) : Finset N.R :=
  Finset.univ.filter (fun r => cert.shelfOf r = i)

/-- **Computable, decidable validity check** for a finite rational DOA/ADA shelf certificate:
1. `μ ≠ 0` (at least one species has nonzero log-ratio);
2. `σ` has the exact same strict sign (`> 0`, `< 0`, `= 0`) as `μ` in every species coordinate;
3. `flux r > 0` for every reaction `r`;
4. every shelf `i` is nonempty;
5. every reaction `r` has exact rational source pairing equal to `pairingVal (shelfOf r)`;
6. every shelf `i` satisfies exact rational lower balance `∑_{r ∈ shelf i} flux r * v_r = 0`. -/
def isValid {N : Network S} {k : ℕ} (cert : N.ShelfRationalCert k) : Bool :=
  decide (
    (∃ s : S, cert.μ s ≠ 0) ∧
    (∀ s : S, (0 < cert.stoichVec s ↔ 0 < cert.μ s) ∧ (cert.stoichVec s < 0 ↔ cert.μ s < 0)) ∧
    (∀ r : N.R, 0 < cert.flux r) ∧
    (∀ i : Fin k, (cert.shelf i).Nonempty) ∧
    (∀ r : N.R, complexPairingQ (N.reaction r).source cert.μ = cert.pairingVal (cert.shelfOf r)) ∧
    (∀ i : Fin k, ∀ s : S, (∑ r ∈ cert.shelf i, cert.flux r * N.reactionVectorQ r s) = 0))

/-- Real log-ratio obtained by casting `cert.μ` from `ℚ` to `ℝ`. -/
def μReal {N : Network S} {k : ℕ} (cert : N.ShelfRationalCert k) : S → ℝ :=
  fun s => (cert.μ s : ℝ)

/-- Real flux obtained by casting `cert.flux` from `ℚ` to `ℝ`. -/
def fluxReal {N : Network S} {k : ℕ} (cert : N.ShelfRationalCert k) : N.R → ℝ :=
  fun r => (cert.flux r : ℝ)

private theorem valid_unpack {N : Network S} {k : ℕ} {cert : N.ShelfRationalCert k}
    (hv : cert.isValid = true) :
    (∃ s : S, cert.μ s ≠ 0) ∧
    (∀ s : S, (0 < cert.stoichVec s ↔ 0 < cert.μ s) ∧ (cert.stoichVec s < 0 ↔ cert.μ s < 0)) ∧
    (∀ r : N.R, 0 < cert.flux r) ∧
    (∀ i : Fin k, (cert.shelf i).Nonempty) ∧
    (∀ r : N.R, complexPairingQ (N.reaction r).source cert.μ = cert.pairingVal (cert.shelfOf r)) ∧
    (∀ i : Fin k, ∀ s : S, (∑ r ∈ cert.shelf i, cert.flux r * N.reactionVectorQ r s) = 0) :=
  of_decide_eq_true hv

/-- **Soundness of the finite rational certificate verifier (ADA feasibility, leaf M8).** -/
theorem sound_adaFeasible {N : Network S} {k : ℕ} {cert : N.ShelfRationalCert k}
    (hv : cert.isValid = true) : N.ADAFeasible := by
  obtain ⟨⟨s₀, hs₀⟩, hsign, hflux, hne, hpair, hbal⟩ := valid_unpack hv
  have hμ0 : cert.μReal ≠ 0 := by
    intro h0
    have hs : (cert.μ s₀ : ℝ) = 0 := congrFun h0 s₀
    exact hs₀ (Rat.cast_eq_zero.mp hs)
  have hsc : N.SignCompatibleWithStoich cert.μReal := by
    refine ⟨fun s => (cert.stoichVec s : ℝ), ?_, fun s => ?_⟩
    · have hmem : (fun s => (cert.stoichVec s : ℝ)) =
          ∑ r : N.R, (cert.σCoeff r : ℝ) • N.reactionVector r := by
        ext s
        rw [Finset.sum_apply]
        simp only [stoichVec, Rat.cast_sum, Rat.cast_mul, reactionVectorQ_cast,
          Pi.smul_apply, smul_eq_mul]
      rw [hmem]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (N.reactionVector_mem_stoichSubspace r)
    · constructor
      · simpa [μReal] using (hsign s).1
      · simpa [μReal] using (hsign s).2
  let P : N.KShelfPartition k cert.μReal :=
    { shelf := cert.shelf
      nonempty := hne
      cover := fun r => ⟨cert.shelfOf r, by simp [shelf]⟩
      disjoint := fun i j hij => by
        refine Finset.disjoint_left.mpr fun r hri hrj => ?_
        have hi : cert.shelfOf r = i := (Finset.mem_filter.mp hri).2
        have hj : cert.shelfOf r = j := (Finset.mem_filter.mp hrj).2
        exact hij (hi.symm.trans hj)
      pairingVal := fun i => (cert.pairingVal i : ℝ)
      pairing_const := fun i r hr => by
        have hi : cert.shelfOf r = i := (Finset.mem_filter.mp hr).2
        unfold μReal
        rw [← complexPairingQ_cast, hpair r, hi] }
  have hα : ∀ r : N.R, 0 < cert.fluxReal r := fun r => Rat.cast_pos.mpr (hflux r)
  have hlower : ∀ i : Fin k, ∀ s : S,
      ∑ r ∈ P.shelf i, cert.fluxReal r * N.reactionVector r s = 0 := by
    intro i s
    have hq := hbal i s
    have hcast : ((∑ r ∈ cert.shelf i, cert.flux r * N.reactionVectorQ r s : ℚ) : ℝ) = 0 := by
      rw [hq, Rat.cast_zero]
    simpa [P, fluxReal, Rat.cast_sum, Rat.cast_mul, reactionVectorQ_cast] using hcast
  exact ⟨P.toADAShelfDecomposition, kShelf_toADAConfluences P cert.fluxReal hα hlower, hμ0, hsc⟩

/-- **Soundness of the finite rational certificate verifier (multistationarity capacity).** -/
theorem sound_hasMultistationarityCapacity {N : Network S} {k : ℕ}
    {cert : N.ShelfRationalCert k} (hv : cert.isValid = true) :
    N.HasMultistationarityCapacity :=
  adaFeasible_implies_capacity N (sound_adaFeasible hv)

/-- **Soundness of the finite rational certificate verifier (DOA feasibility, leaf M7).** -/
theorem sound_doaFeasible {N : Network S} {k : ℕ}
    {cert : N.ShelfRationalCert k} (hv : cert.isValid = true) :
    N.DOAFeasible :=
  capacity_implies_doaFeasible N (sound_hasMultistationarityCapacity hv)

/-- **Soundness of the finite rational certificate verifier (`ShelfDependenceFamily`, leaf M7).** -/
theorem sound_shelfDependenceFamily {N : Network S} {k : ℕ}
    {cert : N.ShelfRationalCert k} (hv : cert.isValid = true) :
    Nonempty N.ShelfDependenceFamily := by
  obtain ⟨_, _, hflux, hne, hpair, hbal⟩ := valid_unpack hv
  let P : N.KShelfPartition k cert.μReal :=
    { shelf := cert.shelf
      nonempty := hne
      cover := fun r => ⟨cert.shelfOf r, by simp [shelf]⟩
      disjoint := fun i j hij => by
        refine Finset.disjoint_left.mpr fun r hri hrj => ?_
        have hi : cert.shelfOf r = i := (Finset.mem_filter.mp hri).2
        have hj : cert.shelfOf r = j := (Finset.mem_filter.mp hrj).2
        exact hij (hi.symm.trans hj)
      pairingVal := fun i => (cert.pairingVal i : ℝ)
      pairing_const := fun i r hr => by
        have hi : cert.shelfOf r = i := (Finset.mem_filter.mp hr).2
        unfold μReal
        rw [← complexPairingQ_cast, hpair r, hi] }
  have hα : ∀ r : N.R, 0 < cert.fluxReal r := fun r => Rat.cast_pos.mpr (hflux r)
  have hlower : ∀ i : Fin k, ∀ s : S,
      ∑ r ∈ P.shelf i, cert.fluxReal r * N.reactionVector r s = 0 := by
    intro i s
    have hq := hbal i s
    have hcast : ((∑ r ∈ cert.shelf i, cert.flux r * N.reactionVectorQ r s : ℚ) : ℝ) = 0 := by
      rw [hq, Rat.cast_zero]
    simpa [P, fluxReal, Rat.cast_sum, Rat.cast_mul, reactionVectorQ_cast] using hcast
  exact ⟨kShelf_shelfDependenceFamily P cert.fluxReal hα hlower⟩

end ShelfRationalCert

/-! ## Part 4: Concrete kernel-verified rational DOA / ADA certificates (non-vacuity) -/

namespace DOARationalExample

/-- A 2-species deficiency-one network: `0 → A`, `0 → B`, `A + B → 0`. -/
def N : Network (Fin 2) where
  R := Fin 3
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => ⟨fun _ => 0, fun i => if i = 0 then 1 else 0⟩
    | 1 => ⟨fun _ => 0, fun i => if i = 1 then 1 else 0⟩
    | 2 => ⟨fun _ => 1, fun _ => 0⟩

/-- A rational 1-shelf certificate for `N` with `μ = (1, -1)`, `σ = (1, -1)`, `flux = (1, 1, 1)`. -/
def cert : N.ShelfRationalCert 1 where
  μ := ![1, -1]
  σCoeff := ![1, -1, 0]
  flux := ![1, 1, 1]
  shelfOf := fun _ => 0
  pairingVal := ![0]

/-- Verified by kernel reduction (no `native_decide`). -/
theorem cert_valid : cert.isValid = true := by
  simp only [ShelfRationalCert.isValid, decide_eq_true_eq]
  refine ⟨⟨0, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · dsimp only
      have h0 : cert.stoichVec 0 = 1 := by
        change ∑ r : Fin 3, cert.σCoeff r * N.reactionVectorQ r 0 = 1
        simp [cert, reactionVectorQ, N, Fin.sum_univ_three]
      change (0 < cert.stoichVec 0 ↔ 0 < cert.μ 0) ∧ (cert.stoichVec 0 < 0 ↔ cert.μ 0 < 0)
      rw [h0]; simp [cert]
    · dsimp only
      have h1 : cert.stoichVec 1 = -1 := by
        change ∑ r : Fin 3, cert.σCoeff r * N.reactionVectorQ r 1 = -1
        simp [cert, reactionVectorQ, N, Fin.sum_univ_three]
      change (0 < cert.stoichVec 1 ↔ 0 < cert.μ 1) ∧ (cert.stoichVec 1 < 0 ↔ cert.μ 1 < 0)
      rw [h1]; simp [cert]
  · intro r; fin_cases r <;> simp [cert]
  · intro i; fin_cases i; exact ⟨(0 : Fin 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro r; fin_cases r <;> simp [cert, complexPairingQ, N, Fin.sum_univ_two]
  · intro i s
    fin_cases i
    fin_cases s
    · change ∑ r ∈ (Finset.univ : Finset (Fin 3)).filter (fun _ => (0 : Fin 1) = 0),
        cert.flux r * N.reactionVectorQ r 0 = 0
      simp [cert, reactionVectorQ, N, Fin.sum_univ_three]
    · change ∑ r ∈ (Finset.univ : Finset (Fin 3)).filter (fun _ => (0 : Fin 1) = 0),
        cert.flux r * N.reactionVectorQ r 1 = 0
      simp [cert, reactionVectorQ, N, Fin.sum_univ_three]

/-- Non-vacuity: the decidable certificate proves multistationarity capacity for `N`. -/
theorem hasCapacity : N.HasMultistationarityCapacity :=
  cert.sound_hasMultistationarityCapacity cert_valid

/-- Non-vacuity: the decidable certificate proves `ADAFeasible` for `N`. -/
theorem adaFeasible : N.ADAFeasible :=
  cert.sound_adaFeasible cert_valid

end DOARationalExample

namespace TwoShelfRationalExample

/-- A 2-species, 6-reaction, 2-shelf network:
- Shelf 0 (pairing `0` at `μ = (1, -1)`): `0 → A`, `0 → B`, `A + B → 0`
- Shelf 1 (pairing `1` at `μ = (1, -1)`): `A → 2A`, `A → A + B`, `2A + B → A`. -/
def N : Network (Fin 2) where
  R := Fin 6
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => ⟨fun _ => 0, fun i => if i = 0 then 1 else 0⟩
    | 1 => ⟨fun _ => 0, fun i => if i = 1 then 1 else 0⟩
    | 2 => ⟨fun _ => 1, fun _ => 0⟩
    | 3 => ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 2 else 0⟩
    | 4 => ⟨fun i => if i = 0 then 1 else 0, fun _ => 1⟩
    | 5 => ⟨fun i => if i = 0 then 2 else 1, fun i => if i = 0 then 1 else 0⟩

/-- A genuine 2-shelf (`k = 2`) rational certificate with distinct shelf pairings `0` and `1`. -/
def cert : N.ShelfRationalCert 2 where
  μ := ![1, -1]
  σCoeff := ![1, -1, 0, 0, 0, 0]
  flux := ![1, 1, 1, 1, 1, 1]
  shelfOf := ![0, 0, 0, 1, 1, 1]
  pairingVal := ![0, 1]

/-- Verified by kernel reduction (no `native_decide`), exercising `k = 2` distinct shelves. -/
theorem cert_valid : cert.isValid = true := by
  simp only [ShelfRationalCert.isValid, decide_eq_true_eq]
  refine ⟨⟨0, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · dsimp only
      have h0 : cert.stoichVec 0 = 1 := by
        change ∑ r : Fin 6, cert.σCoeff r * N.reactionVectorQ r 0 = 1
        simp [cert, reactionVectorQ, N, Fin.sum_univ_six]
      change (0 < cert.stoichVec 0 ↔ 0 < cert.μ 0) ∧ (cert.stoichVec 0 < 0 ↔ cert.μ 0 < 0)
      rw [h0]; simp [cert]
    · dsimp only
      have h1 : cert.stoichVec 1 = -1 := by
        change ∑ r : Fin 6, cert.σCoeff r * N.reactionVectorQ r 1 = -1
        simp [cert, reactionVectorQ, N, Fin.sum_univ_six]
      change (0 < cert.stoichVec 1 ↔ 0 < cert.μ 1) ∧ (cert.stoichVec 1 < 0 ↔ cert.μ 1 < 0)
      rw [h1]; simp [cert]
  · intro r; fin_cases r <;> simp [cert]
  · intro i
    fin_cases i
    · exact ⟨(0 : Fin 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · exact ⟨(3 : Fin 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro r
    fin_cases r
    · simp [cert, complexPairingQ, N]
    · simp [cert, complexPairingQ, N]
    · simp [cert, complexPairingQ, N, Fin.sum_univ_two]
    · simp [cert, complexPairingQ, N]
    · simp [cert, complexPairingQ, N]
    · simp [cert, complexPairingQ, N, Fin.sum_univ_two]; norm_num
  · intro i s
    fin_cases i
    · rw [ShelfRationalCert.shelf, Finset.sum_filter]
      change ∑ r : Fin 6, (if cert.shelfOf r = 0 then cert.flux r * N.reactionVectorQ r s else 0) = 0
      fin_cases s <;> simp [cert, reactionVectorQ, N, Fin.sum_univ_six]
    · rw [ShelfRationalCert.shelf, Finset.sum_filter]
      change ∑ r : Fin 6, (if cert.shelfOf r = 1 then cert.flux r * N.reactionVectorQ r s else 0) = 0
      fin_cases s <;> simp [cert, reactionVectorQ, N, Fin.sum_univ_six]

/-- Non-vacuity: the 2-shelf certificate proves multistationarity capacity for `N`. -/
theorem hasCapacity : N.HasMultistationarityCapacity :=
  cert.sound_hasMultistationarityCapacity cert_valid

/-- Non-vacuity: the 2-shelf certificate proves `ADAFeasible` for `N`. -/
theorem adaFeasible : N.ADAFeasible :=
  cert.sound_adaFeasible cert_valid

/-- Non-vacuity of the exponential Vandermonde criterion on the 2 distinct shelf pairings `0, 1`. -/
theorem vandermonde_det_ne_zero : (vandermondeExpMatrix ![(0 : ℝ), 1]).det ≠ 0 := by
  refine vandermondeExpMatrix_det_ne_zero fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp_all

end TwoShelfRationalExample

end Network

end CRNT
