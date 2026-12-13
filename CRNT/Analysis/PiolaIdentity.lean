import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Piola Identity and Pullback Divergence Formula

This module proves the differential-calculus core of Heinz's (1959) analytic Brouwer degree:

1. **Jacobi's formula** (`hasFDerivAt_matrix_det`): for any differentiable family of `n × n`
   matrices `A : E → Matrix (Fin n) (Fin n) ℝ`, the derivative of `det ∘ A` is
   `∑ r, ∑ c, adjugate (A x) c r • D(A_{r,c})(x)`.
2. **Piola identity** (`piola_identity`): for any `C²` map `f : (Fin n → ℝ) → (Fin n → ℝ)` at `x`,
   the column-divergence of the adjugate Jacobian matrix vanishes identically:
   `∑ i, ∂_i (adjugate (Df) i j) = 0`.
3. **Pullback divergence identity** (`pullback_divergence_identity`): for `f ∈ C²` and `v ∈ C¹`,
   `div_x (adjugate (Df(x)) · v(f(x))) = (div v)(f(x)) · det (Df(x))`.
4. **Homotopy divergence-free identity** (`homotopy_piola_div_zero`): for any `C²` homotopy
   `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` and `C¹` scalar weight `φ`,
   `∂_t (φ(H) det D_x H) - div_x (φ(H) adj(D_x H) ∂_t H) = 0`.

All proofs are coordinate-free in `n : ℕ`, use no `sorry` and no custom axioms.
-/

open scoped BigOperators Matrix ContDiff
open Matrix Finset

namespace CRNT
namespace AnalyticDegree

section LinearAlgebraHelpers

variable {n : ℕ}

/-- The Jacobian matrix of `f : (Fin n → ℝ) → (Fin n → ℝ)` at `x`:
entry `(r, c)` is `∂_c f_r(x) = fderiv ℝ f x (Pi.single c 1) r`. -/
noncomputable def jacMatrix (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r c => fderiv ℝ f x (Pi.single c 1) r

lemma jacMatrix_eq_toMatrix' (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacMatrix f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap := by
  ext r c
  simp [jacMatrix, LinearMap.toMatrix'_apply]

lemma jacMatrix_det_eq_fderiv_det (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (jacMatrix f x).det = LinearMap.det (fderiv ℝ f x).toLinearMap := by
  rw [jacMatrix_eq_toMatrix', LinearMap.det_toMatrix']

lemma jacMatrix_mulVec (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    (jacMatrix f x).mulVec v = fderiv ℝ f x v := by
  rw [jacMatrix_eq_toMatrix']
  simp

/-- Sum of a symmetric bilinear array against a skew-symmetric one vanishes identically. -/
lemma sum_symm_skew_eq_zero {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ)
    (ha : ∀ i k, a i k = a k i) (hb : ∀ i k, b i k = -b k i) :
    ∑ i : ι, ∑ k : ι, a i k * b i k = 0 := by
  have h1 : (∑ i : ι, ∑ k : ι, a i k * b i k) = -(∑ i : ι, ∑ k : ι, a i k * b i k) := by
    calc ∑ i : ι, ∑ k : ι, a i k * b i k
        = ∑ k : ι, ∑ i : ι, a i k * b i k := Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, a k i * (-b k i) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
            rw [ha i k, hb i k]
      _ = -(∑ k : ι, ∑ i : ι, a k i * b k i) := by
            simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- Swapping the vectors placed in two distinct rows `j ≠ r` negates the determinant. -/
lemma det_updateRow_updateRow_skew (M : Matrix (Fin n) (Fin n) ℝ)
    {j r : Fin n} (hjr : j ≠ r) (u v : Fin n → ℝ) :
    ((M.updateRow j u).updateRow r v).det = -((M.updateRow j v).updateRow r u).det := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap j r
  have hsub : ((M.updateRow j u).updateRow r v).submatrix τ id =
      (M.updateRow j v).updateRow r u := by
    ext a b
    simp only [submatrix_apply, id_eq, updateRow_apply]
    by_cases ha_r : a = r
    · have hτr : τ a = j := by rw [ha_r]; exact Equiv.swap_apply_right j r
      rw [hτr, ha_r]; simp [hjr]
    · by_cases ha_j : a = j
      · have hτj : τ a = r := by rw [ha_j]; exact Equiv.swap_apply_left j r
        rw [hτj, ha_j]; simp [hjr]
      · have hτa : τ a = a := Equiv.swap_apply_of_ne_of_ne ha_j ha_r
        rw [hτa]; simp [ha_r, ha_j]
  have hdet := Matrix.det_permute τ ((M.updateRow j u).updateRow r v)
  rw [hsub] at hdet
  have hsign : (Equiv.Perm.sign τ : ℝ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hjr]
  rw [hsign] at hdet
  linarith

/-- Linear expansion of `det (M.updateRow r w)` into standard basis vectors `Pi.single c 1`. -/
lemma det_updateRow_eq_sum_adjugate (M : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (w : Fin n → ℝ) :
    (M.updateRow r w).det = ∑ c : Fin n, w c * M.adjugate c r := by
  have hw : w = ∑ c : Fin n, w c • Pi.single c (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  have hlin : ∀ (s : Finset (Fin n)),
      (M.updateRow r (∑ c ∈ s, w c • Pi.single c (1 : ℝ))).det =
        ∑ c ∈ s, w c * (M.updateRow r (Pi.single c 1)).det := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero r (by simp)
    | cons a s ha ih =>
      rw [Finset.sum_cons, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ih, Finset.sum_cons]
  rw [hlin Finset.univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.adjugate_apply]

end LinearAlgebraHelpers

section MatrixDetDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Product rule for finite products of real-valued functions with `HasFDerivAt`. -/
lemma hasFDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y => ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ k ∈ s.erase i, g k x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have hga : HasFDerivAt (g a) (g' a) x := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hmul := hga.mul (ih hgs)
    have hfun : (fun y => ∏ i ∈ insert a s, g i y) =
        fun y => g a y * ∏ i ∈ s, g i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    ext v
    simp only [add_apply, smul_apply, sum_apply,
      smul_eq_mul, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert ha_not]
    ring

/-- **Jacobi's formula (row form)**: the Fréchet derivative of `y ↦ (A y).det` at `x` applied to `v`
is `∑ r, ((A x).updateRow r (fun c => A' r c v)).det`. -/
lemma hasFDerivAt_matrix_det_row {A : E → Matrix (Fin n) (Fin n) ℝ}
    {A' : Fin n → Fin n → E →L[ℝ] ℝ} {x : E}
    (hA : ∀ r c, HasFDerivAt (fun y => A y r c) (A' r c) x) :
    HasFDerivAt (fun y => (A y).det)
      (∑ r : Fin n, ∑ c : Fin n, (A x).adjugate c r • A' r c) x := by
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasFDerivAt (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, A y (σ r) r)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ r : Fin n, (∏ k ∈ Finset.univ.erase r, A x (σ k) k) • A' (σ r) r) x := by
    intro σ
    have hprod := hasFDerivAt_finset_prod Finset.univ
      (g := fun r y => A y (σ r) r) (g' := fun r => A' (σ r) r)
      (fun r _ => hA (σ r) r)
    exact hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ
  have hfun : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, A y (σ r) r := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  convert hsum using 1
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul]
  -- Evaluate the LHS via `det_updateRow_eq_sum_adjugate`
  have hlhs : (∑ r : Fin n, ∑ c : Fin n, (A x).adjugate c r * A' r c v) =
      ∑ r : Fin n, ((A x).updateRow r (fun c => A' r c v)).det := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [det_updateRow_eq_sum_adjugate]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [hlhs]
  -- Expand each updated-row determinant via `Matrix.det_apply`
  have hexp : ∀ r : Fin n,
      ((A x).updateRow r (fun c => A' r c v)).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ k ∈ Finset.univ.erase (σ⁻¹ r), A x (σ k) k) * A' r (σ⁻¹ r) v) := by
    intro r
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (σ⁻¹ r))]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hne : σ k ≠ r := by
        intro heq
        have hk' : k = σ⁻¹ r := by simp [← heq]
        exact (Finset.mem_erase.mp hk).1 hk'
      simp [Matrix.updateRow_ne hne]
    · simp [Matrix.updateRow_self]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  -- Reindex `r` by `σ` (sending `r ↦ σ r`)
  refine Fintype.sum_equiv σ.symm _ _ fun r => ?_
  simp only [Equiv.apply_symm_apply, Equiv.Perm.inv_def]

/-- Corollary: `HasFDerivAt` for an updated-row determinant with row `j` fixed to `u`. -/
lemma hasFDerivAt_det_updateRow_const {A : E → Matrix (Fin n) (Fin n) ℝ}
    {A' : Fin n → Fin n → E →L[ℝ] ℝ} {x : E}
    (hA : ∀ r c, HasFDerivAt (fun y => A y r c) (A' r c) x) (j : Fin n) (u : Fin n → ℝ) :
    HasFDerivAt (fun y => ((A y).updateRow j u).det)
      (∑ r ∈ Finset.univ.erase j, ∑ c : Fin n,
        ((A x).updateRow j u).adjugate c r • A' r c) x := by
  let B : E → Matrix (Fin n) (Fin n) ℝ := fun y => (A y).updateRow j u
  let B' : Fin n → Fin n → E →L[ℝ] ℝ := fun r c => if r = j then 0 else A' r c
  have hB : ∀ r c, HasFDerivAt (fun y => B y r c) (B' r c) x := by
    intro r c
    by_cases hr : r = j
    · subst hr
      simp only [B, B', Matrix.updateRow_self, ↓reduceIte]
      exact hasFDerivAt_const (u c) x
    · simp only [B, B', Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hA r c
  have hd := hasFDerivAt_matrix_det_row hB
  convert hd using 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hj0 : (∑ c : Fin n, (B x).adjugate c j • B' j c) = 0 := by
    simp [B']
  rw [hj0, zero_add]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [B, B', hrj]

/-- Explicit derivative formula for `y ↦ (A y).adjugate i j` in direction `v`. -/
lemma hasFDerivAt_matrix_adjugate {A : E → Matrix (Fin n) (Fin n) ℝ}
    {A' : Fin n → Fin n → E →L[ℝ] ℝ} {x : E}
    (hA : ∀ r c, HasFDerivAt (fun y => A y r c) (A' r c) x) (i j : Fin n) :
    HasFDerivAt (fun y => (A y).adjugate i j)
      (∑ r ∈ Finset.univ.erase j, ∑ c : Fin n,
        ((A x).updateRow j (Pi.single i 1)).adjugate c r • A' r c) x := by
  have hfun : (fun y => (A y).adjugate i j) =
      fun y => ((A y).updateRow j (Pi.single i 1)).det := by
    funext y; exact Matrix.adjugate_apply (A y) i j
  rw [hfun]
  exact hasFDerivAt_det_updateRow_const hA j (Pi.single i 1)

end MatrixDetDerivative

section PiolaAndPullback

variable {n : ℕ}

/-- Coordinate evaluation of a `C²` map's first derivative has `HasFDerivAt` given by the
second Fréchet derivative. -/
lemma hasFDerivAt_fderiv_apply_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
      have h2 : ContDiffAt ℝ (1 + 1 : ℕ∞) f x := hf
      exact h2.fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hdiff.hasFDerivAt

/-- Component `(r, c)` of `jacMatrix f` has `HasFDerivAt` when `f` is `C²` at `x`. -/
lemma hasFDerivAt_jacMatrix_entry {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (r c : Fin n) :
    HasFDerivAt (fun y => jacMatrix f y r c)
      ((ContinuousLinearMap.proj (R := ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single c 1)).comp
          (fderiv ℝ (fderiv ℝ f) x))) x := by
  have h1 := hasFDerivAt_fderiv_apply_coord hf (Pi.single c 1)
  exact (ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt.comp x h1

/-- **The Piola Identity**: for any `C²` map `f : (Fin n → ℝ) → (Fin n → ℝ)` at `x`,
for every column index `j`, the divergence of the `j`-th column of `adjugate (Df)` vanishes:
`∑ i, ∂_i (adjugate (Df) i j) = 0`. -/
theorem piola_identity {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin n) :
    ∑ i : Fin n,
      fderiv ℝ (fun y => (jacMatrix f y).adjugate i j) x (Pi.single i 1) = 0 := by
  have hA : ∀ r c, HasFDerivAt (fun y => jacMatrix f y r c)
      ((ContinuousLinearMap.proj (R := ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single c 1)).comp
          (fderiv ℝ (fderiv ℝ f) x))) x :=
    fun r c => hasFDerivAt_jacMatrix_entry hf r c
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y => (jacMatrix f y).adjugate i j) x (Pi.single i 1) =
        ∑ r ∈ Finset.univ.erase j, ∑ c : Fin n,
          (fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single c 1) r) *
            (((jacMatrix f x).updateRow j (Pi.single i 1)).updateRow r (Pi.single c 1)).det := by
    intro i
    have hd := hasFDerivAt_matrix_adjugate hA i j
    rw [hd.fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.adjugate_apply, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hjr : j ≠ r := (Finset.mem_erase.mp hr).1.symm
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  refine sum_symm_skew_eq_zero
    (fun i c => fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single c 1) r)
    (fun i c => (((jacMatrix f x).updateRow j (Pi.single i 1)).updateRow r (Pi.single c 1)).det)
    (fun i c => by rw [hsymm (Pi.single i 1) (Pi.single c 1)])
    (fun i c => det_updateRow_updateRow_skew (jacMatrix f x) hjr (Pi.single i 1) (Pi.single c 1))

/-- **Pullback Divergence Identity**: for `f ∈ C²` at `x` and `v` differentiable at `f x`,
the pullback vector field `W i y := ∑ j, adjugate (Df y) i j * v (f y) j` is differentiable at `x`
and its divergence equals `(div v)(f x) * det (Df x)`. -/
theorem pullback_divergence_identity {f v : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v (f x)) :
    (∀ i : Fin n, DifferentiableAt ℝ
      (fun y => ∑ j : Fin n, (jacMatrix f y).adjugate i j * v (f y) j) x) ∧
    (∑ i : Fin n, fderiv ℝ
      (fun y => ∑ j : Fin n, (jacMatrix f y).adjugate i j * v (f y) j) x (Pi.single i 1)) =
      (∑ j : Fin n, fderiv ℝ (fun z => v z j) (f x) (Pi.single j 1)) * (jacMatrix f x).det := by
  have hA : ∀ r c, DifferentiableAt ℝ (fun y => jacMatrix f y r c) x :=
    fun r c => (hasFDerivAt_jacMatrix_entry hf r c).differentiableAt
  have hadj : ∀ i j, DifferentiableAt ℝ (fun y => (jacMatrix f y).adjugate i j) x :=
    fun i j => (hasFDerivAt_matrix_adjugate
      (fun r c => hasFDerivAt_jacMatrix_entry hf r c) i j).differentiableAt
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hvj : ∀ j, DifferentiableAt ℝ (fun z => v z j) (f x) := fun j => by
    change DifferentiableAt ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) ∘ v) (f x)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).differentiableAt.comp (f x) hv
  have hvcomp : ∀ j, DifferentiableAt ℝ (fun y => v (f y) j) x := fun j =>
    (hvj j).comp x hf1
  have hdiffW : ∀ i, DifferentiableAt ℝ
      (fun y => ∑ j : Fin n, (jacMatrix f y).adjugate i j * v (f y) j) x :=
    fun i => DifferentiableAt.fun_sum fun j _ => (hadj i j).mul (hvcomp j)
  refine ⟨hdiffW, ?_⟩
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y => ∑ j : Fin n, (jacMatrix f y).adjugate i j * v (f y) j) x (Pi.single i 1) =
        ∑ j : Fin n,
          (fderiv ℝ (fun y => (jacMatrix f y).adjugate i j) x (Pi.single i 1) * v (f x) j +
            (jacMatrix f x).adjugate i j *
              fderiv ℝ (fun z => v z j) (f x) (fderiv ℝ f x (Pi.single i 1))) := by
    intro i
    have hsum : HasFDerivAt
        (fun y => ∑ j : Fin n, (jacMatrix f y).adjugate i j * v (f y) j)
        (∑ j : Fin n,
          ((jacMatrix f x).adjugate i j • (fderiv ℝ (fun z => v z j) (f x)).comp (fderiv ℝ f x) +
            v (f x) j • fderiv ℝ (fun y => (jacMatrix f y).adjugate i j) x)) x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hadj i j).hasFDerivAt.mul ((hvj j).hasFDerivAt.comp x hf1.hasFDerivAt)
    rw [hsum.fderiv]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  -- First double sum vanishes by Piola identity
  have hpart1 : (∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ (fun y => (jacMatrix f y).adjugate i j) x (Pi.single i 1) * v (f x) j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, piola_identity hf j, zero_mul]
  rw [hpart1, zero_add]
  -- Expand `fderiv ℝ f x (Pi.single i 1) = ∑ k, jacMatrix f x k i • Pi.single k 1`
  have hexp_vec : ∀ i : Fin n,
      fderiv ℝ f x (Pi.single i 1) = ∑ k : Fin n, jacMatrix f x k i • Pi.single k (1 : ℝ) := by
    intro i
    ext k
    simp [jacMatrix, Finset.sum_apply, Pi.single_apply]
  have hpart2 : ∀ i j : Fin n,
      fderiv ℝ (fun z => v z j) (f x) (fderiv ℝ f x (Pi.single i 1)) =
        ∑ k : Fin n, jacMatrix f x k i * fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1) := by
    intro i j
    rw [hexp_vec i, map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul]
  simp_rw [hpart2, Finset.mul_sum]
  -- Swap sums to group `∑ i, jacMatrix f x k i * (jacMatrix f x).adjugate i j`
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (jacMatrix f x).adjugate i j *
          (jacMatrix f x k i * fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1))
      = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
          (jacMatrix f x).adjugate i j *
            (jacMatrix f x k i * fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1)) :=
        Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
          (jacMatrix f x k i * (jacMatrix f x).adjugate i j) *
            fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
          ((jacMatrix f x * (jacMatrix f x).adjugate) k j) *
            fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, Matrix.mul_apply]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          ((if k = j then (jacMatrix f x).det else 0) *
            fderiv ℝ (fun z => v z j) (f x) (Pi.single k 1)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hkj : k = j <;> simp [hkj]
    _ = (∑ j : Fin n, fderiv ℝ (fun z => v z j) (f x) (Pi.single j 1)) *
          (jacMatrix f x).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]

end PiolaAndPullback

section HomotopyPiola

variable {n : ℕ}

/-- Spatial Jacobian matrix of a homotopy `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` at `(t, x)`. -/
noncomputable def homotopySpatialJac (H : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (p : ℝ × (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => fderiv ℝ H p (0, Pi.single c 1) r

/-- Time partial derivative of a homotopy `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` at `(t, x)`. -/
noncomputable def homotopyTimeDeriv (H : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (p : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  fderiv ℝ H p (1, 0)

lemma homotopySpatialJac_eq_jacMatrix {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} (hH : DifferentiableAt ℝ H (t, x)) :
    homotopySpatialJac H (t, x) = jacMatrix (fun y => H (t, y)) x := by
  ext r c
  have hcomp : HasFDerivAt (fun y => H (t, y))
      ((fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) x :=
    hH.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [jacMatrix, hcomp.fderiv]
  rfl

lemma hasFDerivAt_homotopySpatialJac_entry {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {p : ℝ × (Fin n → ℝ)} (hH : ContDiffAt ℝ 2 H p) (r c : Fin n) :
    HasFDerivAt (fun q => homotopySpatialJac H q r c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (0, Pi.single c 1)).comp
          (fderiv ℝ (fderiv ℝ H) p))) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).hasFDerivAt.comp p
    (hasFDerivAt_fderiv_apply_coord hH (0, Pi.single c 1))

lemma hasFDerivAt_homotopyTimeDeriv_entry {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {p : ℝ × (Fin n → ℝ)} (hH : ContDiffAt ℝ 2 H p) (r : Fin n) :
    HasFDerivAt (fun q => homotopyTimeDeriv H q r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (1, 0)).comp
          (fderiv ℝ (fderiv ℝ H) p))) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).hasFDerivAt.comp p
    (hasFDerivAt_fderiv_apply_coord hH (1, 0))

/-- Spatial Piola identity for a `C²` homotopy `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)`:
`∑ i, ∂_{x_i} (adjugate (D_x H) i j) = 0`. -/
lemma homotopy_spatial_piola {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {p : ℝ × (Fin n → ℝ)}
    (hH : ContDiffAt ℝ 2 H p) (j : Fin n) :
    ∑ i : Fin n,
      fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p (0, Pi.single i 1) = 0 := by
  have hA := fun r c => hasFDerivAt_homotopySpatialJac_entry hH r c
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p (0, Pi.single i 1) =
        ∑ r ∈ Finset.univ.erase j, ∑ c : Fin n,
          (fderiv ℝ (fderiv ℝ H) p (0, Pi.single i 1) (0, Pi.single c 1) r) *
            (((homotopySpatialJac H p).updateRow j (Pi.single i 1)).updateRow r
              (Pi.single c 1)).det := by
    intro i
    have hd := hasFDerivAt_matrix_adjugate hA i j
    rw [hd.fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.adjugate_apply, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hjr : j ≠ r := (Finset.mem_erase.mp hr).1.symm
  have hsymm := hH.isSymmSndFDerivAt (by simp)
  refine sum_symm_skew_eq_zero
    (fun i c => fderiv ℝ (fderiv ℝ H) p (0, Pi.single i 1) (0, Pi.single c 1) r)
    (fun i c => (((homotopySpatialJac H p).updateRow j (Pi.single i 1)).updateRow r
      (Pi.single c 1)).det)
    (fun i c => by rw [hsymm (0, Pi.single i 1) (0, Pi.single c 1)])
    (fun i c => det_updateRow_updateRow_skew (homotopySpatialJac H p) hjr
      (Pi.single i 1) (Pi.single c 1))

/-- **Homotopy Divergence-Free Identity** (Heinz 1959):
for a `C²` homotopy `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` and a differentiable weight
`φ : (Fin n → ℝ) → ℝ`, the `(n+1)`-dimensional current
`V₀(t, x) = φ(H(t,x)) · det(D_x H(t,x))`,
`V_i(t, x) = -φ(H(t,x)) · (adj(D_x H(t,x)) · ∂_t H(t,x))_i`
is differentiable at `p` and satisfies `∂_t V₀ + ∑ i, ∂_{x_i} V_i = 0`. -/
theorem homotopy_piola_div_zero {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {p : ℝ × (Fin n → ℝ)}
    (hH : ContDiffAt ℝ 2 H p) (hφ : DifferentiableAt ℝ φ (H p)) :
    DifferentiableAt ℝ (fun q => φ (H q) * (homotopySpatialJac H q).det) p ∧
    (∀ i : Fin n, DifferentiableAt ℝ
      (fun q => -(φ (H q) * ∑ j : Fin n,
        (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j)) p) ∧
    (fderiv ℝ (fun q => φ (H q) * (homotopySpatialJac H q).det) p (1, 0) +
      ∑ i : Fin n, fderiv ℝ
        (fun q => -(φ (H q) * ∑ j : Fin n,
          (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j)) p
          (0, Pi.single i 1)) = 0 := by
  have hH1 : DifferentiableAt ℝ H p := hH.differentiableAt (by norm_num)
  have hφH : DifferentiableAt ℝ (fun q => φ (H q)) p := hφ.comp p hH1
  have hA := fun r c => hasFDerivAt_homotopySpatialJac_entry hH r c
  have hT := fun r => hasFDerivAt_homotopyTimeDeriv_entry hH r
  have hdet := hasFDerivAt_matrix_det_row hA
  have hadj : ∀ i j, HasFDerivAt (fun q => (homotopySpatialJac H q).adjugate i j) _ p :=
    fun i j => hasFDerivAt_matrix_adjugate hA i j
  have hV0_diff : DifferentiableAt ℝ (fun q => φ (H q) * (homotopySpatialJac H q).det) p :=
    hφH.mul hdet.differentiableAt
  have hW_diff : ∀ i, DifferentiableAt ℝ
      (fun q => ∑ j : Fin n,
        (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j) p :=
    fun i => DifferentiableAt.fun_sum fun j _ =>
      (hadj i j).differentiableAt.mul (hT j).differentiableAt
  have hVi_diff : ∀ i, DifferentiableAt ℝ
      (fun q => -(φ (H q) * ∑ j : Fin n,
        (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j)) p :=
    fun i => (hφH.mul (hW_diff i)).neg
  refine ⟨hV0_diff, hVi_diff, ?_⟩
  -- Compute `∂_t V₀`
  have hdV0 : fderiv ℝ (fun q => φ (H q) * (homotopySpatialJac H q).det) p (1, 0) =
      fderiv ℝ φ (H p) (homotopyTimeDeriv H p) * (homotopySpatialJac H p).det +
        φ (H p) * ∑ r : Fin n, ∑ c : Fin n,
          (homotopySpatialJac H p).adjugate c r *
            fderiv ℝ (fderiv ℝ H) p (1, 0) (0, Pi.single c 1) r := by
    have hm : HasFDerivAt (fun q => φ (H q) * (homotopySpatialJac H q).det)
        (φ (H p) • (∑ r : Fin n, ∑ c : Fin n, (homotopySpatialJac H p).adjugate c r •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).comp
            ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (0, Pi.single c 1)).comp
              (fderiv ℝ (fderiv ℝ H) p)))) +
          (homotopySpatialJac H p).det • ((fderiv ℝ φ (H p)).comp (fderiv ℝ H p))) p :=
      (hφ.hasFDerivAt.comp p hH1.hasFDerivAt).mul hdet
    rw [hm.fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      homotopyTimeDeriv]
    ring
  -- Compute each `∂_{x_i} V_i`
  have hdVi : ∀ i : Fin n,
      fderiv ℝ (fun q => -(φ (H q) * ∑ j : Fin n,
          (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j)) p (0, Pi.single i 1) =
        -(fderiv ℝ φ (H p) (fderiv ℝ H p (0, Pi.single i 1)) *
            (∑ j : Fin n, (homotopySpatialJac H p).adjugate i j * homotopyTimeDeriv H p j) +
          φ (H p) * ∑ j : Fin n,
            (fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p (0, Pi.single i 1) *
                homotopyTimeDeriv H p j +
              (homotopySpatialJac H p).adjugate i j *
                fderiv ℝ (fderiv ℝ H) p (0, Pi.single i 1) (1, 0) j)) := by
    intro i
    have hsumW : HasFDerivAt
        (fun q => ∑ j : Fin n, (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j)
        (∑ j : Fin n,
          ((homotopySpatialJac H p).adjugate i j •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
                ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (1, 0)).comp
                  (fderiv ℝ (fderiv ℝ H) p))) +
            homotopyTimeDeriv H p j •
              fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p)) p :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hadj i j).differentiableAt.hasFDerivAt.mul (hT j)
    have hprod : HasFDerivAt
        (fun q => -(φ (H q) * ∑ j : Fin n,
          (homotopySpatialJac H q).adjugate i j * homotopyTimeDeriv H q j))
        (-(φ (H p) •
            (∑ j : Fin n,
              ((homotopySpatialJac H p).adjugate i j •
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
                    ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (1, 0)).comp
                      (fderiv ℝ (fderiv ℝ H) p))) +
                homotopyTimeDeriv H p j •
                  fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p)) +
          (∑ j : Fin n, (homotopySpatialJac H p).adjugate i j * homotopyTimeDeriv H p j) •
            ((fderiv ℝ φ (H p)).comp (fderiv ℝ H p)))) p :=
      ((hφ.hasFDerivAt.comp p hH1.hasFDerivAt).mul hsumW).neg
    rw [hprod.fderiv]
    simp only [neg_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    congr 1
    rw [add_comm]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdV0]
  simp_rw [hdVi]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  -- Part A: derivative hits `φ(H)`
  have hpartA :
      ∑ i : Fin n, fderiv ℝ φ (H p) (fderiv ℝ H p (0, Pi.single i 1)) *
        (∑ j : Fin n, (homotopySpatialJac H p).adjugate i j * homotopyTimeDeriv H p j) =
      fderiv ℝ φ (H p) (homotopyTimeDeriv H p) * (homotopySpatialJac H p).det := by
    have hexp_vec : ∀ i : Fin n,
        fderiv ℝ H p (0, Pi.single i 1) =
          ∑ k : Fin n, homotopySpatialJac H p k i • Pi.single k (1 : ℝ) := by
      intro i; ext k; simp [homotopySpatialJac, Finset.sum_apply, Pi.single_apply]
    have hlin_phi : ∀ i : Fin n,
        fderiv ℝ φ (H p) (fderiv ℝ H p (0, Pi.single i 1)) =
          ∑ k : Fin n, homotopySpatialJac H p k i * fderiv ℝ φ (H p) (Pi.single k 1) := by
      intro i; rw [hexp_vec i, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul]
    have hlin_T : fderiv ℝ φ (H p) (homotopyTimeDeriv H p) =
        ∑ k : Fin n, homotopyTimeDeriv H p k * fderiv ℝ φ (H p) (Pi.single k 1) := by
      have hTvec : homotopyTimeDeriv H p =
          ∑ k : Fin n, homotopyTimeDeriv H p k • Pi.single k (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hTvec, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul]
    simp_rw [hlin_phi, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          homotopySpatialJac H p k i * fderiv ℝ φ (H p) (Pi.single k 1) *
            ((homotopySpatialJac H p).adjugate i j * homotopyTimeDeriv H p j)
        = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            homotopySpatialJac H p k i * fderiv ℝ φ (H p) (Pi.single k 1) *
              ((homotopySpatialJac H p).adjugate i j * homotopyTimeDeriv H p j) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            (homotopySpatialJac H p k i * (homotopySpatialJac H p).adjugate i j) *
              (homotopyTimeDeriv H p j * fderiv ℝ φ (H p) (Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin n, ∑ j : Fin n,
            ((homotopySpatialJac H p * (homotopySpatialJac H p).adjugate) k j) *
              (homotopyTimeDeriv H p j * fderiv ℝ φ (H p) (Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, Matrix.mul_apply]
      _ = ∑ k : Fin n, ∑ j : Fin n,
            (if k = j then (homotopySpatialJac H p).det else 0) *
              (homotopyTimeDeriv H p j * fderiv ℝ φ (H p) (Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hkj : k = j <;> simp [hkj]
      _ = (∑ k : Fin n, homotopyTimeDeriv H p k * fderiv ℝ φ (H p) (Pi.single k 1)) *
            (homotopySpatialJac H p).det := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
      _ = fderiv ℝ φ (H p) (homotopyTimeDeriv H p) * (homotopySpatialJac H p).det := by
          rw [hlin_T]
  -- Part B: `φ(H)` is undifferentiated; spatial Piola vanishes and mixed partials cancel
  have hpartB :
      ∑ i : Fin n, φ (H p) * ∑ j : Fin n,
        (fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p (0, Pi.single i 1) *
            homotopyTimeDeriv H p j +
          (homotopySpatialJac H p).adjugate i j *
            fderiv ℝ (fderiv ℝ H) p (0, Pi.single i 1) (1, 0) j) =
      φ (H p) * ∑ r : Fin n, ∑ c : Fin n,
        (homotopySpatialJac H p).adjugate c r *
          fderiv ℝ (fderiv ℝ H) p (1, 0) (0, Pi.single c 1) r := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hpiola0 : (∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun q => (homotopySpatialJac H q).adjugate i j) p (0, Pi.single i 1) *
          homotopyTimeDeriv H p j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, homotopy_spatial_piola hH j, zero_mul]
    rw [hpiola0, zero_add, Finset.sum_comm]
    have hsymm := hH.isSymmSndFDerivAt (by simp)
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hsymm (0, Pi.single c 1) (1, 0)]
  rw [hpartA, hpartB]
  ring

end HomotopyPiola

end AnalyticDegree
end CRNT
