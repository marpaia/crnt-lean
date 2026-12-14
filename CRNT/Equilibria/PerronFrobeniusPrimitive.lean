import CRNT.Equilibria.PerronFrobenius
import CRNT.Analysis.SpernerBrouwerN
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Full Perron–Frobenius Theorem for Primitive Nonnegative Matrices

This module completes field-map leaf **S23** (Gantmacher 1960, ch. VIII; Horn–Jackson 1974):
for any entrywise nonnegative primitive matrix `A : Matrix n n ℝ` on a nonempty finite index
type `n`, using the `n`-dimensional Brouwer fixed-point theorem
(`CRNT.Analysis.SpernerN.brouwer_stdSimplex_fin`), we prove:

1. **Existence of the Perron root and strictly positive right eigenvector**
   (`perronFrobenius_exists_pos_eigenvector`): there exist `r > 0` and `v : n → ℝ` with
   `∀ i, 0 < v i`, `∑ i, v i = 1`, and `A.mulVec v = r • v`.
2. **Existence of the strictly positive left eigenvector for the same Perron root**
   (`perronFrobenius_exists_pos_left_eigenvector`): there exists `u : n → ℝ` with
   `∀ i, 0 < u i`, `∑ i, u i = 1`, and `Aᵀ.mulVec u = r • u`.
3. **Strict spectral dominance** (`perronFrobenius_dominance_and_rigidity`,
   `perronFrobenius_strict_dominance`): every complex eigenvalue `μ` of `complexifyMatrix A`
   satisfies `‖μ‖ ≤ r`, and if `μ ≠ (r : ℂ)` then `‖μ‖ < r`.
4. **Geometric simplicity** (`perronFrobenius_eigenspace_eq_span_complex`,
   `perronFrobenius_eigenspace_eq_span_real`): every real (respectively complex) eigenvector
   for `r` is a scalar multiple of `v`.
5. **Uniqueness of nonnegative eigenvectors** (`perronFrobenius_unique_nonneg_eigenvector`):
   any nonzero entrywise nonnegative eigenvector of `A` has eigenvalue `r` and is a positive
   scalar multiple of `v`.
6. **Algebraic simplicity** (`perronFrobenius_no_genEigenvector_two_complex`,
   `perronFrobenius_rootMultiplicity_eq_one`, `perronFrobenius_rootMultiplicity_complex_eq_one`):
   `(A - r • 1)` has no generalized eigenvector of order 2 outside its kernel, and `r` is a
   simple root of `A.charpoly` (and of `(complexifyMatrix A).charpoly`).
7. **Collatz–Wielandt bounds for the Perron root** (`perronFrobenius_collatz_wielandt`):
   for every strictly positive `x : n → ℝ`, `∃ i, (Ax)_i / x_i ≤ r` and `∃ j, r ≤ (Ax)_j / x_j`.
-/

namespace CRNT

namespace Network

open scoped BigOperators Matrix

section PerronFrobeniusPrimitive

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A primitive matrix has a strictly positive entry in every column. -/
theorem exists_pos_entry_in_col_of_isPrimitive [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) (j : n) : ∃ i : n, 0 < A i j := by
  obtain ⟨m, hm, hAm⟩ := hA.exists_pos_pow
  by_contra h
  push Not at h
  have hzero : ∀ i, A i j = 0 := fun i => le_antisymm (h i) (hA.nonneg i j)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  have hm' : m = (m - 1) + 1 := by omega
  have hmul : (A ^ m) i₀ j = ∑ k, (A ^ (m - 1)) i₀ k * A k j := by
    conv_lhs => rw [hm']
    rw [pow_succ, Matrix.mul_apply]
  have h0 : (A ^ m) i₀ j = 0 := by
    rw [hmul]
    exact Finset.sum_eq_zero fun k _ => by rw [hzero k, mul_zero]
  exact absurd h0 (ne_of_gt (hAm i₀ j))

/-- For a primitive matrix `A` and any simplex vector `v`, `∑ i, (A *ᵥ v) i > 0`. -/
theorem sum_mulVec_pos_of_isPrimitive [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {v : n → ℝ} (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1) :
    0 < ∑ i, (A.mulVec v) i := by
  have hex : ∃ j₀, 0 < v j₀ := by
    by_contra h
    push Not at h
    have hz : ∀ j, v j = 0 := fun j => le_antisymm (h j) (hv_nn j)
    have : ∑ j, v j = 0 := Finset.sum_eq_zero fun j _ => hz j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨i₀, hi₀⟩ := exists_pos_entry_in_col_of_isPrimitive hA j₀
  have hterm : 0 < (A.mulVec v) i₀ := by
    simp only [Matrix.mulVec, dotProduct]
    refine lt_of_lt_of_le (mul_pos hi₀ hj₀) ?_
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hA.nonneg i₀ j) (hv_nn j)) (Finset.mem_univ j₀)
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hA.nonneg i j) (hv_nn j))
    (Finset.mem_univ i₀)

/-- Reindexing a primitive matrix by an equivalence preserves primitivity. -/
theorem isPrimitive_reindex {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : Matrix.IsPrimitive A) (e : n ≃ m) :
    Matrix.IsPrimitive (Matrix.reindex e e A) := by
  refine ⟨fun i j => hA.nonneg (e.symm i) (e.symm j), ?_⟩
  obtain ⟨k, hk, hAk⟩ := hA.exists_pos_pow
  refine ⟨k, hk, fun i j => ?_⟩
  have hpow : (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) := by
    clear hk hAk
    induction k with
    | zero =>
        ext a b
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.reindex_apply]
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact e.symm.sum_comp (fun x => (A ^ k) (e.symm a) x * A x (e.symm b))
  rw [hpow, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact hAk (e.symm i) (e.symm j)

/-- The transpose of a primitive matrix is primitive. -/
theorem isPrimitive_transpose {A : Matrix n n ℝ} (hA : Matrix.IsPrimitive A) :
    Matrix.IsPrimitive Aᵀ := by
  refine ⟨fun i j => hA.nonneg j i, ?_⟩
  obtain ⟨k, hk, hAk⟩ := hA.exists_pos_pow
  refine ⟨k, hk, fun i j => ?_⟩
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  exact hAk j i

set_option linter.deprecated false in
/-- **Existence of the Perron root and strictly positive right eigenvector** for a primitive
nonnegative matrix, proved via the `n`-dimensional Brouwer fixed-point theorem on the standard
simplex. -/
theorem perronFrobenius_exists_pos_eigenvector [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ A.mulVec v = r • v := by
  have hcard : 0 < Fintype.card n := Fintype.card_pos
  set d : ℕ := Fintype.card n - 1
  have hd : Fintype.card n = d + 1 := by omega
  let e : n ≃ Fin (d + 1) := (Fintype.equivFin n).trans (finCongr hd)
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.reindex e e A
  have hB : Matrix.IsPrimitive B := isPrimitive_reindex hA e
  let denom : ↥(stdSimplex ℝ (Fin (d + 1))) → ℝ := fun x => ∑ k, (B.mulVec x.1) k
  have hdenom_pos : ∀ x, 0 < denom x := fun x => sum_mulVec_pos_of_isPrimitive hB x.2.1 x.2.2
  let T : ↥(stdSimplex ℝ (Fin (d + 1))) → ↥(stdSimplex ℝ (Fin (d + 1))) := fun x =>
    ⟨fun i => (B.mulVec x.1) i / denom x, by
      refine ⟨fun i => div_nonneg ?_ (hdenom_pos x).le, ?_⟩
      · simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hB.nonneg i j) (x.2.1 j)
      · rw [← Finset.sum_div, div_self (ne_of_gt (hdenom_pos x))]⟩
  have hsum_cont : ∀ (s : Finset (Fin (d + 1)))
      (g : Fin (d + 1) → ↥(stdSimplex ℝ (Fin (d + 1))) → ℝ),
      (∀ j ∈ s, Continuous (g j)) → Continuous (fun x => ∑ j ∈ s, g j x) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        have : (fun x => ∑ j ∈ insert a s, g j x) = fun x => g a x + ∑ j ∈ s, g j x := by
          ext x; exact Finset.sum_insert ha
        rw [this]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  have hmulVec_cont : ∀ i, Continuous (fun x : ↥(stdSimplex ℝ (Fin (d + 1))) => (B.mulVec x.1) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact hsum_cont Finset.univ (fun j x => B i j * x.1 j) fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  have hdenom_cont : Continuous denom :=
    hsum_cont Finset.univ (fun k x => (B.mulVec x.1) k) fun k _ => hmulVec_cont k
  have hT_cont : Continuous T := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (hmulVec_cont i).div hdenom_cont (fun x => ne_of_gt (hdenom_pos x))
  obtain ⟨z, hz⟩ := CRNT.Analysis.SpernerN.brouwer_stdSimplex_fin d T hT_cont
  set r : ℝ := denom z
  have hr : 0 < r := hdenom_pos z
  let v : n → ℝ := fun i => z.1 (e i)
  have hv_nn : ∀ i, 0 ≤ v i := fun i => z.2.1 (e i)
  have hv_sum : ∑ i, v i = 1 := by
    calc ∑ i, z.1 (e i) = ∑ j, z.1 j := e.sum_comp z.1
      _ = 1 := z.2.2
  have hBv : B.mulVec z.1 = r • z.1 := by
    ext i
    have hi := congrFun (congrArg Subtype.val hz) i
    simp only [T, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [mul_comm]
    exact (div_eq_iff (ne_of_gt hr)).mp hi
  have hAv : A.mulVec v = r • v := by
    ext i
    have hi := congrFun hBv (e i)
    simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
      Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc ∑ j, A i j * v j
        = ∑ j, A i (e.symm (e j)) * z.1 (e j) := by
            refine Finset.sum_congr rfl fun j _ => by simp [v]
      _ = ∑ k, A i (e.symm k) * z.1 k := e.sum_comp (fun k => A i (e.symm k) * z.1 k)
      _ = r * v i := hi
  -- Show v is strictly positive using A^m > 0
  obtain ⟨m, hm, hAm⟩ := hA.exists_pos_pow
  have hAmv : (A ^ m).mulVec v = (r ^ m) • v := by
    clear hm hAm
    induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ, mul_comm]
  have hex_v : ∃ j₀, 0 < v j₀ := by
    by_contra h
    push Not at h
    have hz0 : ∀ j, v j = 0 := fun j => le_antisymm (h j) (hv_nn j)
    have : ∑ j, v j = 0 := Finset.sum_eq_zero fun j _ => hz0 j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_v
  have hv_pos : ∀ i, 0 < v i := by
    intro i
    have h1 : 0 < ((A ^ m).mulVec v) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine lt_of_lt_of_le (mul_pos (hAm i j₀) hj₀) ?_
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hAm i j).le (hv_nn j)) (Finset.mem_univ j₀)
    rw [congrFun hAmv i, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left (pow_pos hr m)).mp h1
  exact ⟨r, hr, v, hv_pos, hv_sum, hAv⟩

omit [DecidableEq n] in
/-- Transpose adjointness for `dotProduct` and `mulVec`. -/
private theorem dotProduct_transpose_mulVec {R : Type*} [CommSemiring R]
    (M : Matrix n n R) (u v : n → R) :
    dotProduct (Mᵀ.mulVec u) v = dotProduct u (M.mulVec v) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- **Existence of the strictly positive left eigenvector** for the same Perron root `r`. -/
theorem perronFrobenius_exists_pos_left_eigenvector [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i = 1) ∧ Aᵀ.mulVec u = r • u := by
  obtain ⟨r', _, u, hu_pos, hu_sum, hAu⟩ :=
    perronFrobenius_exists_pos_eigenvector (isPrimitive_transpose hA)
  have huv_pos : 0 < dotProduct u v :=
    Finset.sum_pos (fun i _ => mul_pos (hu_pos i) (hv i)) Finset.univ_nonempty
  have heq : r' * dotProduct u v = r * dotProduct u v := by
    calc r' * dotProduct u v = dotProduct (r' • u) v := by rw [smul_dotProduct, smul_eq_mul]
      _ = dotProduct (Aᵀ.mulVec u) v := by rw [hAu]
      _ = dotProduct u (A.mulVec v) := dotProduct_transpose_mulVec A u v
      _ = dotProduct u (r • v) := by rw [hAv]
      _ = r * dotProduct u v := by rw [dotProduct_smul, smul_eq_mul]
  have hrr : r' = r := mul_right_cancel₀ (ne_of_gt huv_pos) heq
  exact ⟨u, hu_pos, hu_sum, hrr ▸ hAu⟩

/-- Equality in the finite complex triangle inequality forces all summands to share the same
complex phase. -/
private theorem complex_sum_norm_eq_sum_norm {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hne : ∑ j, z j ≠ 0) (heq : ‖∑ j, z j‖ = ∑ j, ‖z j‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, z j = u * (‖z j‖ : ℂ) := by
  set S : ℂ := ∑ j, z j
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hne
  let u : ℂ := S / (‖S‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, div_self (ne_of_gt hS_pos)]
  have hstar_u_S : starRingEnd ℂ u * S = (‖S‖ : ℂ) := by
    simp only [u, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
    rw [Complex.conj_mul', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos))]
  have hre_le : ∀ j, (starRingEnd ℂ u * z j).re ≤ ‖z j‖ := by
    intro j
    calc (starRingEnd ℂ u * z j).re ≤ ‖starRingEnd ℂ u * z j‖ := Complex.re_le_norm _
      _ = ‖starRingEnd ℂ u‖ * ‖z j‖ := norm_mul _ _
      _ = ‖z j‖ := by rw [Complex.norm_conj, hu_norm, one_mul]
  have hsum_re : ∑ j, (starRingEnd ℂ u * z j).re = ∑ j, ‖z j‖ := by
    have h1 : (starRingEnd ℂ u * S).re = ∑ j, (starRingEnd ℂ u * z j).re := by
      simp only [S, Finset.mul_sum, Complex.re_sum]
    rw [← h1, hstar_u_S, Complex.ofReal_re, heq]
  have hre_eq : ∀ j, (starRingEnd ℂ u * z j).re = ‖z j‖ := by
    intro j
    by_contra hlt
    have hstrict : (starRingEnd ℂ u * z j).re < ‖z j‖ := lt_of_le_of_ne (hre_le j) hlt
    have : ∑ k, (starRingEnd ℂ u * z k).re < ∑ k, ‖z k‖ :=
      Finset.sum_lt_sum (fun k _ => hre_le k) ⟨j, Finset.mem_univ j, hstrict⟩
    linarith
  refine ⟨u, hu_norm, fun j => ?_⟩
  set q : ℂ := starRingEnd ℂ u * z j
  have hq_norm : ‖q‖ = ‖z j‖ := by
    simp [q, hu_norm]
  have hq_re : q.re = ‖q‖ := by rw [hq_norm]; exact hre_eq j
  have hq_im : q.im = 0 := by
    have hsq : q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hq_re] at hsq
    have hsq0 : q.im ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hq_eq : q = (‖z j‖ : ℂ) := by
    apply Complex.ext
    · simp [hq_re, hq_norm]
    · simp [hq_im]
  have hu_mul_star : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj', hu_norm]
    simp
  calc z j = 1 * z j := (one_mul _).symm
    _ = (u * starRingEnd ℂ u) * z j := by rw [hu_mul_star]
    _ = u * q := by rw [mul_assoc]
    _ = u * (‖z j‖ : ℂ) := by rw [hq_eq]

/-- **Spectral dominance and phase rigidity** for a primitive nonnegative matrix:
if `A *ᵥ v = r • v` with `r > 0, v > 0`, and `(complexifyMatrix A) *ᵥ w = μ • w` with `w ≠ 0`,
then `‖μ‖ ≤ r`; moreover, if `‖μ‖ = r` then `μ = (r : ℂ)` and `w` is a complex scalar multiple
of `v`. -/
theorem perronFrobenius_dominance_and_rigidity [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {μ : ℂ} {w : n → ℂ} (hw : w ≠ 0)
    (hAw : (complexifyMatrix A).mulVec w = μ • w) :
    ‖μ‖ ≤ r ∧ (‖μ‖ = r → μ = (r : ℂ) ∧ ∃ α : ℂ, w = α • (fun i => (v i : ℂ))) := by
  obtain ⟨m, hm, hAm⟩ := hA.exists_pos_pow
  have hAmv : (A ^ m).mulVec v = (r ^ m) • v := by
    clear hm hAm
    induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ, mul_comm]
  have hAmw : (complexifyMatrix (A ^ m)).mulVec w = (μ ^ m) • w := by
    rw [complexifyMatrix_pow]
    clear hm hAm hAmv
    induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ, mul_comm]
  -- Choose index i₀ maximizing ‖w j‖ / v j
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖w j‖ / v j) Finset.univ_nonempty
  set c : ℝ := ‖w i₀‖ / v i₀
  have hc_pos : 0 < c := by
    have hne : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw
    obtain ⟨j, hj⟩ := hne
    have hpos : 0 < ‖w j‖ / v j := div_pos (norm_pos_iff.mpr hj) (hv j)
    exact lt_of_lt_of_le hpos (hi₀_max j (Finset.mem_univ j))
  have hw_le : ∀ j, ‖w j‖ ≤ c * v j := fun j =>
    (div_le_iff₀ (hv j)).mp (hi₀_max j (Finset.mem_univ j))
  have hwi₀ : ‖w i₀‖ = c * v i₀ := (div_mul_cancel₀ _ (ne_of_gt (hv i₀))).symm
  -- Triangle inequality + monotonicity at i₀
  have htri : ‖μ‖ ^ m * ‖w i₀‖ ≤ ∑ j, (A ^ m) i₀ j * ‖w j‖ := by
    have h1 : ‖μ ^ m * w i₀‖ = ‖μ‖ ^ m * ‖w i₀‖ := by rw [norm_mul, norm_pow]
    rw [← h1]
    have h2 : μ ^ m * w i₀ = ∑ j, ((A ^ m) i₀ j : ℂ) * w j := by
      have := congrFun hAmw i₀
      simpa [complexifyMatrix, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this.symm
    rw [h2]
    calc ‖∑ j, ((A ^ m) i₀ j : ℂ) * w j‖
        ≤ ∑ j, ‖((A ^ m) i₀ j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j, (A ^ m) i₀ j * ‖w j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hAm i₀ j).le]
  have hmono : ∑ j, (A ^ m) i₀ j * ‖w j‖ ≤ c * (r ^ m * v i₀) := by
    calc ∑ j, (A ^ m) i₀ j * ‖w j‖
        ≤ ∑ j, (A ^ m) i₀ j * (c * v j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw_le j) (hAm i₀ j).le
      _ = c * ∑ j, (A ^ m) i₀ j * v j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = c * (r ^ m * v i₀) := by
            have := congrFun hAmv i₀
            simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrArg (c * ·) this
  have hpow_le : ‖μ‖ ^ m ≤ r ^ m := by
    have h1 : ‖μ‖ ^ m * (c * v i₀) ≤ r ^ m * (c * v i₀) := by
      calc ‖μ‖ ^ m * (c * v i₀) = ‖μ‖ ^ m * ‖w i₀‖ := by rw [hwi₀]
        _ ≤ ∑ j, (A ^ m) i₀ j * ‖w j‖ := htri
        _ ≤ c * (r ^ m * v i₀) := hmono
        _ = r ^ m * (c * v i₀) := by ring
    exact le_of_mul_le_mul_right h1 (mul_pos hc_pos (hv i₀))
  have hnorm_le : ‖μ‖ ≤ r := by
    by_contra hlt
    push Not at hlt
    have : r ^ m < ‖μ‖ ^ m := pow_lt_pow_left₀ hlt hr.le (by omega)
    linarith
  refine ⟨hnorm_le, fun hnorm_eq => ?_⟩
  -- Both inequalities are equalities!
  have hsum_eq : ∑ j, (A ^ m) i₀ j * ‖w j‖ = ∑ j, (A ^ m) i₀ j * (c * v j) := by
    have h1 : ‖μ‖ ^ m * ‖w i₀‖ = c * (r ^ m * v i₀) := by rw [hnorm_eq, hwi₀]; ring
    have h2 : ∑ j, (A ^ m) i₀ j * (c * v j) = c * (r ^ m * v i₀) := by
      calc ∑ j, (A ^ m) i₀ j * (c * v j)
          = c * ∑ j, (A ^ m) i₀ j * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = c * (r ^ m * v i₀) := by
              have := congrFun hAmv i₀
              simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrArg (c * ·) this
    linarith
  have hw_norm_eq : ∀ j, ‖w j‖ = c * v j := by
    intro j
    by_contra hne
    have hlt : ‖w j‖ < c * v j := lt_of_le_of_ne (hw_le j) hne
    have : ∑ k, (A ^ m) i₀ k * ‖w k‖ < ∑ k, (A ^ m) i₀ k * (c * v k) :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hw_le k) (hAm i₀ k).le)
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt (hAm i₀ j)⟩
    linarith
  -- Equality in triangle inequality at i₀
  let z : n → ℂ := fun j => ((A ^ m) i₀ j : ℂ) * w j
  have hz_sum : ∑ j, z j = μ ^ m * w i₀ := by
    have := congrFun hAmw i₀
    simpa [z, complexifyMatrix, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
  have hz_norm_sum : ‖∑ j, z j‖ = ∑ j, ‖z j‖ := by
    rw [hz_sum, norm_mul, norm_pow, hnorm_eq, hwi₀]
    have h1 : ∑ j, ‖z j‖ = ∑ j, (A ^ m) i₀ j * ‖w j‖ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hAm i₀ j).le]
    rw [h1, hsum_eq]
    calc r ^ m * (c * v i₀) = c * (r ^ m * v i₀) := by ring
      _ = c * ∑ j, (A ^ m) i₀ j * v j := by
            have := congrFun hAmv i₀
            simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using (congrArg (c * ·) this).symm
      _ = ∑ j, (A ^ m) i₀ j * (c * v j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hz_ne : ∑ j, z j ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm_sum
    have hpos : 0 < ‖z i₀‖ := by
      simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hAm i₀ i₀).le]
      exact mul_pos (hAm i₀ i₀) (by rw [hw_norm_eq]; exact mul_pos hc_pos (hv i₀))
    have hge : ‖z i₀‖ ≤ ∑ j, ‖z j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i₀)
    linarith
  obtain ⟨u, _, hu⟩ := complex_sum_norm_eq_sum_norm z hz_ne hz_norm_sum
  have hw_eq : w = (u * (c : ℂ)) • (fun j => (v j : ℂ)) := by
    ext j
    have hj := hu j
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hAm i₀ j).le,
      hw_norm_eq j] at hj
    have hAm_ne : ((A ^ m) i₀ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hAm i₀ j))
    have hj' : ((A ^ m) i₀ j : ℂ) * w j = ((A ^ m) i₀ j : ℂ) * (u * (c : ℂ) * (v j : ℂ)) := by
      rw [hj]; push_cast; ring
    simpa [Pi.smul_apply, smul_eq_mul] using mul_left_cancel₀ hAm_ne hj'
  have hμ_eq : μ = (r : ℂ) := by
    have h1 : (complexifyMatrix A).mulVec (fun j => (v j : ℂ)) = (r : ℂ) • (fun j => (v j : ℂ)) := by
      ext i
      have := congrFun hAv i
      simp only [complexifyMatrix, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Matrix.map_apply] at this ⊢
      exact_mod_cast this
    have h2 : μ • w = (r : ℂ) • w := by
      rw [← hAw, hw_eq, Matrix.mulVec_smul, h1, smul_comm]
    have h3 : (μ - (r : ℂ)) • w = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw)
  exact ⟨hμ_eq, u * (c : ℂ), hw_eq⟩

/-- **Strict spectral dominance**: every complex eigenvalue `μ ≠ r` of a primitive nonnegative
matrix satisfies `‖μ‖ < r`. -/
theorem perronFrobenius_strict_dominance [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (complexifyMatrix A)) μ) :
    ‖μ‖ ≤ r ∧ (μ ≠ (r : ℂ) → ‖μ‖ < r) := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
  have hAw : (complexifyMatrix A).mulVec w = μ • w := by
    simpa [Matrix.toLin'_apply] using
      (Module.End.mem_eigenspace_iff.mp hw_mem)
  obtain ⟨hle, hrig⟩ := perronFrobenius_dominance_and_rigidity hA hr hv hAv hw_ne hAw
  exact ⟨hle, fun hne => lt_of_le_of_ne hle (fun heq => hne (hrig heq).1)⟩

/-- **Geometric simplicity over `ℂ`**: every complex eigenvector for the Perron root `r` is a
complex scalar multiple of `v`. -/
theorem perronFrobenius_eigenspace_eq_span_complex [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {w : n → ℂ}
    (hAw : (complexifyMatrix A).mulVec w = (r : ℂ) • w) :
    ∃ α : ℂ, w = α • (fun i => (v i : ℂ)) := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact ((perronFrobenius_dominance_and_rigidity hA hr hv hAv hw hAw).2 hnorm).2

/-- **Geometric simplicity over `ℝ`**: every real eigenvector for the Perron root `r` is a real
scalar multiple of `v`. -/
theorem perronFrobenius_eigenspace_eq_span_real [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {w : n → ℝ} (hAw : A.mulVec w = r • w) :
    ∃ α : ℝ, w = α • v := by
  have hAwC : (complexifyMatrix A).mulVec (fun i => (w i : ℂ)) = (r : ℂ) • (fun i => (w i : ℂ)) := by
    ext i
    have := congrFun hAw i
    simp only [complexifyMatrix, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.map_apply] at this ⊢
    exact_mod_cast this
  obtain ⟨α, hα⟩ := perronFrobenius_eigenspace_eq_span_complex hA hr hv hAv hAwC
  refine ⟨α.re, ?_⟩
  ext i
  have hi := congrFun hα i
  have hre := congrArg Complex.re hi
  simpa [Pi.smul_apply, smul_eq_mul] using hre

/-- **Uniqueness of nonnegative eigenvectors**: any nonzero entrywise nonnegative eigenvector
of a primitive matrix has eigenvalue `r` and is a positive scalar multiple of `v`. -/
theorem perronFrobenius_unique_nonneg_eigenvector [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {μ : ℝ} {w : n → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0)
    (hAw : A.mulVec w = μ • w) :
    μ = r ∧ ∃ α : ℝ, 0 < α ∧ w = α • v := by
  obtain ⟨u, hu_pos, _, hAu⟩ := perronFrobenius_exists_pos_left_eigenvector hA hv hAv
  have hex : ∃ i₀, 0 < w i₀ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    exact ⟨i₀, lt_of_le_of_ne (hw_nn i₀) (Ne.symm hi₀)⟩
  obtain ⟨i₀, hi₀⟩ := hex
  have huw_pos : 0 < dotProduct u w := by
    refine lt_of_lt_of_le (mul_pos (hu_pos i₀) hi₀) ?_
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hu_pos i).le (hw_nn i)) (Finset.mem_univ i₀)
  have heq : μ * dotProduct u w = r * dotProduct u w := by
    calc μ * dotProduct u w = dotProduct u (μ • w) := by rw [dotProduct_smul, smul_eq_mul]
      _ = dotProduct u (A.mulVec w) := by rw [hAw]
      _ = dotProduct (Aᵀ.mulVec u) w := (dotProduct_transpose_mulVec A u w).symm
      _ = dotProduct (r • u) w := by rw [hAu]
      _ = r * dotProduct u w := by rw [smul_dotProduct, smul_eq_mul]
  have hμ : μ = r := mul_right_cancel₀ (ne_of_gt huw_pos) heq
  obtain ⟨α, hα⟩ := perronFrobenius_eigenspace_eq_span_real hA hr hv hAv (hμ ▸ hAw)
  have hα_pos : 0 < α := by
    have h1 := congrFun hα i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1] at hi₀
    exact (mul_pos_iff_of_pos_right (hv i₀)).mp hi₀
  exact ⟨hμ, α, hα_pos, hα⟩

/-- **No generalized eigenvector of order 2** over `ℂ` for the Perron root `r`. -/
theorem perronFrobenius_no_genEigenvector_two_complex [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) {w : n → ℂ}
    (h2 : ((complexifyMatrix A - (r : ℂ) • (1 : Matrix n n ℂ)) ^ 2).mulVec w = 0) :
    (complexifyMatrix A - (r : ℂ) • (1 : Matrix n n ℂ)).mulVec w = 0 := by
  set M : Matrix n n ℂ := complexifyMatrix A - (r : ℂ) • (1 : Matrix n n ℂ)
  set z : n → ℂ := M.mulVec w
  have hMz : M.mulVec z = 0 := by
    simpa [z, sq, Matrix.mulVec_mulVec] using h2
  have hAz : (complexifyMatrix A).mulVec z = (r : ℂ) • z := by
    have : (complexifyMatrix A).mulVec z - (r : ℂ) • z = 0 := by
      simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hMz
    exact sub_eq_zero.mp this
  obtain ⟨α, hα⟩ := perronFrobenius_eigenspace_eq_span_complex hA hr hv hAv hAz
  obtain ⟨u, hu_pos, _, hAu⟩ := perronFrobenius_exists_pos_left_eigenvector hA hv hAv
  let uC : n → ℂ := fun i => (u i : ℂ)
  let vC : n → ℂ := fun i => (v i : ℂ)
  have hAT : (complexifyMatrix A)ᵀ.mulVec uC = (r : ℂ) • uC := by
    ext j
    have hj := congrFun hAu j
    simp only [complexifyMatrix, uC, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at hj ⊢
    exact_mod_cast hj
  have hMuC : Mᵀ.mulVec uC = 0 := by
    rw [show Mᵀ = (complexifyMatrix A)ᵀ - (r : ℂ) • (1 : Matrix n n ℂ) by
      simp [M, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAT, sub_self]
  have huz_zero : dotProduct uC z = 0 := by
    calc dotProduct uC z = dotProduct uC (M.mulVec w) := rfl
      _ = dotProduct (Mᵀ.mulVec uC) w := (dotProduct_transpose_mulVec M uC w).symm
      _ = dotProduct 0 w := by rw [hMuC]
      _ = 0 := zero_dotProduct w
  have huv_pos : (0 : ℝ) < dotProduct u v :=
    Finset.sum_pos (fun i _ => mul_pos (hu_pos i) (hv i)) Finset.univ_nonempty
  have huv_ne : dotProduct uC vC ≠ 0 := by
    have hcast : dotProduct uC vC = ((dotProduct u v : ℝ) : ℂ) := by
      simp [uC, vC, dotProduct]
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt huv_pos)
  have hα_zero : α = 0 := by
    rw [hα, dotProduct_smul, smul_eq_mul] at huz_zero
    exact (mul_eq_zero.mp huz_zero).resolve_right huv_ne
  rw [hα, hα_zero, zero_smul]

/-- **Factorization of `A.charpoly`** isolating the Perron root `r`:
`A.charpoly = (X - C r) * q` with `q.eval r ≠ 0`. -/
theorem perronFrobenius_charpoly_factor [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) :
    ∃ q : Polynomial ℝ, A.charpoly = (Polynomial.X - Polynomial.C r) * q ∧ q.eval r ≠ 0 := by
  obtain ⟨u, hu_pos, _, hAu⟩ := perronFrobenius_exists_pos_left_eigenvector hA hv hAv
  have huv_pos : 0 < dotProduct u v :=
    Finset.sum_pos (fun i _ => mul_pos (hu_pos i) (hv i)) Finset.univ_nonempty
  have huv_ne : dotProduct u v ≠ 0 := ne_of_gt huv_pos
  -- The A-invariant hyperplane H = {x | u ⬝ᵥ x = 0}
  let H : Submodule ℝ (n → ℝ) :=
    { carrier := {x | dotProduct u x = 0}
      add_mem' := fun {a b} ha hb => by
        show dotProduct u (a + b) = 0
        rw [dotProduct_add, show dotProduct u a = 0 from ha, show dotProduct u b = 0 from hb, add_zero]
      zero_mem' := by show dotProduct u 0 = 0; simp
      smul_mem' := fun c {x} hx => by
        show dotProduct u (c • x) = 0
        rw [dotProduct_smul, smul_eq_mul, show dotProduct u x = 0 from hx, mul_zero] }
  have hH_inv : ∀ x ∈ H, A.mulVec x ∈ H := by
    intro x hx
    show dotProduct u (A.mulVec x) = 0
    rw [← dotProduct_transpose_mulVec, hAu, smul_dotProduct, smul_eq_mul, hx, mul_zero]
  -- Decomposition (Unit → ℝ) × H ≃ₗ[ℝ] (n → ℝ)
  let e : ((Unit → ℝ) × H) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := fun p => p.1 () • v + p.2.1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_smul, RingHom.id_apply, smul_add, smul_smul]
      invFun := fun x =>
        (fun _ => dotProduct u x / dotProduct u v,
          ⟨x - (dotProduct u x / dotProduct u v) • v, by
            show dotProduct u (x - (dotProduct u x / dotProduct u v) • v) = 0
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ huv_ne, sub_self]⟩)
      left_inv := fun ⟨c, ⟨h, hh⟩⟩ => by
        have hh0 : dotProduct u h = 0 := hh
        apply Prod.ext
        · ext ⟨⟩
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hh0, add_zero,
            mul_div_cancel_right₀ _ huv_ne]
        · apply Subtype.ext
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hh0, add_zero,
            mul_div_cancel_right₀ _ huv_ne, add_sub_cancel_left]
      right_inv := fun x => by
        simp only [add_sub_cancel] }
  let bH := Module.finBasis ℝ H
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℝ H)) ℝ (n → ℝ) :=
    ((Pi.basisFun ℝ Unit).prod bH).map e
  -- Matrix of `Matrix.toLin' A` in basis `b` is block diagonal: `fromBlocks [[r]] 0 0 M₂₂`
  let f : Module.End ℝ (n → ℝ) := Matrix.toLin' A
  let M := LinearMap.toMatrix b b f
  let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ => r
  let M₂₂ : Matrix (Fin (Module.finrank ℝ H)) (Fin (Module.finrank ℝ H)) ℝ :=
    Matrix.of fun i j => M (Sum.inr i) (Sum.inr j)
  have hb_inl : b (Sum.inl ()) = v := by
    simp [b, e]
  have hb_inr : ∀ j, b (Sum.inr j) = (bH j : n → ℝ) := by
    intro j
    simp [b, e]
  have hcoeff_inl : ∀ x : n → ℝ, b.repr x (Sum.inl ()) = dotProduct u x / dotProduct u v := by
    intro x
    simp [b, e]
  have hcoeff_inr : ∀ (x : n → ℝ) (i : Fin (Module.finrank ℝ H)),
      b.repr x (Sum.inr i) = bH.repr ⟨x - (dotProduct u x / dotProduct u v) • v, by
        show dotProduct u (x - (dotProduct u x / dotProduct u v) • v) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ huv_ne, sub_self]⟩ i := by
    intro x i
    simp [b, e]
  have hM_eq : M = Matrix.fromBlocks M₁₁ 0 0 M₂₂ := by
    ext a c
    cases a with
    | inl u₁ =>
      cases c with
      | inl u₂ =>
        cases u₁; cases u₂
        change LinearMap.toMatrix b b f (Sum.inl ()) (Sum.inl ()) = M₁₁ () ()
        rw [LinearMap.toMatrix_apply, hb_inl]
        have hf : f v = r • v := by simpa [f, Matrix.toLin'_apply] using hAv
        rw [hf, hcoeff_inl]
        simp [M₁₁, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ huv_ne]
      | inr j =>
        cases u₁
        change LinearMap.toMatrix b b f (Sum.inl ()) (Sum.inr j) = 0
        rw [LinearMap.toMatrix_apply, hb_inr, hcoeff_inl]
        have hzero : dotProduct u (f (bH j : n → ℝ)) = 0 := hH_inv _ (bH j).2
        simp [hzero]
    | inr i =>
      cases c with
      | inl u₂ =>
        cases u₂
        change LinearMap.toMatrix b b f (Sum.inr i) (Sum.inl ()) = 0
        rw [LinearMap.toMatrix_apply, hb_inl]
        have hf : f v = r • v := by simpa [f, Matrix.toLin'_apply] using hAv
        rw [hf, hcoeff_inr]
        have hsub : (⟨r • v - (dotProduct u (r • v) / dotProduct u v) • v, by
            show dotProduct u (r • v - (dotProduct u (r • v) / dotProduct u v) • v) = 0
            rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              mul_div_cancel_right₀ _ huv_ne, sub_self]⟩ : H) = 0 := by
          apply Subtype.ext
          simp only [Submodule.coe_zero, dotProduct_smul, smul_eq_mul,
            mul_div_cancel_right₀ _ huv_ne, sub_self]
        rw [hsub, map_zero]
        rfl
      | inr j =>
        simp [M₂₂]
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C r) * M₂₂.charpoly := by
    have h1 : A.charpoly = f.charpoly := (Matrix.charpoly_toLin' A).symm
    have h2 : f.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix f b).symm
    rw [h1, h2, hM_eq, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    -- charpoly of 1×1 matrix [[r]] is X - C r
    simp [Matrix.charpoly, Matrix.charmatrix, M₁₁, Matrix.det_unique]
  refine ⟨M₂₂.charpoly, hchar, ?_⟩
  -- Show M₂₂.charpoly.eval r ≠ 0
  intro hroot
  have heig : Module.End.HasEigenvalue (Matrix.toLin' M₂₂) r :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' M₂₂) r).mpr
      (by simpa [Matrix.charpoly_toLin'] using hroot)
  obtain ⟨y, hy_mem, hy_ne⟩ := heig.exists_hasEigenvector
  have hMy : M₂₂.mulVec y = r • y := by
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hy_mem
  let h_vec : H := bH.equivFun.symm y
  have hh_ne : (h_vec : n → ℝ) ≠ 0 := by
    intro h0
    apply hy_ne
    have h1 : h_vec = 0 := Subtype.ext h0
    calc y = bH.equivFun h_vec := (bH.equivFun.apply_symm_apply y).symm
      _ = bH.equivFun 0 := congrArg bH.equivFun h1
      _ = 0 := map_zero _
  have hAh : A.mulVec (h_vec : n → ℝ) = r • (h_vec : n → ℝ) := by
    let y_full : Unit ⊕ Fin (Module.finrank ℝ H) → ℝ := Sum.elim 0 y
    have hrepr_h : (b.repr (h_vec : n → ℝ) : Unit ⊕ Fin (Module.finrank ℝ H) → ℝ) = y_full := by
      ext k
      cases k with
      | inl u₀ =>
          cases u₀
          rw [hcoeff_inl]
          have h0 : dotProduct u (h_vec : n → ℝ) = 0 := h_vec.2
          simp [y_full, h0]
      | inr i =>
          rw [hcoeff_inr]
          have h0 : dotProduct u (h_vec : n → ℝ) = 0 := h_vec.2
          have hsub : (⟨(h_vec : n → ℝ) - (dotProduct u (h_vec : n → ℝ) / dotProduct u v) • v, by
              show dotProduct u ((h_vec : n → ℝ) - (dotProduct u (h_vec : n → ℝ) / dotProduct u v) • v) = 0
              rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ huv_ne, sub_self]⟩ : H) = h_vec := by
            apply Subtype.ext
            simp [h0]
          rw [hsub]
          change bH.equivFun h_vec i = y i
          exact congrFun (bH.equivFun.apply_symm_apply y) i
    have hM_y : M.mulVec y_full = r • y_full := by
      rw [hM_eq]
      ext k
      cases k with
      | inl u₀ =>
          simp [y_full, Matrix.fromBlocks_mulVec]
      | inr i =>
          have hi := congrFun hMy i
          simpa [y_full, Matrix.fromBlocks_mulVec, Pi.smul_apply, smul_eq_mul] using hi
    have hrepr_eq : b.repr (f (h_vec : n → ℝ)) = b.repr (r • (h_vec : n → ℝ)) := by
      ext k
      have h1 : b.repr (f (h_vec : n → ℝ)) k = (M.mulVec (b.repr (h_vec : n → ℝ))) k := by
        simpa [M] using (congrFun (LinearMap.toMatrix_mulVec_repr b b f (h_vec : n → ℝ)) k).symm
      rw [h1, hrepr_h, hM_y, map_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply]
      exact congrArg (r • ·) (congrFun hrepr_h.symm k)
    have hlin : f (h_vec : n → ℝ) = r • (h_vec : n → ℝ) := b.repr.injective hrepr_eq
    simpa [f, Matrix.toLin'_apply] using hlin
  obtain ⟨α, hα⟩ := perronFrobenius_eigenspace_eq_span_real hA hr hv hAv hAh
  have hdot : dotProduct u (h_vec : n → ℝ) = 0 := h_vec.2
  rw [hα, dotProduct_smul, smul_eq_mul] at hdot
  have hα0 : α = 0 := (mul_eq_zero.mp hdot).resolve_right huv_ne
  exact hh_ne (by rw [hα, hα0, zero_smul])

/-- **Algebraic simplicity over `ℝ`**: the Perron root `r` has multiplicity `1` as a root of
`A.charpoly`. -/
theorem perronFrobenius_rootMultiplicity_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) :
    Polynomial.rootMultiplicity r A.charpoly = 1 := by
  obtain ⟨q, hchar, hq_ne⟩ := perronFrobenius_charpoly_factor hA hr hv hAv
  have hq0 : q ≠ 0 := fun h => hq_ne (by simp [h])
  have hlin0 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hlin0 hq0),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hq_ne)]
  simp

/-- **Algebraic simplicity over `ℂ`**: the Perron root `r` has multiplicity `1` as a root of
`(complexifyMatrix A).charpoly`. -/
theorem perronFrobenius_rootMultiplicity_complex_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) :
    Polynomial.rootMultiplicity (r : ℂ) (complexifyMatrix A).charpoly = 1 := by
  obtain ⟨q, hchar, hq_ne⟩ := perronFrobenius_charpoly_factor hA hr hv hAv
  have hmap : (complexifyMatrix A).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    change (A.map (algebraMap ℝ ℂ)).charpoly = A.charpoly.map (algebraMap ℝ ℂ)
    exact Matrix.charpoly_map A (algebraMap ℝ ℂ)
  let qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hcharC : (complexifyMatrix A).charpoly = (Polynomial.X - Polynomial.C (r : ℂ)) * qC := by
    rw [hmap, hchar, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hqC_ne : qC.eval (r : ℂ) ≠ 0 := by
    have : qC.eval (r : ℂ) = ((q.eval r : ℝ) : ℂ) := by
      simpa [qC] using Polynomial.eval_map_apply (algebraMap ℝ ℂ) r
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hq_ne
  have hqC0 : qC ≠ 0 := fun h => hqC_ne (by simp [h])
  have hlin0 : Polynomial.X - Polynomial.C (r : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero (r : ℂ)
  rw [hcharC, Polynomial.rootMultiplicity_mul (mul_ne_zero hlin0 hqC0),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hqC_ne)]
  simp

/-- **Collatz–Wielandt bounds** for the Perron root of a primitive nonnegative matrix:
for any strictly positive vector `x`, the Perron root lies between `min_i (Ax)_i / x_i` and
`max_i (Ax)_i / x_i`. -/
theorem perronFrobenius_collatz_wielandt [Nonempty n] {A : Matrix n n ℝ}
    (hA : Matrix.IsPrimitive A) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A.mulVec v = r • v) (x : n → ℝ) (hx : ∀ i, 0 < x i) :
    (∃ i, (A.mulVec x) i / x i ≤ r) ∧ (∃ j, r ≤ (A.mulVec x) j / x j) := by
  obtain ⟨imin, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i => (A.mulVec x) i / x i) Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => (A.mulVec x) i / x i) Finset.univ_nonempty
  have hlo : ∀ i, ((A.mulVec x) imin / x imin) * x i ≤ (A.mulVec x) i := fun i =>
    (le_div_iff₀ (hx i)).mp (hmin i (Finset.mem_univ i))
  have hhi : ∀ i, (A.mulVec x) i ≤ ((A.mulVec x) imax / x imax) * x i := fun i =>
    (div_le_iff₀ (hx i)).mp (hmax i (Finset.mem_univ i))
  obtain ⟨h1, h2⟩ := collatz_wielandt_bounds A hA.nonneg hx hv hAv hlo hhi
  exact ⟨⟨imin, h1⟩, ⟨imax, h2⟩⟩

end PerronFrobeniusPrimitive

end Network

end CRNT
