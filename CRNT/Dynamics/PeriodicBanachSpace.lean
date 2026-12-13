import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Banach spaces of `2π`-periodic `C⁰` and `C¹` curves and the Hadamard Nemytskii operator

This module builds the functional-analytic foundation for the arbitrary-dimension
Crandall–Rabinowitz / Hopf bifurcation proof (`CRNT.Dynamics.HopfCrandallRabinowitz`):

1. `PeriodicC0 n`: the closed submodule of `2π`-periodic functions inside
   `BoundedContinuousFunction ℝ (Fin n → ℝ)`, equipped with the uniform norm `‖·‖_∞`
   and complete Banach space structure.
2. `PeriodicC1 n`: the closed graph submodule `{(u, u') : PeriodicC0 n × PeriodicC0 n |
   ∀ t, HasDerivAt u (u' t) t}`, equipped with the `C¹` norm `max ‖u‖_∞ ‖u'‖_∞`
   and complete Banach space structure, together with continuous linear inclusion
   `valCLM` and differentiation `derivCLM`.
3. `hadamardOp`: the desingularized Hadamard Nemytskii operator
   `H(ε, μ, u)(s) = ∫_{0}^{1} A(μ, t ε u(s))(u(s)) dt`
   where `A(μ, x) = D_x f(μ, x)`. We prove:
   - `hadamardOp_mul_eq`: `ε • H(ε, μ, u)(s) = f(μ, ε • u(s))` whenever `f(μ, 0) = 0`;
   - `hasStrictFDerivAt_hadamardOp`: strict Fréchet differentiability of `H` at
     `(0, μ₀, φ)` from strict Fréchet differentiability of `(μ, x) ↦ A(μ, x)` at `(μ₀, 0)`
     (requiring only `C²` regularity of `f`, which holds automatically for mass-action ODEs).
-/

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction BigOperators

namespace CRNT.HopfBanach

/-! ## 1. `2π`-periodic continuous curves `PeriodicC0 n` -/

/-- The period `2π`. -/
noncomputable abbrev twoPi : ℝ := 2 * Real.pi

theorem twoPi_pos : 0 < twoPi := by
  unfold twoPi
  positivity

/-- The `ℝ`-submodule of `2π`-periodic bounded continuous functions `ℝ → (Fin n → ℝ)`. -/
def periodicC0Submodule (n : ℕ) : Submodule ℝ (ℝ →ᵇ (Fin n → ℝ)) where
  carrier := {f | Function.Periodic f twoPi}
  zero_mem' := fun _ => rfl
  add_mem' := fun {f g} hf hg t => by
    change (f (t + twoPi) + g (t + twoPi)) = f t + g t
    rw [hf t, hg t]
  smul_mem' := fun c {f} hf t => by
    change c • f (t + twoPi) = c • f t
    rw [hf t]

/-- `periodicC0Submodule n` is closed in `ℝ →ᵇ (Fin n → ℝ)`. -/
theorem isClosed_periodicC0Submodule (n : ℕ) :
    IsClosed (periodicC0Submodule n : Set (ℝ →ᵇ (Fin n → ℝ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq f hseq hlim t
  have h1 : Tendsto (fun k => seq k (t + twoPi)) atTop (𝓝 (f (t + twoPi))) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at (t + twoPi)
  have h2 : Tendsto (fun k => seq k t) atTop (𝓝 (f t)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at t
  have heq : (fun k => seq k (t + twoPi)) = (fun k => seq k t) := by
    funext k
    exact hseq k t
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- The Banach space of `2π`-periodic continuous curves `ℝ → (Fin n → ℝ)` with the uniform norm. -/
abbrev PeriodicC0 (n : ℕ) := ↥(periodicC0Submodule n)

noncomputable instance instNormedAddCommGroupPeriodicC0 (n : ℕ) :
    NormedAddCommGroup (PeriodicC0 n) :=
  Submodule.normedAddCommGroup (periodicC0Submodule n)

noncomputable instance instNormedSpacePeriodicC0 (n : ℕ) :
    NormedSpace ℝ (PeriodicC0 n) :=
  Submodule.normedSpace (periodicC0Submodule n)

noncomputable instance instCompleteSpacePeriodicC0 (n : ℕ) : CompleteSpace (PeriodicC0 n) :=
  (isClosed_periodicC0Submodule n).completeSpace_coe

namespace PeriodicC0

variable {n : ℕ}

/-- Evaluate a `PeriodicC0 n` curve at `t : ℝ`. -/
def eval (u : PeriodicC0 n) (t : ℝ) : Fin n → ℝ := u.1 t

@[simp] theorem eval_zero (t : ℝ) : eval (0 : PeriodicC0 n) t = 0 := rfl
@[simp] theorem eval_add (u v : PeriodicC0 n) (t : ℝ) :
    eval (u + v) t = eval u t + eval v t := rfl
@[simp] theorem eval_sub (u v : PeriodicC0 n) (t : ℝ) :
    eval (u - v) t = eval u t - eval v t := rfl
@[simp] theorem eval_neg (u : PeriodicC0 n) (t : ℝ) :
    eval (-u) t = -eval u t := rfl
@[simp] theorem eval_smul (c : ℝ) (u : PeriodicC0 n) (t : ℝ) :
    eval (c • u) t = c • eval u t := rfl

theorem continuous (u : PeriodicC0 n) : Continuous (eval u) := u.1.continuous

theorem periodic (u : PeriodicC0 n) : Function.Periodic (eval u) twoPi := u.2

theorem norm_eval_le (u : PeriodicC0 n) (t : ℝ) : ‖eval u t‖ ≤ ‖u‖ :=
  u.1.norm_coe_le_norm t

theorem norm_le_iff {u : PeriodicC0 n} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ t : ℝ, ‖eval u t‖ ≤ C :=
  BoundedContinuousFunction.norm_le hC

@[ext] theorem ext {u v : PeriodicC0 n} (h : ∀ t, eval u t = eval v t) : u = v := by
  apply Subtype.ext
  ext t
  exact congrFun (h t) _

/-- Any continuous `2π`-periodic function is automatically bounded (attaining its sup on `[0, 2π]`),
so it defines an element of `PeriodicC0 n`. -/
noncomputable def ofPeriodic (f : ℝ → Fin n → ℝ) (hcont : Continuous f)
    (hper : Function.Periodic f twoPi) : PeriodicC0 n :=
  have hbdd : ∃ C : ℝ, ∀ x y : ℝ, dist (f x) (f y) ≤ C := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := twoPi)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hnorm : ∀ t : ℝ, ‖f t‖ ≤ M := fun t => by
      let k : ℤ := ⌊t / twoPi⌋
      have htwo : 0 < twoPi := twoPi_pos
      have hlt : (k : ℝ) ≤ t / twoPi ∧ t / twoPi < (k : ℝ) + 1 :=
        ⟨Int.floor_le (t / twoPi), Int.lt_floor_add_one (t / twoPi)⟩
      let s : ℝ := t - (k : ℝ) * twoPi
      have hs0 : 0 ≤ s := by
        have : (k : ℝ) * twoPi ≤ t := (le_div_iff₀ htwo).mp hlt.1
        linarith
      have hs1 : s ≤ twoPi := by
        have : t < ((k : ℝ) + 1) * twoPi := (div_lt_iff₀ htwo).mp hlt.2
        linarith
      have hfs : f t = f s := by
        have hts : t = s + (k : ℝ) * twoPi := by ring
        rw [hts]
        simpa [zsmul_eq_mul] using hper.int_mul k s
      rw [hfs]
      exact hM s ⟨hs0, hs1⟩
    refine ⟨2 * M, fun x y => ?_⟩
    rw [dist_eq_norm]
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hnorm x) (hnorm y)
      _ = 2 * M := by ring
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, hcont⟩ (Classical.choose hbdd)
    (Classical.choose_spec hbdd), hper⟩

@[simp] theorem eval_ofPeriodic (f : ℝ → Fin n → ℝ) (hcont : Continuous f)
    (hper : Function.Periodic f twoPi) (t : ℝ) :
    eval (ofPeriodic f hcont hper) t = f t := rfl

/-- Postcomposition with a continuous linear map `T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)`
as a continuous linear map `PeriodicC0 n →L[ℝ] PeriodicC0 n`. -/
noncomputable def postcompCLM (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    PeriodicC0 n →L[ℝ] PeriodicC0 n :=
  LinearMap.mkContinuous
    { toFun := fun u => ofPeriodic (fun t => T (eval u t))
        (T.continuous.comp (PeriodicC0.continuous u))
        (fun t => by simp [PeriodicC0.periodic u t])
      map_add' := fun u v => PeriodicC0.ext fun t => by
        change T (eval u t + eval v t) = T (eval u t) + T (eval v t)
        exact map_add T _ _
      map_smul' := fun c u => PeriodicC0.ext fun t => by
        change T (c • eval u t) = c • T (eval u t)
        exact map_smul T _ _ }
    ‖T‖
    (fun u => (norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg u))).mpr fun t => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖T (eval u t)‖ ≤ ‖T‖ * ‖eval u t‖ := T.le_opNorm _
        _ ≤ ‖T‖ * ‖u‖ := mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le u t) (norm_nonneg T))

@[simp] theorem eval_postcompCLM (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (u : PeriodicC0 n) (t : ℝ) :
    eval (postcompCLM T u) t = T (eval u t) := rfl

/-- Standard Euclidean dot product on `Fin n → ℝ`. -/
def dot (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

theorem abs_dot_le (x y : Fin n → ℝ) : |dot x y| ≤ (n : ℝ) * ‖x‖ * ‖y‖ := by
  unfold dot
  calc |∑ i : Fin n, x i * y i|
      ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |x i| * |y i| := by simp only [abs_mul]
    _ ≤ ∑ _i : Fin n, ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * (‖x‖ * ‖y‖) := by simp
    _ = (n : ℝ) * ‖x‖ * ‖y‖ := by ring

/-- Normalized `L²([0, 2π])` pairing `(1 / 2π) ∫_0^{2π} ⟨ψ(s), u(s)⟩ ds` as a continuous
linear functional on `PeriodicC0 n`. -/
noncomputable def pairingCLM (ψ : PeriodicC0 n) : PeriodicC0 n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => (twoPi)⁻¹ * ∫ s in (0 : ℝ)..twoPi, dot (eval ψ s) (eval u s)
      map_add' := fun u v => by
        have hcont1 : Continuous (fun s => dot (eval ψ s) (eval u s)) := by
          unfold dot
          have h1 := PeriodicC0.continuous ψ
          have h2 := PeriodicC0.continuous u
          fun_prop
        have hcont2 : Continuous (fun s => dot (eval ψ s) (eval v s)) := by
          unfold dot
          have h1 := PeriodicC0.continuous ψ
          have h2 := PeriodicC0.continuous v
          fun_prop
        have hdot : ∀ s, dot (eval ψ s) (eval (u + v) s) =
            dot (eval ψ s) (eval u s) + dot (eval ψ s) (eval v s) := fun s => by
          simp [dot, Finset.sum_add_distrib, mul_add]
        simp_rw [hdot]
        rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
            (hcont2.intervalIntegrable _ _), mul_add]
      map_smul' := fun c u => by
        have hdot : ∀ s, dot (eval ψ s) (eval (c • u) s) = c * dot (eval ψ s) (eval u s) :=
          fun s => by
            simp only [dot, eval_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hdot]
        rw [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
    ((n : ℝ) * ‖ψ‖)
    (fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos twoPi_pos]
      have hint : |∫ s in (0 : ℝ)..twoPi, dot (eval ψ s) (eval u s)| ≤
          ((n : ℝ) * ‖ψ‖ * ‖u‖) * |twoPi - 0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := twoPi)
          (C := (n : ℝ) * ‖ψ‖ * ‖u‖)
          (fun s _ => by
            rw [Real.norm_eq_abs]
            calc |dot (eval ψ s) (eval u s)|
                ≤ (n : ℝ) * ‖eval ψ s‖ * ‖eval u s‖ := abs_dot_le _ _
              _ ≤ (n : ℝ) * ‖ψ‖ * ‖u‖ := by
                  have h1 : (n : ℝ) * ‖eval ψ s‖ ≤ (n : ℝ) * ‖ψ‖ :=
                    mul_le_mul_of_nonneg_left (PeriodicC0.norm_eval_le ψ s) (Nat.cast_nonneg n)
                  exact mul_le_mul h1 (PeriodicC0.norm_eval_le u s) (norm_nonneg _)
                    (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg ψ)))
      have hpos : twoPi ≠ 0 := ne_of_gt twoPi_pos
      calc twoPi⁻¹ * |∫ s in (0 : ℝ)..twoPi, dot (eval ψ s) (eval u s)|
          ≤ twoPi⁻¹ * (((n : ℝ) * ‖ψ‖ * ‖u‖) * |twoPi - 0|) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt twoPi_pos))
        _ = (n : ℝ) * ‖ψ‖ * ‖u‖ := by
            rw [sub_zero, abs_of_pos twoPi_pos]
            field_simp [hpos])

@[simp] theorem pairingCLM_apply (ψ u : PeriodicC0 n) :
    pairingCLM ψ u = twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, dot (eval ψ s) (eval u s) := rfl

end PeriodicC0

/-! ## 2. `2π`-periodic `C¹` curves `PeriodicC1 n` -/

/-- Equivalent FTC characterization of `∀ t, HasDerivAt (eval u) (eval u' t) t` for continuous
curves `u, u' ∈ PeriodicC0 n`. -/
theorem forall_hasDerivAt_iff_integral_eq {n : ℕ} (u u' : PeriodicC0 n) :
    (∀ t : ℝ, HasDerivAt (PeriodicC0.eval u) (PeriodicC0.eval u' t) t) ↔
      ∀ t : ℝ, PeriodicC0.eval u t - PeriodicC0.eval u 0 =
        ∫ s in (0 : ℝ)..t, PeriodicC0.eval u' s := by
  constructor
  · intro h t
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((PeriodicC0.continuous u').intervalIntegrable 0 t)).symm
  · intro h t
    have hFTC : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, PeriodicC0.eval u' s)
        (PeriodicC0.eval u' t) t :=
      intervalIntegral.integral_hasDerivAt_right ((PeriodicC0.continuous u').intervalIntegrable 0 t)
        ((PeriodicC0.continuous u').stronglyMeasurableAtFilter volume (𝓝 t))
        (PeriodicC0.continuous u').continuousAt
    have heq : PeriodicC0.eval u =
        fun x => PeriodicC0.eval u 0 + ∫ s in (0 : ℝ)..x, PeriodicC0.eval u' s := by
      funext x
      have hx := h x
      exact eq_add_of_sub_eq' hx
    rw [heq]
    simpa using hFTC.const_add (PeriodicC0.eval u 0)

/-- The `ℝ`-submodule of `C¹` `2π`-periodic curves, realized as the closed derivative graph inside
`PeriodicC0 n × PeriodicC0 n`. -/
def periodicC1Submodule (n : ℕ) : Submodule ℝ (PeriodicC0 n × PeriodicC0 n) where
  carrier := {p | ∀ t : ℝ, HasDerivAt (PeriodicC0.eval p.1) (PeriodicC0.eval p.2 t) t}
  zero_mem' := fun t => by
    change HasDerivAt (fun _ => (0 : Fin n → ℝ)) 0 t
    exact hasDerivAt_const t (0 : Fin n → ℝ)
  add_mem' := fun {p q} hp hq t => (hp t).add (hq t)
  smul_mem' := fun c {p} hp t => (hp t).const_smul c

/-- `periodicC1Submodule n` is closed in `PeriodicC0 n × PeriodicC0 n`. -/
theorem isClosed_periodicC1Submodule (n : ℕ) :
    IsClosed (periodicC1Submodule n : Set (PeriodicC0 n × PeriodicC0 n)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq hlim
  rw [show p ∈ (periodicC1Submodule n : Set _) ↔
      ∀ t, HasDerivAt (PeriodicC0.eval p.1) (PeriodicC0.eval p.2 t) t from Iff.rfl]
  rw [forall_hasDerivAt_iff_integral_eq]
  intro t
  have h1 : Tendsto (fun k => (seq k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun k => (seq k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hlhs : Tendsto (fun k => PeriodicC0.eval (seq k).1 t - PeriodicC0.eval (seq k).1 0)
      atTop (𝓝 (PeriodicC0.eval p.1 t - PeriodicC0.eval p.1 0)) := by
    have ht : Tendsto (fun k => PeriodicC0.eval (seq k).1 t) atTop (𝓝 (PeriodicC0.eval p.1 t)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        (continuous_subtype_val.tendsto p.1 |>.comp h1)).tendsto_at t
    have h0 : Tendsto (fun k => PeriodicC0.eval (seq k).1 0) atTop (𝓝 (PeriodicC0.eval p.1 0)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        (continuous_subtype_val.tendsto p.1 |>.comp h1)).tendsto_at 0
    exact ht.sub h0
  have hrhs : Tendsto (fun k => ∫ s in (0 : ℝ)..t, PeriodicC0.eval (seq k).2 s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, PeriodicC0.eval p.2 s)) := by
    rw [Metric.tendsto_atTop] at h2 ⊢
    intro ε hε
    by_cases ht0 : t = 0
    · refine ⟨0, fun _ _ => ?_⟩
      simp [ht0, hε]
    · have htpos : 0 < |t| := abs_pos.mpr ht0
      obtain ⟨N, hN⟩ := h2 (ε / |t|) (div_pos hε htpos)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
          ((PeriodicC0.continuous (seq k).2).intervalIntegrable 0 t)
          ((PeriodicC0.continuous p.2).intervalIntegrable 0 t)]
      have hle : ‖∫ s in (0 : ℝ)..t, (PeriodicC0.eval (seq k).2 s - PeriodicC0.eval p.2 s)‖ ≤
          ‖(seq k).2 - p.2‖ * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
          PeriodicC0.norm_eval_le ((seq k).2 - p.2) s
      have hlt : ‖(seq k).2 - p.2‖ < ε / |t| := by
        rw [← dist_eq_norm]
        exact hN k hk
      calc ‖∫ s in (0 : ℝ)..t, (PeriodicC0.eval (seq k).2 s - PeriodicC0.eval p.2 s)‖
          ≤ ‖(seq k).2 - p.2‖ * |t - 0| := hle
        _ = ‖(seq k).2 - p.2‖ * |t| := by rw [sub_zero]
        _ < (ε / |t|) * |t| := mul_lt_mul_of_pos_right hlt htpos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt htpos)
  have heq : (fun k => PeriodicC0.eval (seq k).1 t - PeriodicC0.eval (seq k).1 0) =
      (fun k => ∫ s in (0 : ℝ)..t, PeriodicC0.eval (seq k).2 s) := by
    funext k
    exact (forall_hasDerivAt_iff_integral_eq (seq k).1 (seq k).2).mp (hseq k) t
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- The Banach space of `2π`-periodic `C¹` curves `ℝ → (Fin n → ℝ)` with `‖u‖_{C¹} = max ‖u‖_∞ ‖u'‖_∞`. -/
abbrev PeriodicC1 (n : ℕ) := ↥(periodicC1Submodule n)

noncomputable instance instNormedAddCommGroupPeriodicC1 (n : ℕ) :
    NormedAddCommGroup (PeriodicC1 n) :=
  Submodule.normedAddCommGroup (periodicC1Submodule n)

noncomputable instance instNormedSpacePeriodicC1 (n : ℕ) :
    NormedSpace ℝ (PeriodicC1 n) :=
  Submodule.normedSpace (periodicC1Submodule n)

noncomputable instance instCompleteSpacePeriodicC1 (n : ℕ) : CompleteSpace (PeriodicC1 n) :=
  (isClosed_periodicC1Submodule n).completeSpace_coe

namespace PeriodicC1

variable {n : ℕ}

/-- Continuous inclusion `PeriodicC1 n →L[ℝ] PeriodicC0 n`. -/
noncomputable def valCLM : PeriodicC1 n →L[ℝ] PeriodicC0 n :=
  (ContinuousLinearMap.fst ℝ (PeriodicC0 n) (PeriodicC0 n)).comp (periodicC1Submodule n).subtypeL

/-- Continuous differentiation `PeriodicC1 n →L[ℝ] PeriodicC0 n`. -/
noncomputable def derivCLM : PeriodicC1 n →L[ℝ] PeriodicC0 n :=
  (ContinuousLinearMap.snd ℝ (PeriodicC0 n) (PeriodicC0 n)).comp (periodicC1Submodule n).subtypeL

/-- Evaluate a `PeriodicC1 n` curve at `t : ℝ`. -/
noncomputable def eval (u : PeriodicC1 n) (t : ℝ) : Fin n → ℝ := PeriodicC0.eval (valCLM u) t

/-- Evaluate the derivative of a `PeriodicC1 n` curve at `t : ℝ`. -/
noncomputable def evalDeriv (u : PeriodicC1 n) (t : ℝ) : Fin n → ℝ := PeriodicC0.eval (derivCLM u) t

@[simp] theorem valCLM_apply (u : PeriodicC1 n) : valCLM u = u.1.1 := rfl
@[simp] theorem derivCLM_apply (u : PeriodicC1 n) : derivCLM u = u.1.2 := rfl

theorem hasDerivAt (u : PeriodicC1 n) (t : ℝ) :
    HasDerivAt (eval u) (evalDeriv u t) t := u.2 t

theorem periodic (u : PeriodicC1 n) : Function.Periodic (eval u) twoPi :=
  PeriodicC0.periodic (valCLM u)

theorem continuous (u : PeriodicC1 n) : Continuous (eval u) :=
  PeriodicC0.continuous (valCLM u)

theorem continuous_deriv (u : PeriodicC1 n) : Continuous (evalDeriv u) :=
  PeriodicC0.continuous (derivCLM u)

/-- Construct a `PeriodicC1 n` curve from `u, u' ∈ PeriodicC0 n` and a derivative proof. -/
def mk' (u u' : PeriodicC0 n)
    (h : ∀ t : ℝ, HasDerivAt (PeriodicC0.eval u) (PeriodicC0.eval u' t) t) : PeriodicC1 n :=
  ⟨(u, u'), h⟩

@[simp] theorem valCLM_mk' (u u' : PeriodicC0 n)
    (h : ∀ t : ℝ, HasDerivAt (PeriodicC0.eval u) (PeriodicC0.eval u' t) t) :
    valCLM (mk' u u' h) = u := rfl

@[simp] theorem derivCLM_mk' (u u' : PeriodicC0 n)
    (h : ∀ t : ℝ, HasDerivAt (PeriodicC0.eval u) (PeriodicC0.eval u' t) t) :
    derivCLM (mk' u u' h) = u' := rfl

@[ext] theorem ext {u v : PeriodicC1 n} (h : ∀ t, eval u t = eval v t) : u = v := by
  have h1 : valCLM u = valCLM v := PeriodicC0.ext h
  have h2 : derivCLM u = derivCLM v := PeriodicC0.ext fun t => by
    have hu : HasDerivAt (eval u) (evalDeriv u t) t := PeriodicC1.hasDerivAt u t
    have hv : HasDerivAt (eval u) (evalDeriv v t) t := by
      have heq : eval u = eval v := funext h
      rw [heq]; exact PeriodicC1.hasDerivAt v t
    exact hu.unique hv
  exact Subtype.ext (Prod.ext h1 h2)

theorem norm_eq_max (u : PeriodicC1 n) : ‖u‖ = max ‖valCLM u‖ ‖derivCLM u‖ := by
  rfl

end PeriodicC1

/-! ## 3. The Hadamard Nemytskii operator and its strict Fréchet derivative at `ε = 0` -/

/-- Desingularized Hadamard Nemytskii operator
`H(ε, μ, u)(s) = ∫_{0}^{1} A(μ, (t * ε) • u(s)) (u(s)) dt`. -/
noncomputable def hadamardOp {n : ℕ}
    (A : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (ε μ : ℝ) (u : PeriodicC0 n) : PeriodicC0 n :=
  PeriodicC0.ofPeriodic
    (fun s => ∫ t in (0 : ℝ)..(1 : ℝ), A μ ((t * ε) • PeriodicC0.eval u s) (PeriodicC0.eval u s))
    (by
      -- Continuity in `s` follows from joint continuity on the compact `[0, 1]`
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          A μ ((p.2 * ε) • PeriodicC0.eval u p.1) (PeriodicC0.eval u p.1)) := by
        have h1 : Continuous (fun p : ℝ × ℝ =>
            A μ ((p.2 * ε) • PeriodicC0.eval u p.1)) :=
          hAcont.comp (continuous_const.prodMk
            (((continuous_snd.mul continuous_const).smul
              ((PeriodicC0.continuous u).comp continuous_fst))))
        exact h1.clm_apply ((PeriodicC0.continuous u).comp continuous_fst)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1)
    (fun s => by simp [PeriodicC0.periodic u s])

@[simp] theorem eval_hadamardOp {n : ℕ}
    (A : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (ε μ : ℝ) (u : PeriodicC0 n) (s : ℝ) :
    PeriodicC0.eval (hadamardOp A hAcont ε μ u) s =
      ∫ t in (0 : ℝ)..(1 : ℝ), A μ ((t * ε) • PeriodicC0.eval u s) (PeriodicC0.eval u s) := rfl

/-- **Hadamard desingularization identity:** when `f(μ, 0) = 0` and `D_x f(μ, x) = A(μ, x)`,
`ε • H(ε, μ, u)(s) = f(μ, ε • u(s))` for every `ε, μ, u, s`. -/
theorem hadamardOp_mul_eq {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (A : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (hf0 : ∀ μ, f μ 0 = 0)
    (hfderiv : ∀ μ x, HasFDerivAt (f μ) (A μ x) x)
    (ε μ : ℝ) (u : PeriodicC0 n) (s : ℝ) :
    ε • PeriodicC0.eval (hadamardOp A hAcont ε μ u) s = f μ (ε • PeriodicC0.eval u s) := by
  rw [eval_hadamardOp, ← intervalIntegral.integral_smul]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => f μ ((τ * ε) • PeriodicC0.eval u s))
        (ε • A μ ((t * ε) • PeriodicC0.eval u s) (PeriodicC0.eval u s)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ : ℝ => (τ * ε) • PeriodicC0.eval u s)
        (ε • PeriodicC0.eval u s) t := by
      have h1 : HasDerivAt (fun τ : ℝ => τ * ε) ε t := by
        simpa using (hasDerivAt_id t).mul_const ε
      simpa using h1.smul_const (PeriodicC0.eval u s)
    have hcomp := (hfderiv μ ((t * ε) • PeriodicC0.eval u s)).comp_hasDerivAt t hlin
    simpa [Function.comp_def, map_smul] using hcomp
  have hint : IntervalIntegrable
      (fun t => ε • A μ ((t * ε) • PeriodicC0.eval u s) (PeriodicC0.eval u s)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hA1 : Continuous (fun t : ℝ => A μ ((t * ε) • PeriodicC0.eval u s)) :=
      hAcont.comp (continuous_const.prodMk
        ((continuous_id.mul continuous_const).smul continuous_const))
    exact Continuous.const_smul (hA1.clm_apply continuous_const) ε
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, zero_smul, hf0 μ, sub_zero] at hFTC
  exact hFTC

/-- **Strict Fréchet differentiability of the Hadamard Nemytskii operator at `(0, μ₀, φ)`:**
assuming only that `(μ, x) ↦ A(μ, x)` has a strict Fréchet derivative `DA` at `(μ₀, 0)`,
the map `(ε, μ, u) ↦ hadamardOp A hAcont ε μ u` has strict Fréchet derivative at `(0, μ₀, φ)`
given by
`(δε, δμ, δu) ↦ (δε / 2) • B₂(φ, φ) + δμ • A₁(φ) + A₀(δu)`,
where `A₀ = A μ₀ 0`, `A₁ = DA (1, 0)`, and `B₂(v) = DA (0, v)`. -/
theorem hasStrictFDerivAt_hadamardOp {n : ℕ}
    (A : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (DA : ℝ × (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (μ₀ : ℝ)
    (hDA : HasStrictFDerivAt (Function.uncurry A) DA (μ₀, (0 : Fin n → ℝ)))
    (φ : PeriodicC0 n) :
    let A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := A μ₀ 0
    let A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := DA (1, 0)
    let q₂ : PeriodicC0 n :=
      PeriodicC0.ofPeriodic (fun s => (1 / 2 : ℝ) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)))
        (by
          have hφ := PeriodicC0.continuous φ
          have hDAc := DA.continuous
          fun_prop)
        (fun s => by simp [PeriodicC0.periodic φ s])
    let v₁ : PeriodicC0 n := PeriodicC0.postcompCLM A₁ φ
    let DH : ℝ × ℝ × PeriodicC0 n →L[ℝ] PeriodicC0 n :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × PeriodicC0 n)) q₂) +
      (ContinuousLinearMap.smulRight
        ((ContinuousLinearMap.fst ℝ ℝ (PeriodicC0 n)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × PeriodicC0 n))) v₁) +
      ((PeriodicC0.postcompCLM A₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ (PeriodicC0 n)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × PeriodicC0 n))))
    HasStrictFDerivAt (fun p : ℝ × ℝ × PeriodicC0 n => hadamardOp A hAcont p.1 p.2.1 p.2.2)
      DH (0, μ₀, φ) := by
  intro A₀ A₁ q₂ v₁ DH
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- Constants controlling the linearization error
  let Mφ : ℝ := ‖φ‖ + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hDA_norm_nn : 0 ≤ ‖DA‖ := norm_nonneg DA
  -- Choose ε_A > 0 for the strict derivative of A at (μ₀, 0)
  let cA : ℝ := c / (6 * (Mφ * (Mφ + 1)))
  have hcA : 0 < cA := by positivity
  have hDA_o := (Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hDA)) hcA
  rw [nhds_prod_eq, Filter.eventually_iff] at hDA_o
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := Filter.mem_prod_iff.mp hDA_o
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
  -- Continuity of A at (μ₀, 0) for the `A(μ₂, x₂) - A₀` term
  have hA_contAt : ContinuousAt (Function.uncurry A) (μ₀, (0 : Fin n → ℝ)) :=
    hAcont.continuousAt
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.continuousAt_iff.mp hA_contAt (c / 3) (by positivity)
  -- Choose radius δ > 0 around (0, μ₀, φ)
  let δ : ℝ := min (min (min r₁ r₂) r₃)
    (min (min (1 : ℝ) (min (r₁ / Mφ) (r₂ / Mφ)))
      (min (r₃ / Mφ) (c / (6 * (‖DA‖ + 1) * (Mφ + 1)))))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hmem : Metric.ball ((0 : ℝ), μ₀, φ) δ ×ˢ Metric.ball ((0 : ℝ), μ₀, φ) δ ∈
      𝓝 ((0 : ℝ), μ₀, φ) ×ˢ 𝓝 ((0 : ℝ), μ₀, φ) :=
    Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ_pos) (Metric.ball_mem_nhds _ hδ_pos)
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨⟨ε₁, μ₁, u₁⟩, ⟨ε₂, μ₂, u₂⟩⟩ ⟨hp₁, hp₂⟩
  -- Extract coordinate bounds from hp₁, hp₂
  have hp₁' : max ‖ε₁‖ (max ‖μ₁ - μ₀‖ ‖u₁ - φ‖) < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, sub_zero] using hp₁
  have hp₂' : max ‖ε₂‖ (max ‖μ₂ - μ₀‖ ‖u₂ - φ‖) < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, sub_zero] using hp₂
  have hε₁_lt : |ε₁| < δ := by simpa [Real.norm_eq_abs] using lt_of_le_of_lt (le_max_left _ _) hp₁'
  have hμ₁_lt : |μ₁ - μ₀| < δ := by
    simpa [Real.norm_eq_abs] using
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp₁'
  have hu₁_lt : ‖u₁ - φ‖ < δ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp₁'
  have hε₂_lt : |ε₂| < δ := by simpa [Real.norm_eq_abs] using lt_of_le_of_lt (le_max_left _ _) hp₂'
  have hμ₂_lt : |μ₂ - μ₀| < δ := by
    simpa [Real.norm_eq_abs] using
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp₂'
  have hu₂_lt : ‖u₂ - φ‖ < δ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp₂'
  have hδ_le_r₁ : δ ≤ r₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_le_r₂ : δ ≤ r₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_le_r₃ : δ ≤ r₃ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_1 : δ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_le_r₁M : δ ≤ r₁ / Mφ :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_le_r₂M : δ ≤ r₂ / Mφ :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ_le_r₃M : δ ≤ r₃ / Mφ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le_c : δ ≤ c / (6 * (‖DA‖ + 1) * (Mφ + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu₁_le : ‖u₁‖ ≤ Mφ := by
    calc ‖u₁‖ = ‖φ + (u₁ - φ)‖ := by abel_nf
      _ ≤ ‖φ‖ + ‖u₁ - φ‖ := norm_add_le _ _
      _ ≤ ‖φ‖ + 1 := by linarith
  have hu₂_le : ‖u₂‖ ≤ Mφ := by
    calc ‖u₂‖ = ‖φ + (u₂ - φ)‖ := by abel_nf
      _ ≤ ‖φ‖ + ‖u₂ - φ‖ := norm_add_le _ _
      _ ≤ ‖φ‖ + 1 := by linarith
  -- Distance between the two input triples
  let D : ℝ := ‖((ε₁, μ₁, u₁) - (ε₂, μ₂, u₂) : ℝ × ℝ × PeriodicC0 n)‖
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hdε_le : |ε₁ - ε₂| ≤ D := by
    have : ‖ε₁ - ε₂‖ ≤ D := le_max_left _ _
    simpa [Real.norm_eq_abs] using this
  have hdμ_le : |μ₁ - μ₂| ≤ D := by
    have : ‖μ₁ - μ₂‖ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    simpa [Real.norm_eq_abs] using this
  have hdu_le : ‖u₁ - u₂‖ ≤ D :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- Reduce the Banach norm bound to a pointwise bound in `s : ℝ`
  change ‖hadamardOp A hAcont ε₁ μ₁ u₁ - hadamardOp A hAcont ε₂ μ₂ u₂ -
      DH ((ε₁, μ₁, u₁) - (ε₂, μ₂, u₂))‖ ≤ c * D
  rw [PeriodicC0.norm_le_iff (mul_nonneg (le_of_lt hc) hD_nn)]
  intro s
  -- Rewrite the LHS at `s` as an integral over `t ∈ [0, 1]`
  let x₁ : ℝ → Fin n → ℝ := fun t => (t * ε₁) • PeriodicC0.eval u₁ s
  let x₂ : ℝ → Fin n → ℝ := fun t => (t * ε₂) • PeriodicC0.eval u₂ s
  have hH1 : PeriodicC0.eval (hadamardOp A hAcont ε₁ μ₁ u₁) s =
      ∫ t in (0 : ℝ)..(1 : ℝ), A μ₁ (x₁ t) (PeriodicC0.eval u₁ s) := rfl
  have hH2 : PeriodicC0.eval (hadamardOp A hAcont ε₂ μ₂ u₂) s =
      ∫ t in (0 : ℝ)..(1 : ℝ), A μ₂ (x₂ t) (PeriodicC0.eval u₂ s) := rfl
  have hDH_eval : PeriodicC0.eval (DH ((ε₁, μ₁, u₁) - (ε₂, μ₂, u₂))) s =
      ∫ t in (0 : ℝ)..(1 : ℝ),
        (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) +
        (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) +
        A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
    have hint_t : ∫ t in (0 : ℝ)..(1 : ℝ), t = (1 / 2 : ℝ) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t * t / 2) (f' := fun t : ℝ => t) (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun t _ => by
          have h := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 : ℝ)
          convert h using 1
          ring)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at hFTC
      exact hFTC
    have h1 : ∫ t in (0 : ℝ)..(1 : ℝ),
        (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) =
        ((ε₁ - ε₂) * (1 / 2 : ℝ)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) := by
      have : (fun t : ℝ => (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s))) =
          fun t : ℝ => t • ((ε₁ - ε₂) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s))) := by
        funext t; rw [smul_smul]
      rw [this, intervalIntegral.integral_smul_const, hint_t, smul_smul, mul_comm]
    have h2 : ∫ _t in (0 : ℝ)..(1 : ℝ), (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) =
        (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) := by
      simp
    have h3 : ∫ _t in (0 : ℝ)..(1 : ℝ), A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) =
        A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
      simp
    have hi1 : IntervalIntegrable
        (fun t : ℝ => (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)))
        volume 0 1 :=
      ((continuous_id.mul continuous_const).smul continuous_const).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun _t : ℝ => (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s))) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi3 : IntervalIntegrable
        (fun _t : ℝ => A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, h1, h2, h3]
    change (ε₁ - ε₂) • ((1 / 2 : ℝ) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s))) +
        (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) +
        A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) = _
    rw [smul_smul]
  have hint1 : IntervalIntegrable (fun t => A μ₁ (x₁ t) (PeriodicC0.eval u₁ s)) volume 0 1 :=
    ((hAcont.comp (continuous_const.prodMk
      ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t => A μ₂ (x₂ t) (PeriodicC0.eval u₂ s)) volume 0 1 :=
    ((hAcont.comp (continuous_const.prodMk
      ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun t : ℝ =>
      (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) +
      (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) +
      A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)) volume 0 1 :=
    ((((continuous_id.mul continuous_const).smul continuous_const).add continuous_const).add
      continuous_const).intervalIntegrable 0 1
  rw [PeriodicC0.eval_sub, PeriodicC0.eval_sub, hH1, hH2, hDH_eval,
    ← intervalIntegral.integral_sub hint1 hint2,
    ← intervalIntegral.integral_sub (hint1.sub hint2) hint3]
  -- Bound the integral by bounding the integrand uniformly for `t ∈ [0, 1]`
  have hbound : ‖∫ t in (0 : ℝ)..(1 : ℝ),
      (A μ₁ (x₁ t) (PeriodicC0.eval u₁ s) - A μ₂ (x₂ t) (PeriodicC0.eval u₂ s) -
        ((t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) +
         (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) +
         A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)))‖ ≤
      (c * D) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    -- Pointwise norm bounds on `x₁ t, x₂ t`
    have hx₁_norm : ‖x₁ t‖ ≤ |ε₁| * Mφ := by
      dsimp only [x₁]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
      calc t * |ε₁| * ‖PeriodicC0.eval u₁ s‖
          ≤ 1 * |ε₁| * Mφ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
              (le_trans (PeriodicC0.norm_eval_le u₁ s) hu₁_le) (norm_nonneg _) (by positivity)
        _ = |ε₁| * Mφ := by ring
    have hx₂_norm : ‖x₂ t‖ ≤ |ε₂| * Mφ := by
      dsimp only [x₂]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
      calc t * |ε₂| * ‖PeriodicC0.eval u₂ s‖
          ≤ 1 * |ε₂| * Mφ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
              (le_trans (PeriodicC0.norm_eval_le u₂ s) hu₂_le) (norm_nonneg _) (by positivity)
        _ = |ε₂| * Mφ := by ring
    have hx₁_r₁ : ‖x₁ t‖ < r₁ := by
      calc ‖x₁ t‖ ≤ |ε₁| * Mφ := hx₁_norm
        _ < δ * Mφ := mul_lt_mul_of_pos_right hε₁_lt hMφ_pos
        _ ≤ (r₁ / Mφ) * Mφ := mul_le_mul_of_nonneg_right hδ_le_r₁M (le_of_lt hMφ_pos)
        _ = r₁ := div_mul_cancel₀ r₁ (ne_of_gt hMφ_pos)
    have hx₂_r₂ : ‖x₂ t‖ < r₂ := by
      calc ‖x₂ t‖ ≤ |ε₂| * Mφ := hx₂_norm
        _ < δ * Mφ := mul_lt_mul_of_pos_right hε₂_lt hMφ_pos
        _ ≤ (r₂ / Mφ) * Mφ := mul_le_mul_of_nonneg_right hδ_le_r₂M (le_of_lt hMφ_pos)
        _ = r₂ := div_mul_cancel₀ r₂ (ne_of_gt hMφ_pos)
    have hx₂_r₃ : ‖x₂ t‖ < r₃ := by
      calc ‖x₂ t‖ ≤ |ε₂| * Mφ := hx₂_norm
        _ < δ * Mφ := mul_lt_mul_of_pos_right hε₂_lt hMφ_pos
        _ ≤ (r₃ / Mφ) * Mφ := mul_le_mul_of_nonneg_right hδ_le_r₃M (le_of_lt hMφ_pos)
        _ = r₃ := div_mul_cancel₀ r₃ (ne_of_gt hMφ_pos)
    -- Apply strict derivative of A to ((μ₁, x₁ t), (μ₂, x₂ t))
    have hmem1 : (μ₁, x₁ t) ∈ U₁ := hball₁ (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm, Real.norm_eq_abs] using lt_of_lt_of_le hμ₁_lt hδ_le_r₁)
        (by simpa [dist_eq_norm, sub_zero] using hx₁_r₁))
    have hmem2 : (μ₂, x₂ t) ∈ U₂ := hball₂ (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm, Real.norm_eq_abs] using lt_of_lt_of_le hμ₂_lt hδ_le_r₂)
        (by simpa [dist_eq_norm, sub_zero] using hx₂_r₂))
    have hA_err : ‖A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)‖ ≤
        cA * ‖((μ₁, x₁ t) - (μ₂, x₂ t) : ℝ × (Fin n → ℝ))‖ := by
      have hraw := hUsub (show ((μ₁, x₁ t), (μ₂, x₂ t)) ∈ U₁ ×ˢ U₂ from ⟨hmem1, hmem2⟩)
      exact hraw
    -- Apply continuity of A to (μ₂, x₂ t)
    have hA₂_err : ‖A μ₂ (x₂ t) - A₀‖ < c / 3 := by
      have hdist : dist (μ₂, x₂ t) (μ₀, (0 : Fin n → ℝ)) < r₃ := by
        rw [Prod.dist_eq]
        exact max_lt (by simpa [dist_eq_norm, Real.norm_eq_abs] using lt_of_lt_of_le hμ₂_lt hδ_le_r₃)
          (by simpa [dist_eq_norm, sub_zero] using hx₂_r₃)
      simpa [dist_eq_norm, Function.uncurry, A₀] using hball₃ hdist
    -- Bound ‖x₁ t - x₂ t‖ and ‖(x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • φ s‖
    have hdx_eq : x₁ t - x₂ t =
        (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s +
        (t * (ε₁ - ε₂)) • (PeriodicC0.eval u₂ s - PeriodicC0.eval φ s) +
        (t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
      dsimp only [x₁, x₂]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hdx_rem : ‖(x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s‖ ≤ 2 * δ * D := by
      have hsub : (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s =
          (t * (ε₁ - ε₂)) • (PeriodicC0.eval u₂ s - PeriodicC0.eval φ s) +
          (t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
        rw [hdx_eq]; abel
      rw [hsub]
      calc ‖(t * (ε₁ - ε₂)) • (PeriodicC0.eval u₂ s - PeriodicC0.eval φ s) +
            (t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖
          ≤ ‖(t * (ε₁ - ε₂)) • (PeriodicC0.eval u₂ s - PeriodicC0.eval φ s)‖ +
            ‖(t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖ := norm_add_le _ _
        _ = |t * (ε₁ - ε₂)| * ‖PeriodicC0.eval (u₂ - φ) s‖ +
            |t * ε₁| * ‖PeriodicC0.eval (u₁ - u₂) s‖ := by
            simp only [norm_smul, Real.norm_eq_abs, PeriodicC0.eval_sub]
        _ ≤ D * δ + δ * D := by
            have h1 : |t * (ε₁ - ε₂)| ≤ D := by
              rw [abs_mul, abs_of_nonneg ht0]
              calc t * |ε₁ - ε₂| ≤ 1 * D := mul_le_mul ht1 hdε_le (abs_nonneg _) (by norm_num)
                _ = D := one_mul D
            have h2 : ‖PeriodicC0.eval (u₂ - φ) s‖ ≤ δ :=
              le_trans (PeriodicC0.norm_eval_le (u₂ - φ) s) (le_of_lt hu₂_lt)
            have h3 : |t * ε₁| ≤ δ := by
              rw [abs_mul, abs_of_nonneg ht0]
              calc t * |ε₁| ≤ 1 * δ := mul_le_mul ht1 (le_of_lt hε₁_lt) (abs_nonneg _) (by norm_num)
                _ = δ := one_mul δ
            have h4 : ‖PeriodicC0.eval (u₁ - u₂) s‖ ≤ D :=
              le_trans (PeriodicC0.norm_eval_le (u₁ - u₂) s) hdu_le
            exact add_le_add
              (mul_le_mul h1 h2 (norm_nonneg _) hD_nn)
              (mul_le_mul h3 h4 (norm_nonneg _) (le_of_lt hδ_pos))
        _ = 2 * δ * D := by ring
    have hdx_le : ‖x₁ t - x₂ t‖ ≤ (Mφ + 1) * D := by
      have hdx_split : x₁ t - x₂ t =
          (t * (ε₁ - ε₂)) • PeriodicC0.eval u₂ s +
          (t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
        dsimp only [x₁, x₂]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdx_split]
      calc ‖(t * (ε₁ - ε₂)) • PeriodicC0.eval u₂ s +
            (t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖
          ≤ ‖(t * (ε₁ - ε₂)) • PeriodicC0.eval u₂ s‖ +
            ‖(t * ε₁) • (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖ := norm_add_le _ _
        _ = |t * (ε₁ - ε₂)| * ‖PeriodicC0.eval u₂ s‖ +
            |t * ε₁| * ‖PeriodicC0.eval (u₁ - u₂) s‖ := by
            simp only [norm_smul, Real.norm_eq_abs, PeriodicC0.eval_sub]
        _ ≤ D * Mφ + 1 * D := by
            have h1 : |t * (ε₁ - ε₂)| ≤ D := by
              rw [abs_mul, abs_of_nonneg ht0]
              calc t * |ε₁ - ε₂| ≤ 1 * D := mul_le_mul ht1 hdε_le (abs_nonneg _) (by norm_num)
                _ = D := one_mul D
            have h2 : ‖PeriodicC0.eval u₂ s‖ ≤ Mφ := le_trans (PeriodicC0.norm_eval_le u₂ s) hu₂_le
            have h3 : |t * ε₁| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg ht0]
              calc t * |ε₁| ≤ 1 * 1 := mul_le_mul ht1 (le_trans (le_of_lt hε₁_lt) hδ_le_1)
                    (abs_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            have h4 : ‖PeriodicC0.eval (u₁ - u₂) s‖ ≤ D :=
              le_trans (PeriodicC0.norm_eval_le (u₁ - u₂) s) hdu_le
            exact add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hD_nn)
              (mul_le_mul h3 h4 (norm_nonneg _) (by norm_num))
        _ = (Mφ + 1) * D := by ring
    have hpair_le : ‖((μ₁, x₁ t) - (μ₂, x₂ t) : ℝ × (Fin n → ℝ))‖ ≤ (Mφ + 1) * D := by
      rw [Prod.norm_def]
      refine max_le ?_ hdx_le
      change ‖μ₁ - μ₂‖ ≤ (Mφ + 1) * D
      have h1 : ‖μ₁ - μ₂‖ ≤ D := by simpa [Real.norm_eq_abs] using hdμ_le
      have h2 : D ≤ (Mφ + 1) * D := by
        simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ Mφ + 1) hD_nn
      exact le_trans h1 h2
    -- Algebraic 4-piece decomposition of the integrand:
    -- E1 = (A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA(μ₁ - μ₂, x₁ t - x₂ t)) (u₁ s)
    -- E2 = DA(μ₁ - μ₂, x₁ t - x₂ t) (u₁ s - φ s)
    -- E3 = DA(0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • φ s) (φ s)
    -- E4 = (A μ₂ (x₂ t) - A₀) (u₁ s - u₂ s)
    have hDA_lin :
        DA (μ₁ - μ₂, (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s) (PeriodicC0.eval φ s) =
        (t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) +
        (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) := by
      have hdecomp : (μ₁ - μ₂, (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s) =
          (μ₁ - μ₂) • ((1 : ℝ), (0 : Fin n → ℝ)) +
          (t * (ε₁ - ε₂)) • ((0 : ℝ), PeriodicC0.eval φ s) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      simp only [add_apply, smul_apply, A₁]
      abel
    have hident :
        A μ₁ (x₁ t) (PeriodicC0.eval u₁ s) - A μ₂ (x₂ t) (PeriodicC0.eval u₂ s) -
          ((t * (ε₁ - ε₂)) • (DA (0, PeriodicC0.eval φ s) (PeriodicC0.eval φ s)) +
           (μ₁ - μ₂) • (A₁ (PeriodicC0.eval φ s)) +
           A₀ (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)) =
        (A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s) +
        (DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s - PeriodicC0.eval φ s) +
        (DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s)) (PeriodicC0.eval φ s) +
        (A μ₂ (x₂ t) - A₀) (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s) := by
      rw [← hDA_lin]
      have hDA_sub : DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s) =
          DA (μ₁ - μ₂, x₁ t - x₂ t) - DA (μ₁ - μ₂, (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s) := by
        rw [← map_sub]; congr 1; ext <;> simp
      rw [hDA_sub]
      simp only [sub_apply, map_sub]
      abel
    rw [hident]
    -- Bound each of the 4 error pieces by (c/3)*D or (c/6)*D
    have hE1 : ‖(A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s)‖ ≤
        (c / 6) * D := by
      calc ‖(A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s)‖
          ≤ ‖A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)‖ * ‖PeriodicC0.eval u₁ s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (cA * ((Mφ + 1) * D)) * Mφ := by
            refine mul_le_mul (le_trans hA_err (mul_le_mul_of_nonneg_left hpair_le (le_of_lt hcA)))
              (le_trans (PeriodicC0.norm_eval_le u₁ s) hu₁_le) (norm_nonneg _) (by positivity)
        _ = (c / 6) * D := by
            dsimp only [cA]
            have hM1 : Mφ ≠ 0 := ne_of_gt hMφ_pos
            have hM2 : Mφ + 1 ≠ 0 := by linarith
            field_simp [hM1, hM2]
    have hE2 : ‖(DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s - PeriodicC0.eval φ s)‖ ≤
        (c / 6) * D := by
      calc ‖(DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s - PeriodicC0.eval φ s)‖
          ≤ ‖DA (μ₁ - μ₂, x₁ t - x₂ t)‖ * ‖PeriodicC0.eval (u₁ - φ) s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖DA‖ * ((Mφ + 1) * D)) * δ := by
            have h1 : ‖DA (μ₁ - μ₂, x₁ t - x₂ t)‖ ≤ ‖DA‖ * ((Mφ + 1) * D) :=
              le_trans (DA.le_opNorm _) (mul_le_mul_of_nonneg_left hpair_le hDA_norm_nn)
            have h2 : ‖PeriodicC0.eval (u₁ - φ) s‖ ≤ δ :=
              le_trans (PeriodicC0.norm_eval_le (u₁ - φ) s) (le_of_lt hu₁_lt)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ ((‖DA‖ + 1) * (Mφ + 1) * D) * (c / (6 * (‖DA‖ + 1) * (Mφ + 1))) := by
            have h1 : ‖DA‖ * ((Mφ + 1) * D) ≤ (‖DA‖ + 1) * (Mφ + 1) * D := by
              rw [mul_assoc (‖DA‖ + 1)]
              exact mul_le_mul_of_nonneg_right (by linarith : ‖DA‖ ≤ ‖DA‖ + 1)
                (mul_nonneg (by linarith) hD_nn)
            exact mul_le_mul h1 hδ_le_c (le_of_lt hδ_pos) (by positivity)
        _ = (c / 6) * D := by
            have h1 : ‖DA‖ + 1 ≠ 0 := by positivity
            have h2 : Mφ + 1 ≠ 0 := by linarith
            field_simp [h1, h2]
    have hE3 : ‖(DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s))
        (PeriodicC0.eval φ s)‖ ≤ (c / 3) * D := by
      have h0norm : ‖((0 : ℝ), (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s)‖ ≤
          2 * δ * D := by
        rw [Prod.norm_def, norm_zero]
        exact max_le (by positivity) hdx_rem
      calc ‖(DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s))
            (PeriodicC0.eval φ s)‖
          ≤ ‖DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s)‖ *
              ‖PeriodicC0.eval φ s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖DA‖ * (2 * δ * D)) * Mφ := by
            have h1 : ‖DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s)‖ ≤
                ‖DA‖ * (2 * δ * D) :=
              le_trans (DA.le_opNorm _) (mul_le_mul_of_nonneg_left h0norm hDA_norm_nn)
            have h2 : ‖PeriodicC0.eval φ s‖ ≤ Mφ := le_trans (PeriodicC0.norm_eval_le φ s) (by linarith)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ (2 * (‖DA‖ + 1) * (Mφ + 1) * D) * (c / (6 * (‖DA‖ + 1) * (Mφ + 1))) := by
            have h1 : ‖DA‖ * (2 * δ * D) * Mφ = (2 * ‖DA‖ * Mφ * D) * δ := by ring
            rw [h1]
            have h2 : 2 * ‖DA‖ * Mφ * D ≤ 2 * (‖DA‖ + 1) * (Mφ + 1) * D := by
              have hA : ‖DA‖ * Mφ ≤ (‖DA‖ + 1) * (Mφ + 1) :=
                mul_le_mul (by linarith) (by linarith) (le_of_lt hMφ_pos) (by positivity)
              have hB : 2 * (‖DA‖ * Mφ) * D ≤ 2 * ((‖DA‖ + 1) * (Mφ + 1)) * D :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hD_nn
              linarith
            exact mul_le_mul h2 hδ_le_c (le_of_lt hδ_pos) (by positivity)
        _ = (c / 3) * D := by
            have h1 : ‖DA‖ + 1 ≠ 0 := by positivity
            have h2 : Mφ + 1 ≠ 0 := by linarith
            field_simp [h1, h2]
            ring
    have hE4 : ‖(A μ₂ (x₂ t) - A₀) (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖ ≤
        (c / 3) * D := by
      calc ‖(A μ₂ (x₂ t) - A₀) (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖
          ≤ ‖A μ₂ (x₂ t) - A₀‖ * ‖PeriodicC0.eval (u₁ - u₂) s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c / 3) * D := mul_le_mul (le_of_lt hA₂_err)
            (le_trans (PeriodicC0.norm_eval_le (u₁ - u₂) s) hdu_le)
            (norm_nonneg _) (by positivity)
    have hsum : ‖(A μ₁ (x₁ t) - A μ₂ (x₂ t) - DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s) +
          (DA (μ₁ - μ₂, x₁ t - x₂ t)) (PeriodicC0.eval u₁ s - PeriodicC0.eval φ s) +
          (DA (0, (x₁ t - x₂ t) - (t * (ε₁ - ε₂)) • PeriodicC0.eval φ s)) (PeriodicC0.eval φ s) +
          (A μ₂ (x₂ t) - A₀) (PeriodicC0.eval u₁ s - PeriodicC0.eval u₂ s)‖ ≤
        (c / 6) * D + (c / 6) * D + (c / 3) * D + (c / 3) * D :=
      le_trans (norm_add_le _ _)
        (add_le_add
          (le_trans (norm_add_le _ _)
            (add_le_add (le_trans (norm_add_le _ _) (add_le_add hE1 hE2)) hE3))
          hE4)
    have hcd : (c / 6) * D + (c / 6) * D + (c / 3) * D + (c / 3) * D = c * D := by ring
    exact hcd ▸ hsum
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hbound
  exact hbound

end CRNT.HopfBanach
