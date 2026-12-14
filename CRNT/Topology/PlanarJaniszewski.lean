import CRNT.Analysis.BrouwerConvex
import CRNT.Analysis.ConvexProjection
import CRNT.Oscillation.PlanarJordanSeparation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.TietzeExtension

/-!
# Rectangle crossing, homotopy angle lifting, Janiszewski's theorem, and arc non-separation

This module provides the planar topological engine needed for the Jordan Curve Theorem
(`CRNT/Topology/JordanCurveMaehara.lean`) using only:
- `CRNT.Analysis.poincare_miranda` and `CRNT.Analysis.brouwer_compact_convex` (already proved from
  Sperner's lemma),
- Mathlib's Tietze extension theorem (`exists_extension_forall_mem_Icc_of_isClosedEmbedding`), and
- continuous angle lifting via `Complex.arg` and `Complex.exp`.

## Main results

1. `rectangle_crossing`: any continuous path in `[a, b] × [c, d]` joining the left wall to the right
   wall intersects any continuous path in `[a, b] × [c, d]` joining the bottom wall to the top wall.
2. `exists_continuous_angle_of_homotopy` / `exists_continuous_angle_of_path_compl`: if a point `p`
   is joined by a continuous path in `ℝ² \ K` (for compact `K`) to a point outside a ball containing
   `K`, then `x ↦ (x - p) / ‖x - p‖` admits a continuous real angle lift `φ : K → ℝ`.
3. `no_continuous_angle_on_boundary_of_bounded_open`: if `U ⊂ ℝ²` is nonempty, open, and bounded
   with `p ∈ U` and `frontier U ⊆ K` (`K` compact, `p ∉ K`), then `x ↦ (x - p) / ‖x - p‖` admits NO
   continuous real angle lift on `K` (proved by Tietze extension + 2D Brouwer fixed point theorem).
4. `janiszewski_unbounded`: if `K₁, K₂ ⊂ ℝ²` are compact with `IsPreconnected (K₁ ∩ K₂)` and
   `p ∉ K₁ ∪ K₂` lies in the unbounded component of both `ℝ² \ K₁` and `ℝ² \ K₂`, then `p` lies in
   the unbounded component of `ℝ² \ (K₁ ∪ K₂)`.
5. `arc_non_separation`: for any simple arc `A = γ '' [0, 1] ⊂ ℝ²`, the complement `ℝ² \ A` is
   connected.
6. `simpleLoop_component_frontier`: every connected component `U` of `ℝ² \ L.trace` for a
   `SimplePlanarLoop` `L` satisfies `frontier U = L.trace`.
-/

open Set Metric Filter Topology

namespace CRNT
namespace Planar

/-! ## 1. Isometric identification `Phase2 ≃ ℂ` and unit-circle helpers -/

/-- Identify `Phase2 = EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def phase2ToComplex (p : Phase2) : ℂ := ⟨p 0, p 1⟩

/-- Inverse identification `ℂ → Phase2`. -/
def complexToPhase2 (z : ℂ) : Phase2 := WithLp.toLp 2 ![z.re, z.im]

@[simp] theorem phase2ToComplex_complexToPhase2 (z : ℂ) :
    phase2ToComplex (complexToPhase2 z) = z := by
  apply Complex.ext <;> simp [phase2ToComplex, complexToPhase2]

@[simp] theorem complexToPhase2_phase2ToComplex (p : Phase2) :
    complexToPhase2 (phase2ToComplex p) = p := by
  ext i; fin_cases i <;> simp [phase2ToComplex, complexToPhase2]

@[simp] theorem phase2ToComplex_zero : phase2ToComplex 0 = 0 := by
  apply Complex.ext <;> simp [phase2ToComplex]

@[simp] theorem phase2ToComplex_add (p q : Phase2) :
    phase2ToComplex (p + q) = phase2ToComplex p + phase2ToComplex q := by
  apply Complex.ext <;> simp [phase2ToComplex]

@[simp] theorem phase2ToComplex_sub (p q : Phase2) :
    phase2ToComplex (p - q) = phase2ToComplex p - phase2ToComplex q := by
  apply Complex.ext <;> simp [phase2ToComplex]

@[simp] theorem phase2ToComplex_smul (c : ℝ) (p : Phase2) :
    phase2ToComplex (c • p) = (c : ℂ) * phase2ToComplex p := by
  apply Complex.ext <;> simp [phase2ToComplex]

theorem norm_phase2ToComplex (p : Phase2) : ‖phase2ToComplex p‖ = ‖p‖ := by
  have h1 : ‖phase2ToComplex p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [phase2ToComplex, sq]
  have h2 : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    simpa [sq] using norm_sq_coords p
  nlinarith [norm_nonneg (phase2ToComplex p), norm_nonneg p]

theorem continuous_phase2ToComplex : Continuous phase2ToComplex := by
  have h0 : Continuous fun p : Phase2 => p 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have h1 : Continuous fun p : Phase2 => p 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  have hc : Continuous (fun p : Phase2 => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  refine hc.congr fun p => ?_
  apply Complex.ext <;> simp [phase2ToComplex]

theorem continuous_complexToPhase2 : Continuous complexToPhase2 := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- Unit direction vector in `ℂ` from `p` to `x`. -/
noncomputable def unitDirC (p x : Phase2) : ℂ :=
  phase2ToComplex (x - p) / (‖x - p‖ : ℂ)

/-- Unit direction vector in `Phase2` from `p` to `x`. -/
noncomputable def unitDir (p x : Phase2) : Phase2 :=
  (‖x - p‖)⁻¹ • (x - p)

theorem phase2ToComplex_unitDir (p x : Phase2) :
    phase2ToComplex (unitDir p x) = unitDirC p x := by
  simp only [unitDir, unitDirC, phase2ToComplex_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem norm_unitDirC {p x : Phase2} (hne : x ≠ p) : ‖unitDirC p x‖ = 1 := by
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [unitDirC, norm_div, norm_phase2ToComplex, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_self hpos.ne']

theorem norm_unitDir {p x : Phase2} (hne : x ≠ p) : ‖unitDir p x‖ = 1 := by
  rw [← norm_phase2ToComplex, phase2ToComplex_unitDir]
  exact norm_unitDirC hne

theorem complexToPhase2_exp_angle (θ : ℝ) :
    ‖complexToPhase2 (Complex.exp ((θ : ℂ) * Complex.I))‖ = 1 := by
  rw [← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_exp_ofReal_mul_I]

/-- If two unit complex numbers are within distance `1`, their quotient lies in the right half-plane
`Re > 0`, hence in `Complex.slitPlane`. -/
theorem div_mem_slitPlane_of_norm_eq_one_of_dist_lt_one {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hdist : ‖u - v‖ < 1) :
    u / v ∈ Complex.slitPlane := by
  left
  have hv_sq : Complex.normSq v = 1 := by rw [← Complex.sq_norm, hv, one_pow]
  have hu_sq : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
  have hdiff_sq : Complex.normSq (u - v) < 1 := by
    rw [← Complex.sq_norm]
    have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
    nlinarith
  have hre : (u / v).re = u.re * v.re + u.im * v.im := by
    rw [Complex.div_re, hv_sq, div_one, div_one]
  have hexp : Complex.normSq (u - v) =
      Complex.normSq u + Complex.normSq v - 2 * (u.re * v.re + u.im * v.im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hre]
  linarith

/-! ## 2. Link 1: Rectangle Crossing Lemma (from `CRNT.Analysis.poincare_miranda`) -/

/-- **Rectangle Crossing Lemma**: inside any rectangle `[a, b] × [c, d]` (`a ≤ b`, `c ≤ d`),
any continuous curve `h : [0, 1] → [a, b] × [c, d]` joining the left wall (`x = a`) to the right
wall (`x = b`) intersects any continuous curve `v : [0, 1] → [a, b] × [c, d]` joining the bottom
wall (`y = c`) to the top wall (`y = d`). -/
theorem rectangle_crossing {a b c d : ℝ}
    {h v : ℝ → Phase2}
    (hh_cont : ContinuousOn h (Icc 0 1)) (hv_cont : ContinuousOn v (Icc 0 1))
    (hh_rect : ∀ s ∈ Icc (0 : ℝ) 1, h s 0 ∈ Icc a b ∧ h s 1 ∈ Icc c d)
    (hv_rect : ∀ t ∈ Icc (0 : ℝ) 1, v t 0 ∈ Icc a b ∧ v t 1 ∈ Icc c d)
    (hh0 : h 0 0 = a) (hh1 : h 1 0 = b)
    (hv0 : v 0 1 = c) (hv1 : v 1 1 = d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, h s = v t := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z =>
    ![h (z 0) 0 - v (z 1) 0, v (z 1) 1 - h (z 0) 1]
  have hmem_coord : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨hz.1 0, hz.2 0⟩, ⟨hz.1 1, hz.2 1⟩⟩
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i => ?_
    have h0c : ContinuousOn (fun z : Fin 2 → ℝ => z 0) (Icc 0 1) := (continuous_apply 0).continuousOn
    have h1c : ContinuousOn (fun z : Fin 2 → ℝ => z 1) (Icc 0 1) := (continuous_apply 1).continuousOn
    have hh0c : ContinuousOn (fun z : Fin 2 → ℝ => h (z 0) 0) (Icc 0 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp_continuousOn hh_cont).comp
        h0c (fun z hz => (hmem_coord z hz).1)
    have hh1c : ContinuousOn (fun z : Fin 2 → ℝ => h (z 0) 1) (Icc 0 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp_continuousOn hh_cont).comp
        h0c (fun z hz => (hmem_coord z hz).1)
    have hv0c : ContinuousOn (fun z : Fin 2 → ℝ => v (z 1) 0) (Icc 0 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp_continuousOn hv_cont).comp
        h1c (fun z hz => (hmem_coord z hz).2)
    have hv1c : ContinuousOn (fun z : Fin 2 → ℝ => v (z 1) 1) (Icc 0 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp_continuousOn hv_cont).comp
        h1c (fun z hz => (hmem_coord z hz).2)
    fin_cases i
    · exact hh0c.sub hv0c
    · exact hv1c.sub hh1c
  have hlo : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ i, z i = 0 → F z i ≤ 0 := by
    intro z hz i hi
    obtain ⟨hz0, hz1⟩ := hmem_coord z hz
    fin_cases i
    · have hi0 : z 0 = 0 := hi
      change h (z 0) 0 - v (z 1) 0 ≤ 0
      rw [hi0, hh0]
      linarith [(hv_rect (z 1) hz1).1.1]
    · have hi1 : z 1 = 0 := hi
      change v (z 1) 1 - h (z 0) 1 ≤ 0
      rw [hi1, hv0]
      linarith [(hh_rect (z 0) hz0).2.1]
  have hhi : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ i, z i = 1 → 0 ≤ F z i := by
    intro z hz i hi
    obtain ⟨hz0, hz1⟩ := hmem_coord z hz
    fin_cases i
    · have hi0 : z 0 = 1 := hi
      change 0 ≤ h (z 0) 0 - v (z 1) 0
      rw [hi0, hh1]
      linarith [(hv_rect (z 1) hz1).1.2]
    · have hi1 : z 1 = 1 := hi
      change 0 ≤ v (z 1) 1 - h (z 0) 1
      rw [hi1, hv1]
      linarith [(hh_rect (z 0) hz0).2.2]
  obtain ⟨z, hz_mem, hz_zero⟩ := CRNT.Analysis.poincare_miranda F hF_cont hlo hhi
  obtain ⟨hz0, hz1⟩ := hmem_coord z hz_mem
  refine ⟨z 0, hz0, z 1, hz1, ?_⟩
  have h0 : h (z 0) 0 - v (z 1) 0 = 0 := congrFun hz_zero 0
  have h1 : v (z 1) 1 - h (z 0) 1 = 0 := congrFun hz_zero 1
  ext i
  fin_cases i
  · show h (z 0) 0 = v (z 1) 0; linarith
  · show h (z 0) 1 = v (z 1) 1; linarith

/-! ## 3. Link 2: Continuous angle lifting for `S¹`-valued maps and homotopies -/

/-- **Single-step angle lift update**: if `u, v : X → ℂ` are continuous unit-circle maps on a
subset `K` with `‖u x - v x‖ < 1` everywhere on `K`, and `φ` lifts `v` continuously on `K`, then
`x ↦ φ x + arg (u x / v x)` lifts `u` continuously on `K`. -/
theorem continuousOn_angle_step {X : Type*} [TopologicalSpace X] {K : Set X}
    {u v : X → ℂ} {φ : X → ℝ}
    (hu_cont : ContinuousOn u K) (hv_cont : ContinuousOn v K) (hφ_cont : ContinuousOn φ K)
    (hu_norm : ∀ x ∈ K, ‖u x‖ = 1) (hv_norm : ∀ x ∈ K, ‖v x‖ = 1)
    (hclose : ∀ x ∈ K, ‖u x - v x‖ < 1)
    (hlift : ∀ x ∈ K, Complex.exp ((φ x : ℂ) * Complex.I) = v x) :
    let ψ : X → ℝ := fun x => φ x + Complex.arg (u x / v x)
    ContinuousOn ψ K ∧ ∀ x ∈ K, Complex.exp ((ψ x : ℂ) * Complex.I) = u x := by
  intro ψ
  have hv_ne : ∀ x ∈ K, v x ≠ 0 := fun x hx => by
    intro h0; have := hv_norm x hx; rw [h0, norm_zero] at this; norm_num at this
  have hdiv_cont : ContinuousOn (fun x => u x / v x) K := hu_cont.div hv_cont hv_ne
  have harg_cont : ContinuousOn (fun x => Complex.arg (u x / v x)) K := by
    intro x hx
    have hslit := div_mem_slitPlane_of_norm_eq_one_of_dist_lt_one
      (hu_norm x hx) (hv_norm x hx) (hclose x hx)
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => u y / v y)
      (Complex.continuousAt_arg hslit) (hdiv_cont x hx)
  refine ⟨hφ_cont.add harg_cont, fun x hx => ?_⟩
  have hnorm_div : ‖u x / v x‖ = 1 := by rw [norm_div, hu_norm x hx, hv_norm x hx, div_one]
  have hexp_arg : Complex.exp ((Complex.arg (u x / v x) : ℂ) * Complex.I) = u x / v x := by
    have h := Complex.norm_mul_exp_arg_mul_I (u x / v x)
    rw [hnorm_div, Complex.ofReal_one, one_mul] at h
    exact h
  dsimp only [ψ]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, hlift x hx, hexp_arg,
    mul_div_cancel₀ _ (hv_ne x hx)]

/-- **Homotopy lifting of continuous angles**: if `H : X × ℝ → ℂ` is continuous on compact
`K × [0, 1]` with `‖H (x, t)‖ = 1`, and `H (·, 0)` has a continuous real angle lift `φ₀` on `K`,
then `H (·, 1)` also has a continuous real angle lift `φ₁` on `K`. -/
theorem exists_continuousOn_angle_of_homotopy {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {H : X → ℝ → ℂ}
    (hH_cont : ContinuousOn (fun p : X × ℝ => H p.1 p.2) (K ×ˢ Icc (0 : ℝ) 1))
    (hH_norm : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖H x t‖ = 1)
    {φ₀ : X → ℝ} (hφ₀_cont : ContinuousOn φ₀ K)
    (hφ₀_lift : ∀ x ∈ K, Complex.exp ((φ₀ x : ℂ) * Complex.I) = H x 0) :
    ∃ φ₁ : X → ℝ, ContinuousOn φ₁ K ∧ ∀ x ∈ K, Complex.exp ((φ₁ x : ℂ) * Complex.I) = H x 1 := by
  have hcomp : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : X × ℝ => H p.1 p.2) (K ×ˢ Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [div_pos one_pos hδ_pos]
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Induct on `k ≤ N` to lift `H (·, k / N)`.
  have hind : ∀ k : ℕ, k ≤ N → ∃ φ : X → ℝ, ContinuousOn φ K ∧
      ∀ x ∈ K, Complex.exp ((φ x : ℂ) * Complex.I) = H x ((k : ℝ) / (N : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨φ₀, hφ₀_cont, fun x hx => ?_⟩
      simpa using hφ₀_lift x hx
    | succ k ih =>
      intro hkN
      obtain ⟨φ, hφ_cont, hφ_lift⟩ := ih (Nat.le_of_succ_le hkN)
      let t₀ : ℝ := (k : ℝ) / (N : ℝ)
      let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast Nat.le_of_succ_le hkN)⟩
      have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast hkN)⟩
      have hcont_t : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => H x t) K := fun t ht =>
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ht⟩)
      have hclose : ∀ x ∈ K, ‖H x t₁ - H x t₀‖ < 1 := by
        intro x hx
        have hd : dist (x, t₁) (x, t₀) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hsub : t₁ - t₀ = 1 / (N : ℝ) := by
            dsimp only [t₁, t₀]; push_cast; ring
          rw [hsub, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hNpos))]
          exact hstep_lt
        have hres := hδ (x, t₁) ⟨hx, ht₁⟩ (x, t₀) ⟨hx, ht₀⟩ hd
        rwa [dist_eq_norm] at hres
      obtain ⟨hψ_cont, hψ_lift⟩ := continuousOn_angle_step
        (hcont_t t₁ ht₁) (hcont_t t₀ ht₀) hφ_cont
        (fun x hx => hH_norm x hx t₁ ht₁) (fun x hx => hH_norm x hx t₀ ht₀)
        hclose hφ_lift
      exact ⟨_, hψ_cont, hψ_lift⟩
  obtain ⟨φ, hφ_cont, hφ_lift⟩ := hind N le_rfl
  refine ⟨φ, hφ_cont, fun x hx => ?_⟩
  have h1 : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  simpa [h1] using hφ_lift x hx

/-- **Angle lifting along a single interval `[0, 1]`**: any continuous map `u : [0, 1] → S¹ ⊂ ℂ`
admits a continuous real angle lift `φ : [0, 1] → ℝ`. -/
theorem exists_continuousOn_angle_Icc {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((φ t : ℂ) * Complex.I) = u t := by
  -- Use `exists_continuousOn_angle_of_homotopy` with `K = Icc 0 1` and `H s t = u (s * t)`!
  let H : ℝ → ℝ → ℂ := fun s t => u (s * t)
  have hmul_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t ht => ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hu_cont.comp (continuous_fst.mul continuous_snd).continuousOn fun ⟨s, t⟩ ⟨hs, ht⟩ =>
      hmul_mem s hs t ht
  have hH_norm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖H s t‖ = 1 :=
    fun s hs t ht => hu_norm (s * t) (hmul_mem s hs t ht)
  have h0_lift : Complex.exp ((Complex.arg (u 0) : ℂ) * Complex.I) = u 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (u 0)
    rw [hu_norm 0 ⟨le_rfl, zero_le_one⟩, Complex.ofReal_one, one_mul] at h
    exact h
  obtain ⟨φ, hφ_cont, hφ_lift⟩ := exists_continuousOn_angle_of_homotopy isCompact_Icc hH_cont hH_norm
    (φ₀ := fun _ => Complex.arg (u 0)) continuousOn_const
    (fun s _ => by simpa [H] using h0_lift)
  exact ⟨φ, hφ_cont, fun t ht => by simpa [H] using hφ_lift t ht⟩

/-- Helper: `y ↦ unitDirC (f₂ y) (f₁ y)` is continuous on `S` whenever `f₁, f₂` are continuous on `S`
and never coincide there. -/
theorem continuousOn_unitDirC_comp {X : Type*} [TopologicalSpace X] {S : Set X}
    {f₁ f₂ : X → Phase2} (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S)
    (hne : ∀ q ∈ S, f₁ q ≠ f₂ q) :
    ContinuousOn (fun q => unitDirC (f₂ q) (f₁ q)) S := by
  have hdiff : ContinuousOn (fun q => f₁ q - f₂ q) S := hf₁.sub hf₂
  have hnum : ContinuousOn (fun q => phase2ToComplex (f₁ q - f₂ q)) S :=
    continuous_phase2ToComplex.comp_continuousOn hdiff
  have hden : ContinuousOn (fun q => (‖f₁ q - f₂ q‖ : ℂ)) S :=
    (Complex.continuous_ofReal.comp continuous_norm).comp_continuousOn hdiff
  exact hnum.div hden fun q hq =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne q hq)))

/-- **Angle lifting from an escape path**: if `K ⊂ Phase2` is compact and `γ : [0, 1] → Phase2 \ K`
connects `p = γ 0` to `z = γ 1` outside a ball containing `K` (`∀ x ∈ K, ‖x‖ < z 0`), then
`unitDirC p` has a continuous real angle lift on `K`. -/
theorem exists_continuousOn_angle_of_escape_path {K : Set Phase2} (hK : IsCompact K)
    {p : Phase2} {γ : ℝ → Phase2}
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hγ_avoid : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K)
    (hγ0 : γ 0 = p)
    (hγ1_far : ∀ x ∈ K, x 0 < (γ 1) 0) :
    ∃ φ : Phase2 → ℝ, ContinuousOn φ K ∧
      ∀ x ∈ K, Complex.exp ((φ x : ℂ) * Complex.I) = unitDirC p x := by
  let H : Phase2 → ℝ → ℂ := fun x t => unitDirC (γ (1 - t)) x
  have h1sub : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hne : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x ≠ γ (1 - t) := fun x hx t ht heq =>
    hγ_avoid (1 - t) (h1sub t ht) (heq ▸ hx)
  have hH_cont : ContinuousOn (fun q : Phase2 × ℝ => H q.1 q.2) (K ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_unitDirC_comp continuous_fst.continuousOn
      (hγ_cont.comp (continuous_const.sub continuous_snd).continuousOn (fun q hq => h1sub q.2 hq.2))
      (fun q hq => hne q.1 hq.1 q.2 hq.2)
  have hH_norm : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖H x t‖ = 1 :=
    fun x hx t ht => norm_unitDirC (hne x hx t ht)
  let φ₀ : Phase2 → ℝ := fun x => Real.pi + Complex.arg (-unitDirC (γ 1) x)
  have hneg_slit : ∀ x ∈ K, -unitDirC (γ 1) x ∈ Complex.slitPlane := by
    intro x hx
    left
    have hpos : 0 < ‖x - γ 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      have := hne x hx 0 ⟨le_rfl, zero_le_one⟩; simpa using this))
    have hre : (-unitDirC (γ 1) x).re = ((γ 1) 0 - x 0) / ‖x - γ 1‖ := by
      rw [unitDirC, Complex.neg_re, Complex.div_ofReal_re]
      simp only [phase2ToComplex, PiLp.sub_apply]
      ring
    rw [hre]
    exact div_pos (sub_pos.mpr (hγ1_far x hx)) hpos
  have hH0_cont : ContinuousOn (fun x => unitDirC (γ 1) x) K :=
    continuousOn_unitDirC_comp continuousOn_id continuousOn_const (fun x hx => by
      have := hne x hx 0 ⟨le_rfl, zero_le_one⟩; simpa using this)
  have hφ₀_cont : ContinuousOn φ₀ K := by
    refine continuousOn_const.add fun x hx => ?_
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => -unitDirC (γ 1) y)
      (Complex.continuousAt_arg (hneg_slit x hx)) (hH0_cont.neg x hx)
  have hφ₀_lift : ∀ x ∈ K, Complex.exp ((φ₀ x : ℂ) * Complex.I) = H x 0 := by
    intro x hx
    have hH0 : H x 0 = unitDirC (γ 1) x := by simp [H]
    rw [hH0]
    dsimp only [φ₀]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have hnorm : ‖-unitDirC (γ 1) x‖ = 1 := by
      rw [norm_neg, ← hH0]; exact hH_norm x hx 0 ⟨le_rfl, zero_le_one⟩
    have h := Complex.norm_mul_exp_arg_mul_I (-unitDirC (γ 1) x)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    rw [h]; ring
  obtain ⟨φ₁, hφ₁_cont, hφ₁_lift⟩ :=
    exists_continuousOn_angle_of_homotopy hK hH_cont hH_norm hφ₀_cont hφ₀_lift
  refine ⟨φ₁, hφ₁_cont, fun x hx => ?_⟩
  have := hφ₁_lift x hx
  simpa [H, sub_self, hγ0] using this

/-! ## 4. Link 3: Brouwer–Tietze no-angle-extension, Janiszewski's theorem, and arc non-separation -/

/-- Tietze extension of any continuous real function on a compact subset of `Phase2`. -/
theorem exists_continuous_extension_of_isCompact {K : Set Phase2} (hK : IsCompact K)
    {φ : Phase2 → ℝ} (hφ : ContinuousOn φ K) :
    ∃ Φ : Phase2 → ℝ, Continuous Φ ∧ ∀ x ∈ K, Φ x = φ x := by
  by_cases hKne : K.Nonempty
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hφ
    let B : ℝ := max M 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    let f_bc : BoundedContinuousFunction K ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => φ x.1, continuousOn_iff_continuous_domRestrict.mp hφ⟩ (2 * B)
        (fun x y => by
          have hx : |φ x.1| ≤ B := (hM x.1 x.2).trans (le_max_left _ _)
          have hy : |φ y.1| ≤ B := (hM y.1 y.2).trans (le_max_left _ _)
          rw [Real.dist_eq]
          calc |φ x.1 - φ y.1| ≤ |φ x.1| + |φ y.1| := abs_sub _ _
            _ ≤ B + B := add_le_add hx hy
            _ = 2 * B := by ring)
    have hmemIcc : ∀ x : K, f_bc x ∈ Icc (-B) B := fun x =>
      abs_le.mp ((hM x.1 x.2).trans (le_max_left _ _))
    obtain ⟨g, _, hg_ext⟩ := BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
      f_bc hmemIcc (by linarith) hK.isClosed.isClosedEmbedding_subtypeVal
    exact ⟨g, g.continuous, fun x hx => congrFun hg_ext ⟨x, hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨fun _ => 0, continuous_const, fun x hx => by rw [hKne] at hx; exact hx.elim⟩

/-- No continuous unit-vector field on `closedBall p R` (`R > 0`) agrees with the outward radial
unit vector `unitDir p` on the boundary sphere `‖x - p‖ = R` (immediate consequence of 2D Brouwer). -/
theorem no_continuous_unit_field_extending_radial {p : Phase2} {R : ℝ} (hR_pos : 0 < R)
    {g : Phase2 → Phase2} (hg_cont : Continuous g) (hg_norm : ∀ x, ‖g x‖ = 1)
    (hg_bdy : ∀ x, ‖x - p‖ = R → g x = unitDir p x) : False := by
  let h : Phase2 → Phase2 := fun x => p - R • g x
  have hh_cont : ContinuousOn h (closedBall p R) :=
    (continuous_const.sub (hg_cont.const_smul R)).continuousOn
  have hh_maps : MapsTo h (closedBall p R) (closedBall p R) := fun x _ => by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : h x - p = -(R • g x) := by simp [h]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le, hg_norm x, mul_one]
  obtain ⟨z, _, hz_fix⟩ := CRNT.Analysis.brouwer_compact_convex
    ⟨p, mem_closedBall_self hR_pos.le⟩ (convex_closedBall p R) (isCompact_closedBall p R)
    h hh_cont hh_maps
  have hz_dist : ‖z - p‖ = R := by
    calc ‖z - p‖ = ‖h z - p‖ := by rw [hz_fix]
      _ = ‖-(R • g z)‖ := by congr 1; simp [h]
      _ = R := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le, hg_norm z, mul_one]
  have hgz : g z = unitDir p z := hg_bdy z hz_dist
  have hcontra : z - p = -(z - p) := by
    calc z - p = h z - p := by rw [hz_fix]
      _ = -(R • unitDir p z) := by simp [h, hgz]
      _ = -(R • ((‖z - p‖)⁻¹ • (z - p))) := rfl
      _ = -((R * (‖z - p‖)⁻¹) • (z - p)) := by rw [smul_smul]
      _ = -(z - p) := by rw [hz_dist, mul_inv_cancel₀ hR_pos.ne', one_smul]
  have hz_eq_p : z = p := by
    have h2 : (2 : ℝ) • (z - p) = 0 := by
      rw [two_smul]
      calc (z - p) + (z - p) = -(z - p) + (z - p) := by rw [← hcontra]
        _ = 0 := neg_add_cancel _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  rw [hz_eq_p, sub_self, norm_zero] at hz_dist
  linarith

/-- **Brouwer–Tietze barrier**: if `U ⊂ Phase2` is nonempty, open, and bounded with `p ∈ U`,
and `K ⊂ Phase2` is compact with `frontier U ⊆ K` and `p ∉ K`, then `unitDirC p` has NO
continuous real angle lift on `K`. -/
theorem no_continuousOn_angle_on_boundary_of_bounded_open
    {U K : Set Phase2} {p : Phase2}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hpU : p ∈ U)
    (hK_comp : IsCompact K) (hfront : frontier U ⊆ K) (_hpK : p ∉ K)
    {φ : Phase2 → ℝ} (hφ_cont : ContinuousOn φ K)
    (hφ_lift : ∀ x ∈ K, Complex.exp ((φ x : ℂ) * Complex.I) = unitDirC p x) :
    False := by
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := exists_continuous_extension_of_isCompact hK_comp hφ_cont
  -- Define `g : Phase2 → Phase2` by `e^{i Φ(x)}` on `U` and `unitDir p x` on `Uᶜ`.
  open Classical in
  let g : Phase2 → Phase2 := fun x =>
    if x ∈ U then complexToPhase2 (Complex.exp ((Φ x : ℂ) * Complex.I)) else unitDir p x
  have hg_on_closure : ContinuousOn g (closure U) := by
    have hcont_exp : Continuous (fun x => complexToPhase2 (Complex.exp ((Φ x : ℂ) * Complex.I))) :=
      continuous_complexToPhase2.comp
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hΦ_cont).mul continuous_const))
    refine hcont_exp.continuousOn.congr fun x hx => ?_
    by_cases hxU : x ∈ U
    · simp [g, hxU]
    · simp only [g, ite_eq_right hxU]
      have hxf : x ∈ frontier U := by rw [hU_open.frontier_eq]; exact ⟨hx, hxU⟩
      have hxK : x ∈ K := hfront hxf
      rw [hΦ_eq x hxK, hφ_lift x hxK, ← phase2ToComplex_unitDir, complexToPhase2_phase2ToComplex]
  have hg_on_compl : ContinuousOn g Uᶜ := by
    have hcont_unit : ContinuousOn (unitDir p) Uᶜ := by
      have hsub : ContinuousOn (fun x : Phase2 => x - p) Uᶜ :=
        continuousOn_id.sub continuousOn_const
      have hne : ∀ x ∈ Uᶜ, ‖x - p‖ ≠ 0 := fun x hx h0 =>
        hx (by rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]; exact hpU)
      exact (hsub.norm.inv₀ hne).smul hsub
    exact hcont_unit.congr fun x hx => ite_eq_right hx
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set Phase2) = closure U ∪ Uᶜ := by
      ext x; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      by_cases hx : x ∈ U
      · exact Or.inl (subset_closure hx)
      · exact Or.inr hx
    rw [huniv]
    exact hg_on_closure.union_of_isClosed hg_on_compl isClosed_closure hU_open.isClosed_compl
  have hg_norm : ∀ x : Phase2, ‖g x‖ = 1 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [g, ite_eq_left hx]
      exact complexToPhase2_exp_angle (Φ x)
    · simp only [g, ite_eq_right hx]
      exact norm_unitDir (fun h => hx (h ▸ hpU))
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall p
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hU_sub : U ⊆ ball p R := fun x hx => by
    have h1 : dist x p ≤ R₀ := hR₀ hx
    rw [mem_ball]
    have : R₀ ≤ max R₀ 0 := le_max_left _ _
    linarith
  exact no_continuous_unit_field_extending_radial hR_pos hg_cont hg_norm fun x hx => by
    have hxnot : x ∉ U := fun hxU => by
      have hlt : dist x p < R := hU_sub hxU
      rw [dist_eq_norm, hx] at hlt
      exact lt_irrefl R hlt
    exact ite_eq_right hxnot

/-- Helper: the exterior of a closed ball `closedBall 0 R` in `Phase2` is path-connected
(hence connected) and unbounded. -/
theorem isConnected_compl_closedBall (R : ℝ) :
    IsConnected (closedBall (0 : Phase2) R)ᶜ := by
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  have hR_lt : R < R' := lt_of_le_of_lt (le_max_left R 0) (by dsimp only [R']; linarith)
  have hbase_mem : complexToPhase2 (R' : ℂ) ∈ (closedBall (0 : Phase2) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    rw [← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_real,
      Real.norm_of_nonneg hR'_pos.le]
    exact hR_lt
  refine IsPathConnected.isConnected ⟨complexToPhase2 (R' : ℂ), hbase_mem, fun x hx => ?_⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  -- Handle `R < 0` directly: then `(closedBall 0 R)ᶜ = Set.univ`, joined by a straight segment!
  by_cases hRneg : R < 0
  · refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) • complexToPhase2 (R' : ℂ) + (t : ℝ) • x
      continuous_toFun := by continuity
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact lt_of_lt_of_le hRneg (norm_nonneg _)
  have hRnn : 0 ≤ R := not_lt.mp hRneg
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hRnn hx
  -- Move along circle of radius `max ‖x‖ R'` from `(R', 0)` to `x`, then radially to `x`.
  let ρ : ℝ := max ‖x‖ R'
  have hρ_gt : R < ρ := lt_of_lt_of_le hR_lt (le_max_right _ _)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hR'_pos (le_max_right _ _)
  let θ : ℝ := Complex.arg (phase2ToComplex x)
  have hjoined_rad1 : JoinedIn (closedBall (0 : Phase2) R)ᶜ
      (complexToPhase2 (R' : ℂ)) (complexToPhase2 (ρ : ℂ)) := by
    refine ⟨{
      toFun := fun t => complexToPhase2 (((1 - (t : ℝ)) * R' + (t : ℝ) * ρ : ℝ) : ℂ)
      continuous_toFun := by
        refine continuous_complexToPhase2.comp (Complex.continuous_ofReal.comp ?_)
        continuity
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    show complexToPhase2 (((1 - (t : ℝ)) * R' + (t : ℝ) * ρ : ℝ) : ℂ) ∈ (closedBall (0 : Phase2) R)ᶜ
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      ← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_real]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hval : R' ≤ (1 - (t : ℝ)) * R' + (t : ℝ) * ρ := by
      have : R' ≤ ρ := le_max_right _ _
      nlinarith
    rw [Real.norm_of_nonneg (le_trans hR'_pos.le hval)]
    exact lt_of_lt_of_le hR_lt hval
  have hjoined_arc : JoinedIn (closedBall (0 : Phase2) R)ᶜ
      (complexToPhase2 (ρ : ℂ)) (complexToPhase2 ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    refine ⟨{
      toFun := fun t => complexToPhase2 ((ρ : ℂ) * Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I))
      continuous_toFun := by
        refine continuous_complexToPhase2.comp (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_subtype_val.mul continuous_const)).mul continuous_const)))
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    show complexToPhase2 ((ρ : ℂ) * Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I)) ∈
      (closedBall (0 : Phase2) R)ᶜ
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      ← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ_gt
  have hjoined_rad2 : JoinedIn (closedBall (0 : Phase2) R)ᶜ
      (complexToPhase2 ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x := by
    have hx_eq : complexToPhase2 ((‖x‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = x := by
      have h := Complex.norm_mul_exp_arg_mul_I (phase2ToComplex x)
      rw [norm_phase2ToComplex] at h
      dsimp only [θ]
      rw [h, complexToPhase2_phase2ToComplex]
    refine ⟨{
      toFun := fun t => complexToPhase2
        ((((1 - (t : ℝ)) * ρ + (t : ℝ) * ‖x‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      continuous_toFun := by
        refine continuous_complexToPhase2.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
        continuity
      source' := by simp
      target' := by simpa using hx_eq }, fun t => ?_⟩
    show complexToPhase2
      ((((1 - (t : ℝ)) * ρ + (t : ℝ) * ‖x‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈
      (closedBall (0 : Phase2) R)ᶜ
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      ← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, norm_mul,
      Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hlo : ‖x‖ ≤ (1 - (t : ℝ)) * ρ + (t : ℝ) * ‖x‖ := by
      have : ‖x‖ ≤ ρ := le_max_left _ _
      nlinarith
    rw [Real.norm_of_nonneg (le_trans hx_pos.le hlo)]
    exact lt_of_lt_of_le hx hlo
  exact (hjoined_rad1.trans hjoined_arc).trans hjoined_rad2

/-- Every compact set `K ⊂ Phase2` has a unique unbounded connected component in `Kᶜ`, namely
the component containing `(closedBall 0 R)ᶜ` for any `R` with `K ⊆ closedBall 0 R`. -/
theorem exists_unique_unbounded_component {K : Set Phase2} (hK : IsCompact K) :
    ∃ U : Set Phase2, IsOpen U ∧ IsConnected U ∧ ¬ Bornology.IsBounded U ∧
      Disjoint U K ∧ (∀ V : Set Phase2, IsConnected V → Disjoint V K → ¬ Bornology.IsBounded V → V ⊆ U) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Phase2)
  have hR_nn : 0 ≤ max R 0 := le_max_right _ _
  let R' : ℝ := max R 0 + 1
  have hK_sub : K ⊆ closedBall (0 : Phase2) R' :=
    hR.trans (closedBall_subset_closedBall (by dsimp only [R']; linarith [le_max_left R 0]))
  have hcompl_sub : (closedBall (0 : Phase2) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hK_sub
  have hex_conn : IsConnected (closedBall (0 : Phase2) R')ᶜ := isConnected_compl_closedBall R'
  obtain ⟨z₀, hz₀⟩ := hex_conn.nonempty
  let U : Set Phase2 := connectedComponentIn Kᶜ z₀
  have hU_open : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr (hcompl_sub hz₀)
  have hex_sub_U : (closedBall (0 : Phase2) R')ᶜ ⊆ U :=
    hex_conn.isPreconnected.subset_connectedComponentIn hz₀ hcompl_sub
  have hU_unbdd : ¬ Bornology.IsBounded U := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : Phase2)
    let big : ℝ := max (max M R') 0 + 1
    have hbig_pos : 0 < big := by positivity
    let w : Phase2 := complexToPhase2 (big : ℂ)
    have hw_norm : ‖w‖ = big := by
      rw [← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_real,
        Real.norm_of_nonneg hbig_pos.le]
    have hw_ext : w ∈ (closedBall (0 : Phase2) R')ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, hw_norm, not_le]
      have : R' ≤ max (max M R') 0 := le_trans (le_max_right M R') (le_max_left _ _)
      linarith
    have hw_M : dist w 0 ≤ M := hM (hex_sub_U hw_ext)
    rw [dist_zero_right, hw_norm] at hw_M
    have : M ≤ max (max M R') 0 := le_trans (le_max_left M R') (le_max_left _ _)
    linarith
  have hU_disj : Disjoint U K :=
    disjoint_compl_left.mono_left (connectedComponentIn_subset Kᶜ z₀)
  refine ⟨U, hU_open, hU_conn, hU_unbdd, hU_disj, fun V hV_conn hV_disj hV_unbdd => ?_⟩
  have hV_sub_compl : V ⊆ Kᶜ := fun x hx hxK => Set.disjoint_left.mp hV_disj hx hxK
  have hmeet : (V ∩ (closedBall (0 : Phase2) R')ᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hV_unbdd
    refine (isBounded_closedBall (x := (0 : Phase2)) (r := R')).subset fun x hx => ?_
    by_contra hnot
    have : x ∈ V ∩ (closedBall (0 : Phase2) R')ᶜ := ⟨hx, hnot⟩
    rw [hempty] at this
    exact this
  obtain ⟨w, hwV, hw_ext⟩ := hmeet
  have hUw : U = connectedComponentIn Kᶜ w :=
    connectedComponentIn_eq (hex_sub_U hw_ext)
  rw [hUw]
  exact hV_conn.isPreconnected.subset_connectedComponentIn hwV hV_sub_compl

/-- A connected component `U = connectedComponentIn Kᶜ p` of the complement of a closed set `K`
satisfies `frontier U ⊆ K`. -/
theorem frontier_connectedComponentIn_compl_subset {K : Set Phase2} (hK : IsClosed K) {p : Phase2} :
    frontier (connectedComponentIn Kᶜ p) ⊆ K := by
  intro x hx
  have hopen : IsOpen (connectedComponentIn Kᶜ p) := hK.isOpen_compl.connectedComponentIn
  rw [hopen.frontier_eq] at hx
  by_contra hxK
  -- `connectedComponentIn Kᶜ p` is closed in `Kᶜ`, so `closure U ∩ Kᶜ = U`.
  have hcl_in : IsClosed ((↑) ⁻¹' connectedComponentIn Kᶜ p : Set (↥Kᶜ)) := by
    by_cases hp : p ∈ Kᶜ
    · have h1 : ((↑) ⁻¹' connectedComponentIn Kᶜ p : Set (↥Kᶜ)) =
          connectedComponent ⟨p, hp⟩ := by
        ext ⟨y, hy⟩
        simp [connectedComponentIn_eq_image, hp]
      rw [h1]
      exact isClosed_connectedComponent
    · have h1 : connectedComponentIn Kᶜ p = ∅ := connectedComponentIn_eq_empty hp
      simp [h1]
  have hmem : (⟨x, hxK⟩ : ↥Kᶜ) ∈ closure ((↑) ⁻¹' connectedComponentIn Kᶜ p : Set (↥Kᶜ)) := by
    rw [_root_.mem_closure_iff]
    intro o ho hx_o
    rw [isOpen_induced_iff] at ho
    obtain ⟨V, hV_open, rfl⟩ := ho
    obtain ⟨y, hyV, hyU⟩ := _root_.mem_closure_iff.mp hx.1 V hV_open hx_o
    have hyKc : y ∈ Kᶜ := connectedComponentIn_subset Kᶜ p hyU
    exact ⟨⟨y, hyKc⟩, hyV, hyU⟩
  rw [hcl_in.closure_eq] at hmem
  exact hx.2 hmem

/-- **Janiszewski's Theorem (unbounded form)**: if `K₁, K₂ ⊂ Phase2` are compact with
`IsPreconnected (K₁ ∩ K₂)`, and `p ∉ K₁ ∪ K₂` lies in the unbounded connected component of
`K₁ᶜ` AND in the unbounded connected component of `K₂ᶜ`, then `p` lies in the unbounded connected
component of `(K₁ ∪ K₂)ᶜ` (i.e. `connectedComponentIn (K₁ ∪ K₂)ᶜ p` is unbounded). -/
theorem janiszewski_unbounded {K₁ K₂ : Set Phase2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hinter : IsPreconnected (K₁ ∩ K₂)) {p : Phase2} (hp : p ∉ K₁ ∪ K₂)
    (h1 : ¬ Bornology.IsBounded (connectedComponentIn K₁ᶜ p))
    (h2 : ¬ Bornology.IsBounded (connectedComponentIn K₂ᶜ p)) :
    ¬ Bornology.IsBounded (connectedComponentIn (K₁ ∪ K₂)ᶜ p) := by
  intro hbdd
  have hK₁₂ : IsCompact (K₁ ∪ K₂) := hK₁.union hK₂
  let U : Set Phase2 := connectedComponentIn (K₁ ∪ K₂)ᶜ p
  have hU_open : IsOpen U := hK₁₂.isClosed.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have hU_front : frontier U ⊆ K₁ ∪ K₂ := frontier_connectedComponentIn_compl_subset hK₁₂.isClosed
  -- Choose `R > 0` large enough that `K₁ ∪ K₂ ⊆ ball 0 R`, and set `z_far = (R + 1, 0)`.
  obtain ⟨R₀, hR₀⟩ := hK₁₂.isBounded.subset_closedBall (0 : Phase2)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  let z_far : Phase2 := complexToPhase2 ((R + 1 : ℝ) : ℂ)
  have hz_far_coord : ∀ x ∈ K₁ ∪ K₂, x 0 < z_far 0 := by
    intro x hx
    have hnorm : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hx
    have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h1' : x 0 ≤ R₀ := le_trans (le_abs_self _) (hx0.trans hnorm)
    have hz0 : z_far 0 = R + 1 := by simp [z_far, complexToPhase2]
    rw [hz0]
    have : R₀ ≤ max R₀ 0 := le_max_left _ _
    linarith
  -- Helper: get continuous angle lift on `K` when `connectedComponentIn Kᶜ p` is unbounded.
  have hget_angle : ∀ K : Set Phase2, IsCompact K → K ⊆ K₁ ∪ K₂ → p ∉ K →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p) →
      ∃ φ : Phase2 → ℝ, ContinuousOn φ K ∧
        ∀ x ∈ K, Complex.exp ((φ x : ℂ) * Complex.I) = unitDirC p x := by
    intro K hK hKsub hpK hKunbdd
    obtain ⟨U_unb, hU_unb_open, hU_unb_conn, _, hU_unb_disj, hU_unb_max⟩ :=
      exists_unique_unbounded_component hK
    have hcomp_conn : IsConnected (connectedComponentIn Kᶜ p) :=
      isConnected_connectedComponentIn_iff.mpr hpK
    have hcomp_disj : Disjoint (connectedComponentIn Kᶜ p) K :=
      disjoint_compl_left.mono_left (connectedComponentIn_subset Kᶜ p)
    have hp_in_unb : p ∈ U_unb :=
      hU_unb_max _ hcomp_conn hcomp_disj hKunbdd (mem_connectedComponentIn hpK)
    have hz_in_unb : z_far ∈ U_unb := by
      have hsub_compl : (closedBall (0 : Phase2) R)ᶜ ⊆ Kᶜ := by
        intro x hx hxK
        have h1' : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ (hKsub hxK)
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
        have : R₀ ≤ max R₀ 0 := le_max_left _ _
        linarith
      have hext_disj : Disjoint (closedBall (0 : Phase2) R)ᶜ K :=
        Set.disjoint_left.mpr fun x hx hxK => hsub_compl hx hxK
      have hext_unbdd : ¬ Bornology.IsBounded (closedBall (0 : Phase2) R)ᶜ := by
        intro hb
        obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Phase2)
        let w : Phase2 := complexToPhase2 (((max M R) + 1 : ℝ) : ℂ)
        have hpos : 0 < max M R + 1 := by linarith [le_max_right M R, hR_pos]
        have hwn : ‖w‖ = max M R + 1 := by
          rw [← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_real,
            Real.norm_of_nonneg hpos.le]
        have hw1 : w ∈ (closedBall (0 : Phase2) R)ᶜ := by
          rw [mem_compl_iff, mem_closedBall, dist_zero_right, hwn, not_le]
          linarith [le_max_right M R]
        have hw2 : ‖w‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hM hw1
        rw [hwn] at hw2
        linarith [le_max_left M R]
      have hz_mem : z_far ∈ (closedBall (0 : Phase2) R)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        have hwn : ‖z_far‖ = R + 1 := by
          rw [← norm_phase2ToComplex, phase2ToComplex_complexToPhase2, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        rw [hwn]; linarith
      exact hU_unb_max _ (isConnected_compl_closedBall R) hext_disj hext_unbdd hz_mem
    have hpath_conn : IsPathConnected U_unb := hU_unb_open.isConnected_iff_isPathConnected.mp hU_unb_conn
    obtain ⟨γ, hγ_mem⟩ := hpath_conn.joinedIn p hp_in_unb z_far hz_in_unb
    refine exists_continuousOn_angle_of_escape_path hK (γ := fun t => γ (Set.projIcc 0 1 zero_le_one t))
      (γ.continuous.comp continuous_projIcc).continuousOn
      (fun t _ => Set.disjoint_left.mp hU_unb_disj (hγ_mem (Set.projIcc 0 1 zero_le_one t)))
      (by
        have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp [Set.projIcc])
        rw [h0, γ.source])
      (fun x hx => by
        have h1' : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp [Set.projIcc])
        rw [h1', γ.target]
        exact hz_far_coord x (hKsub hx))
  obtain ⟨φ₁, hφ₁_cont, hφ₁_lift⟩ := hget_angle K₁ hK₁ subset_union_left (fun h => hp (Or.inl h)) h1
  obtain ⟨φ₂, hφ₂_cont, hφ₂_lift⟩ := hget_angle K₂ hK₂ subset_union_right (fun h => hp (Or.inr h)) h2
  -- On `K₁ ∩ K₂` (which is preconnected), `(φ₁ - φ₂) / (2π)` is continuous and integer-valued, hence constant!
  have hshift : ∃ k : ℤ, ∀ x ∈ K₁ ∩ K₂, φ₁ x = φ₂ x + (k : ℝ) * (2 * Real.pi) := by
    by_cases hne : (K₁ ∩ K₂).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hexp_eq : Complex.exp ((φ₁ x₀ : ℂ) * Complex.I) = Complex.exp ((φ₂ x₀ : ℂ) * Complex.I) := by
        rw [hφ₁_lift x₀ hx₀.1, hφ₂_lift x₀ hx₀.2]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      refine ⟨k, fun x hx => ?_⟩
      -- Show `S_k := {y ∈ K₁ ∩ K₂ | φ₁ y = φ₂ y + k * 2π}` is clopen in `K₁ ∩ K₂`!
      let d : Phase2 → ℝ := fun y => (φ₁ y - φ₂ y) / (2 * Real.pi)
      have hd_cont : ContinuousOn d (K₁ ∩ K₂) :=
        ((hφ₁_cont.mono inter_subset_left).sub (hφ₂_cont.mono inter_subset_right)).div_const _
      have hd_int : ∀ y ∈ K₁ ∩ K₂, ∃ m : ℤ, d y = (m : ℝ) := by
        intro y hy
        have heq : Complex.exp ((φ₁ y : ℂ) * Complex.I) = Complex.exp ((φ₂ y : ℂ) * Complex.I) := by
          rw [hφ₁_lift y hy.1, hφ₂_lift y hy.2]
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
        refine ⟨m, ?_⟩
        have hre : φ₁ y = φ₂ y + m * (2 * Real.pi) := by
          have := congrArg Complex.im hm
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im,
            Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
            zero_mul, Complex.mul_re, sub_zero] at this
          linarith
        dsimp only [d]
        rw [hre, add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]
      have hd_x₀ : d x₀ = (k : ℝ) := by
        have hre : φ₁ x₀ = φ₂ x₀ + k * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im,
            Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
            zero_mul, Complex.mul_re, sub_zero] at this
          linarith
        dsimp only [d]
        rw [hre, add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]
      -- Use connectedness of `d '' (K₁ ∩ K₂)` in `ℝ`: it lies in `ℤ`, so it cannot contain two distinct integers!
      have himg_pre : IsPreconnected (d '' (K₁ ∩ K₂)) := hinter.image d hd_cont
      have hdx : d x = (k : ℝ) := by
        by_contra hne_k
        obtain ⟨m, hm⟩ := hd_int x hx
        have hmk : m ≠ k := fun h => hne_k (by rw [hm, h])
        -- Midpoint `(m + k) / 2` or `(min m k) + 1/2` is not an integer, contradicting IVT on preconnected set!
        let mid : ℝ := (min (m : ℝ) (k : ℝ)) + 1 / 2
        have hmid_mem : mid ∈ d '' (K₁ ∩ K₂) := by
          have hsub := himg_pre.ordConnected
          rcases lt_or_gt_of_ne hmk with hlt | hgt
          · have hlt' : (m : ℝ) < (k : ℝ) := Int.cast_lt.mpr hlt
            have hle1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            have hmid_eq : mid = (m : ℝ) + 1 / 2 := by simp [mid, min_eq_left hlt'.le]
            exact hsub.out ⟨x, hx, hm⟩ ⟨x₀, hx₀, hd_x₀⟩ ⟨by linarith, by linarith⟩
          · have hgt' : (k : ℝ) < (m : ℝ) := Int.cast_lt.mpr hgt
            have hle1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            have hmid_eq : mid = (k : ℝ) + 1 / 2 := by simp [mid, min_eq_right hgt'.le]
            exact hsub.out ⟨x₀, hx₀, hd_x₀⟩ ⟨x, hx, hm⟩ ⟨by linarith, by linarith⟩
        obtain ⟨y, hy, hdy⟩ := hmid_mem
        obtain ⟨n, hn⟩ := hd_int y hy
        rw [hn] at hdy
        rcases le_total (m : ℝ) (k : ℝ) with hle | hle
        · have h1 : (n : ℝ) = (m : ℝ) + 1 / 2 := by simpa [mid, min_eq_left hle] using hdy
          have h2 : (2 * n : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 2 * (m : ℝ) + 1)
          omega
        · have h1 : (n : ℝ) = (k : ℝ) + 1 / 2 := by simpa [mid, min_eq_right hle] using hdy
          have h2 : (2 * n : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 2 * (k : ℝ) + 1)
          omega
      have hdiv : (φ₁ x - φ₂ x) / (2 * Real.pi) = (k : ℝ) := hdx
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hsub := (div_eq_iff h2pi).mp hdiv
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨k, hk⟩ := hshift
  -- Glue `φ₁` on `K₁` and `φ₂ + 2π k` on `K₂` into a continuous angle lift on `K₁ ∪ K₂`.
  open Classical in
  let φ : Phase2 → ℝ := fun x => if x ∈ K₁ then φ₁ x else φ₂ x + (k : ℝ) * (2 * Real.pi)
  have hφ_on_K₁ : ContinuousOn φ K₁ := hφ₁_cont.congr fun x hx => ite_eq_left hx
  have hφ_on_K₂ : ContinuousOn φ K₂ := (hφ₂_cont.add continuousOn_const).congr fun x hx => by
    by_cases hx1 : x ∈ K₁
    · simp only [φ, ite_eq_left hx1]; exact hk x ⟨hx1, hx⟩
    · simp only [φ, ite_eq_right hx1]; rfl
  have hφ_cont : ContinuousOn φ (K₁ ∪ K₂) :=
    hφ_on_K₁.union_of_isClosed hφ_on_K₂ hK₁.isClosed hK₂.isClosed
  have hφ_lift : ∀ x ∈ K₁ ∪ K₂, Complex.exp ((φ x : ℂ) * Complex.I) = unitDirC p x := by
    intro x hx
    by_cases hx1 : x ∈ K₁
    · simp only [φ, ite_eq_left hx1]; exact hφ₁_lift x hx1
    · simp only [φ, ite_eq_right hx1]
      have hx2 : x ∈ K₂ := hx.resolve_left hx1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, hφ₂_lift x hx2]
      have hper : Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
        have h1 : (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [h1, Complex.exp_int_mul_two_pi_mul_I]
      rw [hper, mul_one]
  exact no_continuousOn_angle_on_boundary_of_bounded_open hU_open hbdd hpU hK₁₂ hU_front hp
    hφ_cont hφ_lift

/-- **Arc Non-Separation Theorem**: if `γ : [0, 1] → Phase2` is a simple arc (continuous and
injective on `[0, 1]`), then its complement `(γ '' [0, 1])ᶜ` is connected. -/
theorem arc_non_separation {γ : ℝ → Phase2}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hinj : InjOn γ (Icc (0 : ℝ) 1)) :
    IsConnected (γ '' Icc (0 : ℝ) 1)ᶜ := by
  let A : Set Phase2 := γ '' Icc (0 : ℝ) 1
  have hA_comp : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨U_unb, _, hU_conn, hU_unbdd, hU_disj, hU_max⟩ := exists_unique_unbounded_component hA_comp
  -- Show `U_unb = Aᶜ`: every `p ∈ Aᶜ` lies in `U_unb`!
  have hU_eq : U_unb = Aᶜ := by
    refine subset_antisymm (fun x hx hxA => Set.disjoint_left.mp hU_disj hx hxA) fun p hp => ?_
    let V : Set Phase2 := connectedComponentIn Aᶜ p
    have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hp
    have hV_disj : Disjoint V A := disjoint_compl_left.mono_left (connectedComponentIn_subset Aᶜ p)
    by_cases hV_bdd : Bornology.IsBounded V
    · exfalso
      -- Lift `unitDirC p ∘ γ` continuously on `[0, 1]`, then transport to `A` via `γ⁻¹`!
      have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p := fun t ht heq => hp ⟨t, ht, heq⟩
      have hu_cont : ContinuousOn (fun t => unitDirC p (γ t)) (Icc 0 1) := by
        have hsub : ContinuousOn (fun t => γ t - p) (Icc 0 1) := hcont.sub continuousOn_const
        refine (continuous_phase2ToComplex.comp_continuousOn hsub).div
          ((Complex.continuous_ofReal.comp continuous_norm).comp_continuousOn hsub) fun t ht => ?_
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne t ht)))
      have hu_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖unitDirC p (γ t)‖ = 1 :=
        fun t ht => norm_unitDirC (hne t ht)
      obtain ⟨ψ, hψ_cont, hψ_lift⟩ := exists_continuousOn_angle_Icc hu_cont hu_norm
      -- Homeomorphism `e : Icc 0 1 ≃ₜ A` since `Icc 0 1` is compact and `A` is Hausdorff.
      let f : ↥(Icc (0 : ℝ) 1) → ↥A := fun t => ⟨γ t.1, t.1, t.2, rfl⟩
      have hf_cont : Continuous f :=
        (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
      have hf_bij : Function.Bijective f := by
        constructor
        · intro t₁ t₂ heq
          exact Subtype.ext (hinj t₁.2 t₂.2 (congrArg Subtype.val heq))
        · rintro ⟨_, t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
      let e : ↥(Icc (0 : ℝ) 1) ≃ₜ ↥A := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
      open Classical in
      let φ : Phase2 → ℝ := fun x => if hx : x ∈ A then ψ (e.symm ⟨x, hx⟩).1 else 0
      have hφ_cont : ContinuousOn φ A := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun x : ↥A => ψ (e.symm x).1) :=
          (continuousOn_iff_continuous_domRestrict.mp hψ_cont).comp e.symm.continuous
        exact hcomp.congr fun ⟨x, hx⟩ => by simp [φ, hx]
      have hφ_lift : ∀ x ∈ A, Complex.exp ((φ x : ℂ) * Complex.I) = unitDirC p x := by
        intro x hx
        simp only [φ, dite_eq_left hx]
        have h1 := hψ_lift (e.symm ⟨x, hx⟩).1 (e.symm ⟨x, hx⟩).2
        have h2 : γ (e.symm ⟨x, hx⟩).1 = x := by
          have := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
          exact this
        rwa [h2] at h1
      exact no_continuousOn_angle_on_boundary_of_bounded_open
        hA_comp.isClosed.isOpen_compl.connectedComponentIn hV_bdd (mem_connectedComponentIn hp)
        hA_comp (frontier_connectedComponentIn_compl_subset hA_comp.isClosed) hp hφ_cont hφ_lift
    · exact hU_max V hV_conn hV_disj hV_bdd (mem_connectedComponentIn hp)
  rw [← hU_eq]
  exact hU_conn

/-! ## 5. Corollary: Every component of `ℝ² \ L.trace` has frontier `= L.trace` -/

/-- `1`-periodic extension `u ↦ L.curve (Int.fract u)` of a `SimplePlanarLoop`. -/
noncomputable def SimplePlanarLoop.periodicCurve (L : SimplePlanarLoop) (u : ℝ) : Phase2 :=
  L.curve (Int.fract u)

theorem SimplePlanarLoop.periodicCurve_eq (L : SimplePlanarLoop) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    L.periodicCurve u = L.curve u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · simp [SimplePlanarLoop.periodicCurve, L.closes]
  · simp [SimplePlanarLoop.periodicCurve, Int.fract_eq_self.mpr ⟨hu.1, hlt⟩]

theorem SimplePlanarLoop.periodicCurve_add_one (L : SimplePlanarLoop) (u : ℝ) :
    L.periodicCurve (u + 1) = L.periodicCurve u := by
  simp [SimplePlanarLoop.periodicCurve]

theorem SimplePlanarLoop.continuous_periodicCurve (L : SimplePlanarLoop) :
    Continuous L.periodicCurve := by
  rw [continuous_iff_continuousAt]
  intro u
  have hshift_cont : ∀ (a : ℝ), ContinuousOn (fun x : ℝ => L.curve (x - a)) (Icc a (a + 1)) := fun a =>
    L.continuous.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  by_cases hint : ∃ k : ℤ, u = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hint
    have hright : ContinuousWithinAt L.periodicCurve (Ici (k : ℝ)) (k : ℝ) := by
      have h1 : ContinuousWithinAt (fun x : ℝ => L.curve (x - (k : ℝ))) (Icc (k : ℝ) ((k : ℝ) + 1)) (k : ℝ) :=
        hshift_cont (k : ℝ) (k : ℝ) ⟨le_rfl, by linarith⟩
      have h2 : ContinuousWithinAt L.periodicCurve (Icc (k : ℝ) ((k : ℝ) + 1)) (k : ℝ) := by
        refine h1.congr (fun x hx => ?_) (by simp [SimplePlanarLoop.periodicCurve])
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · have hfr : Int.fract ((k : ℝ) + 1) = 0 := by rw [Int.fract_add_one, Int.fract_intCast]
          simp [SimplePlanarLoop.periodicCurve, hfr, L.closes]
        · have hfr : Int.fract x = x - (k : ℝ) := by
            rw [Int.fract, Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩]
          simp [SimplePlanarLoop.periodicCurve, hfr]
      exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
    have hleft : ContinuousWithinAt L.periodicCurve (Iic (k : ℝ)) (k : ℝ) := by
      have h1 : ContinuousWithinAt (fun x : ℝ => L.curve (x - ((k : ℝ) - 1)))
          (Icc ((k : ℝ) - 1) (k : ℝ)) (k : ℝ) := by
        have h := hshift_cont ((k : ℝ) - 1) (k : ℝ) ⟨by linarith, by linarith⟩
        simpa [sub_add_cancel] using h
      have h2 : ContinuousWithinAt L.periodicCurve (Icc ((k : ℝ) - 1) (k : ℝ)) (k : ℝ) := by
        refine h1.congr (fun x hx => ?_) (by
          have hsub1 : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
          simp [SimplePlanarLoop.periodicCurve, hsub1, L.closes])
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · have hsub1 : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
          simp [SimplePlanarLoop.periodicCurve, hsub1, L.closes]
        · have hfl : Int.floor x = k - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
          have hfr : Int.fract x = x - ((k : ℝ) - 1) := by
            rw [Int.fract, hfl]; push_cast; rfl
          simp [SimplePlanarLoop.periodicCurve, hfr]
      exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
    exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨hleft.mono Iio_subset_Iic_self, hright.mono Ioi_subset_Ici_self⟩
  · have hlt : (Int.floor u : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (fun h => hint ⟨Int.floor u, h.symm⟩)
    have hgt : u < (Int.floor u : ℝ) + 1 := Int.lt_floor_add_one u
    have h1 : ContinuousWithinAt (fun x : ℝ => L.curve (x - (Int.floor u : ℝ)))
        (Ioo (Int.floor u : ℝ) ((Int.floor u : ℝ) + 1)) u :=
      (hshift_cont (Int.floor u : ℝ) u ⟨hlt.le, hgt.le⟩).mono Ioo_subset_Icc_self
    have h2 : ContinuousWithinAt L.periodicCurve
        (Ioo (Int.floor u : ℝ) ((Int.floor u : ℝ) + 1)) u := by
      refine h1.congr (fun x hx => ?_) rfl
      have hfr : Int.fract x = x - (Int.floor u : ℝ) := by
        rw [Int.fract, Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩]
      simp [SimplePlanarLoop.periodicCurve, hfr]
    exact h2.continuousAt (Ioo_mem_nhds hlt hgt)

/-- Deleting an open parameter interval around any point `t₀ ∈ [0, 1)` of a `SimplePlanarLoop`
leaves a simple arc (continuous injective image of `[0, 1]`). -/
theorem SimplePlanarLoop.exists_simpleArc_avoiding_nhds (L : SimplePlanarLoop)
    {p : Phase2} (hp : p ∈ L.trace) {V : Set Phase2} (hV_open : IsOpen V) (hpV : p ∈ V) :
    ∃ γ : ℝ → Phase2, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ InjOn γ (Icc (0 : ℝ) 1) ∧
      (L.trace \ V) ⊆ γ '' Icc (0 : ℝ) 1 ∧ γ '' Icc (0 : ℝ) 1 ⊆ L.trace ∧
      p ∉ γ '' Icc (0 : ℝ) 1 := by
  -- Find `t₀ ∈ [0, 1)` with `L.curve t₀ = p`.
  obtain ⟨t, ht, htp⟩ := hp
  have hex_t₀ : ∃ t₀ ∈ Ico (0 : ℝ) 1, L.curve t₀ = p := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [L.closes, htp]⟩
    · exact ⟨t, ⟨ht.1, hlt⟩, htp⟩
  obtain ⟨t₀, ht₀, ht₀p⟩ := hex_t₀
  let c : ℝ → Phase2 := L.periodicCurve
  have hc_eq : ∀ u ∈ Icc (0 : ℝ) 1, c u = L.curve u := fun _ hu => L.periodicCurve_eq hu
  have hc_cont : Continuous c := L.continuous_periodicCurve
  -- Since `c t₀ = p ∈ V` and `c` is continuous, choose `δ ∈ (0, 1/4)` with `c '' (t₀ - δ, t₀ + δ) ⊆ V`.
  have hc_t₀ : c t₀ = p := by rw [hc_eq t₀ ⟨ht₀.1, ht₀.2.le⟩, ht₀p]
  have hev : ∀ᶠ u in 𝓝 t₀, c u ∈ V := hc_cont.continuousAt.preimage_mem_nhds (by rw [hc_t₀]; exact hV_open.mem_nhds hpV)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hev
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_half : 2 * δ < 1 := by
    have : δ ≤ 1 / 4 := min_le_right _ _
    linarith
  -- Parameterize the complementary arc `γ s = c (t₀ + δ + s * (1 - 2 * δ))` for `s ∈ [0, 1]`.
  let γ : ℝ → Phase2 := fun s => c (t₀ + δ + s * (1 - 2 * δ))
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (hc_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hγ_inj : InjOn γ (Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ heq
    let u₁ : ℝ := t₀ + δ + s₁ * (1 - 2 * δ)
    let u₂ : ℝ := t₀ + δ + s₂ * (1 - 2 * δ)
    have hfr_eq : Int.fract u₁ = Int.fract u₂ :=
      L.injective_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ heq
    have hdiff_int : ∃ k : ℤ, u₁ - u₂ = (k : ℝ) := by
      refine ⟨Int.floor u₁ - Int.floor u₂, ?_⟩
      push_cast
      have h1 := Int.fract_add_floor u₁
      have h2 := Int.fract_add_floor u₂
      linarith
    obtain ⟨k, hk⟩ := hdiff_int
    have hdiff_abs : |u₁ - u₂| < 1 := by
      have h1 : u₁ - u₂ = (s₁ - s₂) * (1 - 2 * δ) := by dsimp only [u₁, u₂]; ring
      have hpos : 0 < 1 - 2 * δ := by linarith
      rw [h1, abs_mul, abs_of_pos hpos]
      have hs_abs : |s₁ - s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
      nlinarith
    rw [hk] at hdiff_abs
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) < 1 := (le_abs_self _).trans_lt hdiff_abs
      have h2 : (-1 : ℝ) < (k : ℝ) := by linarith [(neg_le_abs (k : ℝ)).trans_lt hdiff_abs]
      have hk1 : k < 1 := Int.cast_lt.mp h1
      have hk2 : -1 < k := Int.cast_lt.mp (by exact_mod_cast h2)
      omega
    have hu_eq : u₁ = u₂ := by rw [hk0, Int.cast_zero] at hk; linarith
    have : (s₁ - s₂) * (1 - 2 * δ) = 0 := by dsimp only [u₁, u₂] at hu_eq; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith))
  have hγ_sub : γ '' Icc (0 : ℝ) 1 ⊆ L.trace := by
    rintro _ ⟨s, _, rfl⟩
    exact ⟨Int.fract _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have hγ_avoid_p : p ∉ γ '' Icc (0 : ℝ) 1 := by
    rintro ⟨s, hs, hsp⟩
    let u : ℝ := t₀ + δ + s * (1 - 2 * δ)
    have hfr_eq : Int.fract u = t₀ :=
      L.injective_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ht₀ (hsp.trans ht₀p.symm)
    have hdiff_int : ∃ k : ℤ, u - t₀ = (k : ℝ) := by
      refine ⟨Int.floor u, ?_⟩
      have h1 := Int.fract_add_floor u
      linarith
    obtain ⟨k, hk⟩ := hdiff_int
    have hlo : 0 < u - t₀ := by dsimp only [u]; nlinarith [hs.1]
    have hhi : u - t₀ < 1 := by dsimp only [u]; nlinarith [hs.2]
    rw [hk] at hlo hhi
    have hk1 : (0 : ℤ) < k := Int.cast_lt.mp (by exact_mod_cast hlo)
    have hk2 : k < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast hhi)
    omega
  have hcover : L.trace \ V ⊆ γ '' Icc (0 : ℝ) 1 := by
    rintro x ⟨⟨s_raw, hs_raw, rfl⟩, hxV⟩
    -- Shift `s_raw` by `0` or `1` to lie in `[t₀, t₀ + 1)`.
    let u : ℝ := if t₀ ≤ s_raw then s_raw else s_raw + 1
    have hu_ge : t₀ ≤ u := by
      dsimp only [u]; split_ifs with h
      · exact h
      · linarith [hs_raw.1, ht₀.2]
    have hu_le : u ≤ t₀ + 1 := by
      dsimp only [u]; split_ifs with h
      · linarith [hs_raw.2, ht₀.1]
      · linarith
    have hcu : c u = L.curve s_raw := by
      dsimp only [u]; split_ifs with h
      · exact hc_eq s_raw hs_raw
      · have hfr : Int.fract (s_raw + 1) = Int.fract s_raw := Int.fract_add_one s_raw
        show L.curve (Int.fract (s_raw + 1)) = L.curve s_raw
        rw [hfr]
        exact hc_eq s_raw hs_raw
    -- Since `c u = L.curve s_raw ∉ V`, we must have `u ≥ t₀ + δ` and `u ≤ t₀ + 1 - δ`.
    have hu_lo : t₀ + δ ≤ u := by
      by_contra hlt
      have hdist : dist u t₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
        have : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith
      exact hxV (hcu ▸ hδ₀ hdist)
    have hu_hi : u ≤ t₀ + 1 - δ := by
      by_contra hgt
      have hdist : dist (u - 1) t₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith
      have hc_shift : c (u - 1) = c u := by
        show L.curve (Int.fract (u - 1)) = L.curve (Int.fract u)
        rw [Int.fract_sub_one]
      exact hxV (hcu ▸ hc_shift ▸ hδ₀ hdist)
    let s : ℝ := (u - (t₀ + δ)) / (1 - 2 * δ)
    refine ⟨s, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only [γ, s]
    rw [div_mul_cancel₀ _ (by linarith)]
    have : t₀ + δ + (u - (t₀ + δ)) = u := by ring
    rw [this, hcu]
  exact ⟨γ, hγ_cont, hγ_inj, hcover, hγ_sub, hγ_avoid_p⟩

/-- **Common frontier of every component**: for any `L : SimplePlanarLoop`, every connected
component `U = connectedComponentIn L.traceᶜ p` (`p ∉ L.trace`) satisfies
`frontier U = L.trace`. -/
theorem SimplePlanarLoop.frontier_component_eq_trace (L : SimplePlanarLoop) {p : Phase2}
    (hp : p ∉ L.trace) :
    frontier (connectedComponentIn L.traceᶜ p) = L.trace := by
  let U : Set Phase2 := connectedComponentIn L.traceᶜ p
  have htrace_comp : IsCompact L.trace := isCompact_Icc.image_of_continuousOn L.continuous
  have hU_open : IsOpen U := htrace_comp.isClosed.isOpen_compl.connectedComponentIn
  have hsub : frontier U ⊆ L.trace := frontier_connectedComponentIn_compl_subset htrace_comp.isClosed
  refine subset_antisymm hsub fun q hq => ?_
  by_contra hq_not
  -- `frontier U` is closed and misses `q`, so `V := (frontier U)ᶜ` is an open neighborhood of `q`.
  obtain ⟨γ, hγ_cont, hγ_inj, hcover, hγ_sub, hq_not_A⟩ :=
    L.exists_simpleArc_avoiding_nhds hq isClosed_frontier.isOpen_compl hq_not
  let A : Set Phase2 := γ '' Icc (0 : ℝ) 1
  -- `U` is a nonempty, proper, clopen subset of `Aᶜ`, contradicting `arc_non_separation`!
  have hA_conn : IsConnected Aᶜ := arc_non_separation hγ_cont hγ_inj
  have hU_sub_Ac : U ⊆ Aᶜ :=
    (connectedComponentIn_subset L.traceᶜ p).trans (compl_subset_compl.mpr hγ_sub)
  have hfront_sub_A : frontier U ⊆ A := fun x hx => hcover ⟨hsub hx, fun h => h hx⟩
  have hU_eq_Ac : Aᶜ = U := eq_of_open_preconnected_frontier_disjoint
    hA_conn.isPreconnected (isCompact_Icc.image_of_continuousOn hγ_cont).isClosed.isOpen_compl
    hU_open ⟨p, mem_connectedComponentIn hp⟩ hU_sub_Ac
    (disjoint_compl_left.mono_right hfront_sub_A)
  have hq_in_U : q ∈ U := hU_eq_Ac ▸ hq_not_A
  exact connectedComponentIn_subset L.traceᶜ p hq_in_U hq

end Planar
end CRNT
