import CRNT.Extensions.Turing
import CRNT.Equilibria.ComplexBalanceLinearStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Spatial Turing instability: 1D Neumann continuum, discrete 1D grid spectrum, and complex-balanced no-Turing

This module extends the two-species Turing instability theory of `CRNT.Extensions.Turing` and the
complete-graph box discretization of `CRNT.Extensions.ReactionDiffusionSpectrum` in three directions:

1. **Continuum 1D Neumann linearized reaction–diffusion PDE and Murray's critical domain length**:
   On `[0, L]` with homogeneous Neumann boundary conditions `u_x(0, t) = u_x(L, t) = 0`, the cosine
   eigenmodes `u_m(t, x) = e^{μ t} cos(m π x / L) v` satisfy both the PDE and the boundary
   conditions (`neumannMode_bc_zero`, `neumannMode_bc_L`, `neumannMode_solves`).  When a
   reaction-stable `2 × 2` system satisfies Turing's criterion, the unstable wavenumber band is the
   open interval `(q_-, q_+)` (`modeDet_neg_iff_mem_band`).  On small domains `0 < L < π / √q_+`,
   every nonzero Neumann mode `m ≥ 1` is strictly Hurwitz (`no_turing_on_small_domain`); on
   sufficiently large domains `L > π / (√q_+ - √q_-)`, an exponentially growing Neumann PDE
   eigenmode exists (`exists_unstable_neumannMode_of_large_domain`).
2. **Exact spectrum of the 1D discrete Neumann grid Laplacian**:
   The tridiagonal 1D Neumann grid Laplacian `neumannGridLaplacian n` on `Fin n` is symmetric
   (`neumannGridLaplacian_isSymm`), annihilates constant vectors (`neumannGridLaplacian_mulVec_one`),
   has negative-semidefinite quadratic form vanishing only on constants
   (`neumannGridLaplacian_quadratic_nonpos`, `neumannGridLaplacian_quadratic_eq_zero_iff`), and has
   exact eigenvalues `-4 sin²(m π / (2 n))` with nonzero cosine eigenvectors
   `j ↦ cos(m π (2 j + 1) / (2 n))` for `0 ≤ m < n` (`neumannGridLaplacian_mulVec_cosMode`,
   `neumannCosMode_ne_zero`).  For any Turing-unstable system and fine enough grid spacing `h`,
   a large enough 1D grid admits an unstable discrete Neumann mode
   (`exists_unstable_discreteNeumannMode`).
3. **No Turing instability for complex-balanced CRNs with arbitrary unequal diffusion**:
   Because the Horn–Jackson entropy Hessian `H = diag(1 / x*_s)` is diagonal and positive definite,
   adding any nonnegative diagonal diffusion `q diag(d)` (even with unequal `d_s ≥ 0`) only
   increases dissipation in the entropy metric.  Consequently, no nonzero complexified
   stoichiometric eigenvector of `J - q diag(d)` can have `Re(μ) ≥ 0`
   (`CRNT.Network.complexBalanced_no_turing_instability`,
   `CRNT.Network.deficiencyZero_no_turing_instability`).
-/

namespace CRNT

namespace Turing

open Polynomial Real
open scoped BigOperators

/-! ## 1. Continuum 1D Neumann modes and Murray's critical domain length -/

/-- The `m`-th homogeneous Neumann cosine mode on `[0, L]`,
`u(t, x) = e^{μ t} cos(m π x / L) v`. -/
noncomputable def neumannMode (μ : ℝ) (m : ℕ) (L v : ℝ) (t x : ℝ) : ℝ :=
  fourierMode μ ((m : ℝ) * Real.pi / L) v t x

/-- Every Neumann mode satisfies the homogeneous Neumann boundary condition at `x = 0`. -/
theorem neumannMode_bc_zero (μ : ℝ) (m : ℕ) (L v t : ℝ) :
    deriv (fun x => neumannMode μ m L v t x) 0 = 0 := by
  unfold neumannMode
  rw [fourierMode_deriv_x]
  simp

/-- Every Neumann mode satisfies the homogeneous Neumann boundary condition at `x = L` (`L ≠ 0`). -/
theorem neumannMode_bc_L (μ : ℝ) (m : ℕ) {L : ℝ} (hL : L ≠ 0) (v t : ℝ) :
    deriv (fun x => neumannMode μ m L v t x) L = 0 := by
  unfold neumannMode
  rw [fourierMode_deriv_x]
  dsimp only
  have harg : (m : ℝ) * Real.pi / L * L = (m : ℝ) * Real.pi := div_mul_cancel₀ _ hL
  rw [harg, Real.sin_nat_mul_pi]
  ring

/-- An eigenvector of `J - (m π / L)² D` gives an exact solution of the linearized
reaction–diffusion PDE on `[0, L]` satisfying homogeneous Neumann boundary conditions at `0` and `L`. -/
theorem neumannMode_solves {a b c d d₁ d₂ μ L v₁ v₂ : ℝ} {m : ℕ} (hL : L ≠ 0)
    (h₁ : (a - d₁ * ((m : ℝ) * Real.pi / L) ^ 2) * v₁ + b * v₂ = μ * v₁)
    (h₂ : c * v₁ + (d - d₂ * ((m : ℝ) * Real.pi / L) ^ 2) * v₂ = μ * v₂) (t x : ℝ) :
    (HasDerivAt (fun t => neumannMode μ m L v₁ t x)
        (d₁ * deriv (deriv (fun x => neumannMode μ m L v₁ t x)) x +
          a * neumannMode μ m L v₁ t x + b * neumannMode μ m L v₂ t x) t ∧
      HasDerivAt (fun t => neumannMode μ m L v₂ t x)
        (d₂ * deriv (deriv (fun x => neumannMode μ m L v₂ t x)) x +
          c * neumannMode μ m L v₁ t x + d * neumannMode μ m L v₂ t x) t) ∧
    (deriv (fun x => neumannMode μ m L v₁ t x) 0 = 0 ∧
      deriv (fun x => neumannMode μ m L v₁ t x) L = 0 ∧
      deriv (fun x => neumannMode μ m L v₂ t x) 0 = 0 ∧
      deriv (fun x => neumannMode μ m L v₂ t x) L = 0) :=
  ⟨fourierMode_solves h₁ h₂ t x,
    neumannMode_bc_zero μ m L v₁ t, neumannMode_bc_L μ m hL v₁ t,
    neumannMode_bc_zero μ m L v₂ t, neumannMode_bc_L μ m hL v₂ t⟩

/-- Lower endpoint `q_-` of the Turing unstable wavenumber-squared band. -/
noncomputable def turingBandLower (a b c d d₁ d₂ : ℝ) : ℝ :=
  ((d₂ * a + d₁ * d) - Real.sqrt ((d₂ * a + d₁ * d) ^ 2 - 4 * d₁ * d₂ * (a * d - b * c))) /
    (2 * d₁ * d₂)

/-- Upper endpoint `q_+` of the Turing unstable wavenumber-squared band. -/
noncomputable def turingBandUpper (a b c d d₁ d₂ : ℝ) : ℝ :=
  ((d₂ * a + d₁ * d) + Real.sqrt ((d₂ * a + d₁ * d) ^ 2 - 4 * d₁ * d₂ * (a * d - b * c))) /
    (2 * d₁ * d₂)

theorem turingBand_pos_and_lt {a b c d d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdet : 0 < a * d - b * c) (hB : 0 < d₂ * a + d₁ * d)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) < (d₂ * a + d₁ * d) ^ 2) :
    0 < turingBandLower a b c d d₁ d₂ ∧
      turingBandLower a b c d d₁ d₂ < turingBandUpper a b c d d₁ d₂ := by
  set B := d₂ * a + d₁ * d
  set Δ := B ^ 2 - 4 * d₁ * d₂ * (a * d - b * c)
  have hΔ : 0 < Δ := sub_pos.mpr hdisc
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsqrt_lt : Real.sqrt Δ < B := by
    have h1 : Δ < B ^ 2 := by
      dsimp [Δ]
      nlinarith [mul_pos hd₁ hd₂]
    calc Real.sqrt Δ < Real.sqrt (B ^ 2) := Real.sqrt_lt_sqrt hΔ.le h1
      _ = B := Real.sqrt_sq hB.le
  unfold turingBandLower turingBandUpper
  constructor
  · exact div_pos (sub_pos.mpr hsqrt_lt) (by positivity)
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Factorization of `modeDet` in terms of the band endpoints `q_-` and `q_+`. -/
theorem modeDet_eq_factor {a b c d d₁ d₂ q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) ≤ (d₂ * a + d₁ * d) ^ 2) :
    modeDet a b c d d₁ d₂ q =
      d₁ * d₂ * ((q - turingBandLower a b c d d₁ d₂) * (q - turingBandUpper a b c d d₁ d₂)) := by
  unfold modeDet turingBandLower turingBandUpper
  set S := Real.sqrt ((d₂ * a + d₁ * d) ^ 2 - 4 * d₁ * d₂ * (a * d - b * c))
  have hsq : S ^ 2 = (d₂ * a + d₁ * d) ^ 2 - 4 * d₁ * d₂ * (a * d - b * c) :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have hne : (2 * d₁ * d₂) ≠ 0 := by positivity
  field_simp
  linear_combination hsq

/-- **Exact unstable wavenumber band.** Under the Turing conditions, `det(J - q D) < 0` iff
`q ∈ (q_-, q_+)`. -/
theorem modeDet_neg_iff_mem_band {a b c d d₁ d₂ q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) < (d₂ * a + d₁ * d) ^ 2) :
    modeDet a b c d d₁ d₂ q < 0 ↔
      turingBandLower a b c d d₁ d₂ < q ∧ q < turingBandUpper a b c d d₁ d₂ := by
  rw [modeDet_eq_factor hd₁ hd₂ hdisc.le]
  have hdd : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  constructor
  · intro hneg
    have hprod : (q - turingBandLower a b c d d₁ d₂) * (q - turingBandUpper a b c d d₁ d₂) < 0 := by
      nlinarith
    have hlt : turingBandLower a b c d d₁ d₂ < turingBandUpper a b c d d₁ d₂ := by
      unfold turingBandLower turingBandUpper
      have hsqrt_pos :
          0 < Real.sqrt ((d₂ * a + d₁ * d) ^ 2 - 4 * d₁ * d₂ * (a * d - b * c)) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hprod : (q - turingBandLower a b c d d₁ d₂) * (q - turingBandUpper a b c d d₁ d₂) < 0 := by
      nlinarith
    exact mul_neg_of_pos_of_neg hdd hprod

/-- **Murray's small-domain stability theorem.** If the domain length `L` satisfies
`0 < L < π / √q_+`, then every nonzero Neumann mode `m ≥ 1` has wavenumber squared
`(m π / L)² > q_+` and is strictly Hurwitz: no Turing pattern can form on a sufficiently small
domain. -/
theorem no_turing_on_small_domain {a b c d d₁ d₂ L : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hstable : IsHurwitz (charPoly a b c d)) (hB : 0 < d₂ * a + d₁ * d)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) < (d₂ * a + d₁ * d) ^ 2)
    (hLpos : 0 < L)
    (hLsmall : L < Real.pi / Real.sqrt (turingBandUpper a b c d d₁ d₂))
    {m : ℕ} (hm : 1 ≤ m) :
    IsHurwitz (charPoly (a - d₁ * ((m : ℝ) * Real.pi / L) ^ 2) b c
      (d - d₂ * ((m : ℝ) * Real.pi / L) ^ 2)) := by
  obtain ⟨htr, hdet⟩ := (reaction_hurwitz_iff a b c d).mp hstable
  obtain ⟨hqm_pos, hband_lt⟩ := turingBand_pos_and_lt hd₁ hd₂ hdet hB hdisc
  have hqp_pos : 0 < turingBandUpper a b c d d₁ d₂ := hqm_pos.trans hband_lt
  have hsqrt_pos : 0 < Real.sqrt (turingBandUpper a b c d d₁ d₂) := Real.sqrt_pos.mpr hqp_pos
  have hpi_gt : Real.sqrt (turingBandUpper a b c d d₁ d₂) < Real.pi / L := by
    rw [lt_div_iff₀ hLpos]
    rwa [lt_div_iff₀ hsqrt_pos, mul_comm] at hLsmall
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_gt : Real.sqrt (turingBandUpper a b c d d₁ d₂) < (m : ℝ) * Real.pi / L := by
    calc Real.sqrt (turingBandUpper a b c d d₁ d₂) < Real.pi / L := hpi_gt
      _ = 1 * (Real.pi / L) := (one_mul _).symm
      _ ≤ (m : ℝ) * (Real.pi / L) := by gcongr
      _ = (m : ℝ) * Real.pi / L := by ring
  have hq_gt : turingBandUpper a b c d d₁ d₂ < ((m : ℝ) * Real.pi / L) ^ 2 := by
    have hsq : Real.sqrt (turingBandUpper a b c d d₁ d₂) ^ 2 < ((m : ℝ) * Real.pi / L) ^ 2 :=
      pow_lt_pow_left₀ hk_gt hsqrt_pos.le (by norm_num)
    rwa [Real.sq_sqrt hqp_pos.le] at hsq
  rw [mode_hurwitz_iff hd₁ hd₂ (sq_nonneg _) htr, modeDet_eq_factor hd₁ hd₂ hdisc.le]
  have h1 : 0 < ((m : ℝ) * Real.pi / L) ^ 2 - turingBandLower a b c d d₁ d₂ := by linarith
  have h2 : 0 < ((m : ℝ) * Real.pi / L) ^ 2 - turingBandUpper a b c d d₁ d₂ := by linarith
  exact mul_pos (mul_pos hd₁ hd₂) (mul_pos h1 h2)

/-- **Domain-size Turing bifurcation.** Under the Turing conditions, whenever the domain length
`L` satisfies `L > π / (√q_+ - √q_-)`, there exists a nonzero Neumann mode `m ≥ 1` whose mode
matrix has a positive real eigenvalue `μ > 0`, giving an exponentially growing exact solution of
the linearized reaction–diffusion PDE on `[0, L]` with homogeneous Neumann boundary conditions. -/
theorem exists_unstable_neumannMode_of_large_domain {a b c d d₁ d₂ L : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdet : 0 < a * d - b * c) (hB : 0 < d₂ * a + d₁ * d)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) < (d₂ * a + d₁ * d) ^ 2)
    (hL : Real.pi /
      (Real.sqrt (turingBandUpper a b c d d₁ d₂) - Real.sqrt (turingBandLower a b c d d₁ d₂)) < L) :
    ∃ (m : ℕ) (μ v₁ v₂ : ℝ), 1 ≤ m ∧ 0 < μ ∧ (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ ∀ t x : ℝ,
      (HasDerivAt (fun t => neumannMode μ m L v₁ t x)
          (d₁ * deriv (deriv (fun x => neumannMode μ m L v₁ t x)) x +
            a * neumannMode μ m L v₁ t x + b * neumannMode μ m L v₂ t x) t ∧
        HasDerivAt (fun t => neumannMode μ m L v₂ t x)
          (d₂ * deriv (deriv (fun x => neumannMode μ m L v₂ t x)) x +
            c * neumannMode μ m L v₁ t x + d * neumannMode μ m L v₂ t x) t) ∧
      (deriv (fun x => neumannMode μ m L v₁ t x) 0 = 0 ∧
        deriv (fun x => neumannMode μ m L v₁ t x) L = 0 ∧
        deriv (fun x => neumannMode μ m L v₂ t x) 0 = 0 ∧
        deriv (fun x => neumannMode μ m L v₂ t x) L = 0) := by
  obtain ⟨hqm_pos, hband_lt⟩ := turingBand_pos_and_lt hd₁ hd₂ hdet hB hdisc
  have hqp_pos : 0 < turingBandUpper a b c d d₁ d₂ := hqm_pos.trans hband_lt
  set s₁ := Real.sqrt (turingBandLower a b c d d₁ d₂)
  set s₂ := Real.sqrt (turingBandUpper a b c d d₁ d₂)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hqm_pos
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt hqm_pos.le hband_lt
  have hs_diff : 0 < s₂ - s₁ := sub_pos.mpr hs_lt
  have hLpos : 0 < L := lt_trans (div_pos Real.pi_pos hs_diff) hL
  -- Width of `(L s₁ / π, L s₂ / π)` exceeds `1`, so it contains a positive integer `m`.
  have hwidth : 1 < L * s₂ / Real.pi - L * s₁ / Real.pi := by
    have h1 : Real.pi < L * (s₂ - s₁) := (div_lt_iff₀ hs_diff).mp hL
    have h2 : 1 < L * (s₂ - s₁) / Real.pi := (one_lt_div Real.pi_pos).mpr h1
    linarith [show L * (s₂ - s₁) / Real.pi = L * s₂ / Real.pi - L * s₁ / Real.pi by ring]
  set m : ℕ := Nat.floor (L * s₁ / Real.pi) + 1
  have hm_ge : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : L * s₁ / Real.pi < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hm_lt : (m : ℝ) < L * s₂ / Real.pi := by
    have hfl : (Nat.floor (L * s₁ / Real.pi) : ℝ) ≤ L * s₁ / Real.pi :=
      Nat.floor_le (by positivity)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  have hk_gt : s₁ < (m : ℝ) * Real.pi / L := by
    rw [lt_div_iff₀ hLpos]
    have := (div_lt_iff₀ Real.pi_pos).mp hm_gt
    linarith
  have hk_lt : (m : ℝ) * Real.pi / L < s₂ := by
    rw [div_lt_iff₀ hLpos]
    have := (lt_div_iff₀ Real.pi_pos).mp hm_lt
    linarith
  have hq_mem : turingBandLower a b c d d₁ d₂ < ((m : ℝ) * Real.pi / L) ^ 2 ∧
      ((m : ℝ) * Real.pi / L) ^ 2 < turingBandUpper a b c d d₁ d₂ := by
    constructor
    · have hsq : s₁ ^ 2 < ((m : ℝ) * Real.pi / L) ^ 2 :=
        pow_lt_pow_left₀ hk_gt hs₁_pos.le (by norm_num)
      rwa [Real.sq_sqrt hqm_pos.le] at hsq
    · have hsq : ((m : ℝ) * Real.pi / L) ^ 2 < s₂ ^ 2 :=
        pow_lt_pow_left₀ hk_lt (by positivity) (by norm_num)
      rwa [Real.sq_sqrt hqp_pos.le] at hsq
  have hneg : modeDet a b c d d₁ d₂ (((m : ℝ) * Real.pi / L) ^ 2) < 0 :=
    (modeDet_neg_iff_mem_band hd₁ hd₂ hdisc).mpr hq_mem
  obtain ⟨μ, v₁, v₂, hμ, hv, h₁, h₂⟩ := exists_pos_eigen_of_det_neg hneg
  exact ⟨m, μ, v₁, v₂, hm_ge, hμ, hv, fun t x => neumannMode_solves hLpos.ne' h₁ h₂ t x⟩

/-! ## 2. Exact spectrum of the 1D discrete Neumann grid Laplacian -/

/-- The 1D discrete Neumann grid Laplacian on `n` sites `0, …, n - 1`:
`(Δ_N u)_j = (u_{j-1} - u_j) + (u_{j+1} - u_j)` with reflecting (zero-flux) boundary conditions
`u_{-1} = u_0` and `u_n = u_{n-1}`. -/
def neumannGridLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i.val + 1 = j.val then (1 : ℝ) else 0) +
    (if j.val + 1 = i.val then (1 : ℝ) else 0) -
    (if i = j then
      ((if 0 < i.val then (1 : ℝ) else 0) + (if i.val + 1 < n then (1 : ℝ) else 0))
    else 0)

/-- The 1D discrete Neumann grid Laplacian is symmetric. -/
theorem neumannGridLaplacian_isSymm (n : ℕ) : (neumannGridLaplacian n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, neumannGridLaplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero]
    ring

/-- Explicit entrywise formula for `(neumannGridLaplacian n).mulVec u i`:
it is the sum of the differences to the left neighbor (if `0 < i`) and right neighbor
(if `i + 1 < n`). -/
theorem neumannGridLaplacian_mulVec_apply (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (neumannGridLaplacian n).mulVec u i =
      (if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ - u i else 0) +
      (if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ - u i else 0) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [neumannGridLaplacian, Matrix.of_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  -- Term 1: right neighbor `j.val = i.val + 1`
  have h1 : (∑ j : Fin n, (if i.val + 1 = j.val then (1 : ℝ) else 0) * u j) =
      if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
      · simp
      · intro j _ hne
        have : i.val + 1 ≠ j.val := fun heq => hne (Fin.ext heq.symm)
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · apply Finset.sum_eq_zero
      intro j _
      have : i.val + 1 ≠ j.val := by omega
      simp [this]
  -- Term 2: left neighbor `j.val + 1 = i.val`
  have h2 : (∑ j : Fin n, (if j.val + 1 = i.val then (1 : ℝ) else 0) * u j) =
      if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have : i.val - 1 + 1 = i.val := by omega
        simp [this]
      · intro j _ hne
        have : j.val + 1 ≠ i.val := fun heq =>
          hne (Fin.ext (show j.val = i.val - 1 by omega))
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · apply Finset.sum_eq_zero
      intro j _
      have : j.val + 1 ≠ i.val := by omega
      simp [this]
  -- Term 3: diagonal
  have h3 : (∑ j : Fin n, (if i = j then
        ((if 0 < i.val then (1 : ℝ) else 0) + (if i.val + 1 < n then (1 : ℝ) else 0))
      else 0) * u j) =
      ((if 0 < i.val then (1 : ℝ) else 0) + (if i.val + 1 < n then (1 : ℝ) else 0)) * u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [h1, h2, h3]
  split_ifs <;> ring

/-- The 1D discrete Neumann grid Laplacian annihilates constant vectors. -/
theorem neumannGridLaplacian_mulVec_one (n : ℕ) :
    (neumannGridLaplacian n).mulVec (fun _ => (1 : ℝ)) = 0 := by
  funext i
  rw [neumannGridLaplacian_mulVec_apply]
  simp

/-- Discrete integration by parts: the quadratic form of `neumannGridLaplacian n` equals
`- ∑_{j=0}^{n-2} (u_{j+1} - u_j)²`. -/
theorem neumannGridLaplacian_quadratic_eq (n : ℕ) (u : Fin n → ℝ) :
    (∑ i : Fin n, u i * (neumannGridLaplacian n).mulVec u i) =
      - ∑ j : Fin (n - 1), (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) ^ 2 := by
  have hstep : ∀ i : Fin n, u i * (neumannGridLaplacian n).mulVec u i =
      (if h : 0 < i.val then u i * (u ⟨i.val - 1, by omega⟩ - u i) else 0) +
      (if h : i.val + 1 < n then u i * (u ⟨i.val + 1, h⟩ - u i) else 0) := by
    intro i
    rw [neumannGridLaplacian_mulVec_apply]
    split_ifs <;> ring
  simp_rw [hstep, Finset.sum_add_distrib]
  -- Reindex the left-neighbor sum over `Fin (n - 1)` via `i = j + 1`
  have hleft : (∑ i : Fin n, if h : 0 < i.val then u i * (u ⟨i.val - 1, by omega⟩ - u i) else 0) =
      ∑ j : Fin (n - 1),
        u ⟨j.val + 1, by omega⟩ * (u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩) := by
    have hfilt : (∑ i : Fin n, if h : 0 < i.val then u i * (u ⟨i.val - 1, by omega⟩ - u i) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
          if h : 0 < i.val then u i * (u ⟨i.val - 1, by omega⟩ - u i) else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hfilt]
    refine Finset.sum_bij'
      (fun i hi => ⟨i.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      (fun j _ => ⟨j.val + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; simp
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Fin.ext (Nat.sub_add_cancel hi)
    · intro j _; exact Fin.ext (by simp)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have heq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (Nat.sub_add_cancel hi)
      simp only [hi, ↓reduceDIte]
      rw [heq]
  -- Reindex the right-neighbor sum over `Fin (n - 1)` via `i = j`
  have hright : (∑ i : Fin n,
        if h : i.val + 1 < n then u i * (u ⟨i.val + 1, h⟩ - u i) else 0) =
      ∑ j : Fin (n - 1),
        u ⟨j.val, by omega⟩ * (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) := by
    have hfilt : (∑ i : Fin n, if h : i.val + 1 < n then u i * (u ⟨i.val + 1, h⟩ - u i) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
          if h : i.val + 1 < n then u i * (u ⟨i.val + 1, h⟩ - u i) else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hfilt]
    refine Finset.sum_bij'
      (fun i hi => ⟨i.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i _; exact Fin.ext rfl
    · intro j _; exact Fin.ext rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [hi, ↓reduceDIte]
  rw [hleft, hright, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The quadratic form of the 1D discrete Neumann grid Laplacian is nonpositive. -/
theorem neumannGridLaplacian_quadratic_nonpos (n : ℕ) (u : Fin n → ℝ) :
    (∑ i : Fin n, u i * (neumannGridLaplacian n).mulVec u i) ≤ 0 := by
  rw [neumannGridLaplacian_quadratic_eq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The quadratic form of `neumannGridLaplacian n` vanishes iff `u` is constant. -/
theorem neumannGridLaplacian_quadratic_eq_zero_iff (n : ℕ) (u : Fin n → ℝ) :
    (∑ i : Fin n, u i * (neumannGridLaplacian n).mulVec u i) = 0 ↔
      ∀ i j : Fin n, u i = u j := by
  rw [neumannGridLaplacian_quadratic_eq, neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    have hadj : ∀ k : ℕ, (hk : k + 1 < n) → u ⟨k + 1, hk⟩ = u ⟨k, by omega⟩ := by
      intro k hk
      have h0 := h ⟨k, by omega⟩ (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hzero : ∀ k : ℕ, (hk : k < n) → u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          rw [hadj k hk, ih (by omega)]
    intro i j
    rw [hzero i.val i.isLt, hzero j.val j.isLt]
  · intro hconst j _
    rw [hconst ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩, sub_self, sq_eq_zero_iff]

/-- The `m`-th discrete Neumann cosine mode on `n` sites,
`v_m(j) = cos(m π (2 j + 1) / (2 n))`. -/
noncomputable def neumannCosMode (n m : ℕ) (j : Fin n) : ℝ :=
  Real.cos ((m : ℝ) * Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (n : ℝ)))

/-- The discrete Neumann cosine mode `neumannCosMode n m` is nonzero for every `0 ≤ m < n`. -/
theorem neumannCosMode_ne_zero {n m : ℕ} (hm : m < n) :
    neumannCosMode n m ≠ 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hm
  intro h0
  have hval := congrFun h0 ⟨0, hn⟩
  simp only [neumannCosMode, Nat.cast_zero, mul_zero, zero_add, mul_one, Pi.zero_apply] at hval
  have hpos : 0 < Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · have hmn : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
  linarith

/-- **Exact eigenvalues of the 1D discrete Neumann grid Laplacian.**
For every `n ≥ 1` and `m : ℕ`, the discrete cosine vector `neumannCosMode n m` is an exact
eigenvector of `neumannGridLaplacian n` with eigenvalue `-4 sin²(m π / (2 n))`. -/
theorem neumannGridLaplacian_mulVec_cosMode {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (neumannGridLaplacian n).mulVec (neumannCosMode n m) =
      (-(4 * (Real.sin ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) ^ 2)) • neumannCosMode n m := by
  set α : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ)) with hα
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Helper: `cos(θ - 2α) + cos(θ + 2α) - 2 cos(θ) = -4 sin²(α) cos(θ)`
  have htrig : ∀ θ : ℝ,
      (Real.cos (θ - 2 * α) - Real.cos θ) + (Real.cos (θ + 2 * α) - Real.cos θ) =
        -(4 * (Real.sin α) ^ 2) * Real.cos θ := by
    intro θ
    rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq α
    linear_combination 2 * Real.cos θ * hsc
  -- Helper: mode value at index `k` is `cos((2 k + 1) α)`
  have hmode : ∀ j : Fin n, neumannCosMode n m j = Real.cos ((2 * (j.val : ℝ) + 1) * α) := by
    intro j
    unfold neumannCosMode
    rw [hα]
    congr 1
    ring
  funext i
  rw [neumannGridLaplacian_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  set θ : ℝ := (2 * (i.val : ℝ) + 1) * α
  -- Left neighbor contribution: equals `cos(θ - 2α) - cos(θ)` even at `i = 0` (since `cos(-α) = cos(α)`!)
  have hleft_eq : (if h : 0 < i.val then
        neumannCosMode n m ⟨i.val - 1, by omega⟩ - neumannCosMode n m i else 0) =
      Real.cos (θ - 2 * α) - Real.cos θ := by
    split_ifs with h
    · rw [hmode ⟨i.val - 1, by omega⟩, hmode i]
      have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := Nat.cast_sub h
      rw [hcast]
      congr 2
      dsimp [θ]; ring
    · have hi0 : i.val = 0 := by omega
      have hθ : θ = α := by simp [θ, hi0]
      rw [hθ]
      have : α - 2 * α = -α := by ring
      rw [this, Real.cos_neg, sub_self]
  -- Right neighbor contribution: equals `cos(θ + 2α) - cos(θ)` even at `i = n - 1`
  -- (since `θ + 2α = (2n + 1)α = mπ + α` and `θ = (2n - 1)α = mπ - α`, so `cos(θ + 2α) = cos(θ)`!)
  have hright_eq : (if h : i.val + 1 < n then
        neumannCosMode n m ⟨i.val + 1, h⟩ - neumannCosMode n m i else 0) =
      Real.cos (θ + 2 * α) - Real.cos θ := by
    split_ifs with h
    · rw [hmode ⟨i.val + 1, h⟩, hmode i]
      simp only [Nat.cast_add, Nat.cast_one]
      congr 2
      dsimp [θ]; ring
    · have hin : i.val + 1 = n := by omega
      have h2n : 2 * (n : ℝ) * α = (m : ℝ) * Real.pi := by
        rw [hα]
        field_simp
      have hθ : θ = (m : ℝ) * Real.pi - α := by
        have hiR : (i.val : ℝ) = (n : ℝ) - 1 := by
          have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hin
          linarith
        calc θ = (2 * ((n : ℝ) - 1) + 1) * α := by simp only [θ, hiR]
          _ = 2 * (n : ℝ) * α - α := by ring
          _ = (m : ℝ) * Real.pi - α := by rw [h2n]
      have hθ2 : θ + 2 * α = (m : ℝ) * Real.pi + α := by linarith
      rw [hθ2, hθ, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
      ring
  rw [hleft_eq, hright_eq, hmode i, htrig θ]

/-- **Discrete 1D grid Turing mode selection.** Under the Turing conditions, for any spatial grid
spacing `h > 0` fine enough that `turingBandUpper < 4 / h²` (so the discrete Laplacian spectrum
`[0, 4 / h²]` covers the unstable band), there exists `N₀` such that for every grid size `n ≥ N₀`,
there is a discrete Neumann cosine mode `1 ≤ m < n` whose mode matrix
`J - (4 sin²(m π / (2 n)) / h²) D` has a strictly positive real eigenvalue. -/
theorem exists_unstable_discreteNeumannMode {a b c d d₁ d₂ h : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdet : 0 < a * d - b * c) (hB : 0 < d₂ * a + d₁ * d)
    (hdisc : 4 * d₁ * d₂ * (a * d - b * c) < (d₂ * a + d₁ * d) ^ 2)
    (hh : 0 < h) (hfine : turingBandUpper a b c d d₁ d₂ < 4 / h ^ 2) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (m : ℕ) (μ v₁ v₂ : ℝ), 1 ≤ m ∧ m < n ∧ 0 < μ ∧ (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧
        (a - d₁ * (4 * (Real.sin ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) ^ 2 / h ^ 2)) * v₁ +
            b * v₂ = μ * v₁ ∧
        c * v₁ +
            (d - d₂ * (4 * (Real.sin ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) ^ 2 / h ^ 2)) * v₂ =
            μ * v₂ := by
  obtain ⟨hqm_pos, hband_lt⟩ := turingBand_pos_and_lt hd₁ hd₂ hdet hB hdisc
  have hqp_pos : 0 < turingBandUpper a b c d d₁ d₂ := hqm_pos.trans hband_lt
  set s₁ := Real.sqrt (turingBandLower a b c d d₁ d₂) * h / 2
  set s₂ := Real.sqrt (turingBandUpper a b c d d₁ d₂) * h / 2
  have hs₁_pos : 0 < s₁ := by positivity
  have hs_lt : s₁ < s₂ := by
    dsimp [s₁, s₂]
    gcongr
  have hs₂_lt_one : s₂ < 1 := by
    dsimp [s₂]
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    have h1 : turingBandUpper a b c d d₁ d₂ * h ^ 2 < 4 := by
      rwa [lt_div_iff₀ (sq_pos_of_pos hh)] at hfine
    have h2 : (Real.sqrt (turingBandUpper a b c d d₁ d₂) * h) ^ 2 < 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hqp_pos.le]
      linarith
    nlinarith [Real.sqrt_nonneg (turingBandUpper a b c d d₁ d₂)]
  -- Map `(s₁, s₂) ⊂ (0, 1)` to angle interval `(θ₁, θ₂) ⊂ (0, π/2)` via `arcsin`
  set θ₁ := Real.arcsin s₁
  set θ₂ := Real.arcsin s₂
  have hθ₁_pos : 0 < θ₁ := Real.arcsin_pos.mpr hs₁_pos
  have hθ_lt : θ₁ < θ₂ :=
    Real.arcsin_lt_arcsin (by linarith) hs_lt hs₂_lt_one.le
  have hθ₂_lt : θ₂ < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hs₂_lt_one
  have hθ_diff : 0 < θ₂ - θ₁ := sub_pos.mpr hθ_lt
  -- Choose `N₀` so that `2 n (θ₂ - θ₁) / π > 1` for all `n ≥ N₀`
  refine ⟨Nat.floor (Real.pi / (2 * (θ₂ - θ₁))) + 1, fun n hn => ?_⟩
  have hn_gt : Real.pi / (2 * (θ₂ - θ₁)) < (n : ℝ) := by
    have h1 : Real.pi / (2 * (θ₂ - θ₁)) < (Nat.floor (Real.pi / (2 * (θ₂ - θ₁))) + 1 : ℝ) :=
      Nat.lt_floor_add_one _
    have h2 : (Nat.floor (Real.pi / (2 * (θ₂ - θ₁))) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
  have hwidth : 1 < 2 * (n : ℝ) * θ₂ / Real.pi - 2 * (n : ℝ) * θ₁ / Real.pi := by
    have h1 : Real.pi < (n : ℝ) * (2 * (θ₂ - θ₁)) := (div_lt_iff₀ (by positivity)).mp hn_gt
    have h2 : 1 < 2 * (n : ℝ) * (θ₂ - θ₁) / Real.pi := (one_lt_div Real.pi_pos).mpr (by linarith)
    linarith [show 2 * (n : ℝ) * (θ₂ - θ₁) / Real.pi =
      2 * (n : ℝ) * θ₂ / Real.pi - 2 * (n : ℝ) * θ₁ / Real.pi by ring]
  set m : ℕ := Nat.floor (2 * (n : ℝ) * θ₁ / Real.pi) + 1
  have hm_ge : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : 2 * (n : ℝ) * θ₁ / Real.pi < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hm_lt : (m : ℝ) < 2 * (n : ℝ) * θ₂ / Real.pi := by
    have hfl : (Nat.floor (2 * (n : ℝ) * θ₁ / Real.pi) : ℝ) ≤ 2 * (n : ℝ) * θ₁ / Real.pi :=
      Nat.floor_le (by positivity)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  have hm_lt_n : m < n := by
    have h1 : 2 * (n : ℝ) * θ₂ / Real.pi < (n : ℝ) := by
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    have : (m : ℝ) < (n : ℝ) := lt_trans hm_lt h1
    exact_mod_cast this
  set α : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
  have hα_gt : θ₁ < α := by
    dsimp [α]
    rw [lt_div_iff₀ (by positivity)]
    have := (div_lt_iff₀ Real.pi_pos).mp hm_gt
    linarith
  have hα_lt : α < θ₂ := by
    dsimp [α]
    rw [div_lt_iff₀ (by positivity)]
    have := (lt_div_iff₀ Real.pi_pos).mp hm_lt
    linarith
  have hsin_gt : s₁ < Real.sin α := by
    have hsin_mono : Real.sin θ₁ < Real.sin α :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hα_gt
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hsin_mono
  have hsin_lt : Real.sin α < s₂ := by
    have hsin_mono : Real.sin α < Real.sin θ₂ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hα_lt
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hsin_mono
  have hq_mem : turingBandLower a b c d d₁ d₂ < 4 * (Real.sin α) ^ 2 / h ^ 2 ∧
      4 * (Real.sin α) ^ 2 / h ^ 2 < turingBandUpper a b c d d₁ d₂ := by
    constructor
    · have h1 : s₁ ^ 2 < (Real.sin α) ^ 2 := pow_lt_pow_left₀ hsin_gt hs₁_pos.le (by norm_num)
      have h2 : s₁ ^ 2 = turingBandLower a b c d d₁ d₂ * h ^ 2 / 4 := by
        dsimp [s₁]; rw [div_pow, mul_pow, Real.sq_sqrt hqm_pos.le]; ring
      rw [h2, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)] at h1
      rw [lt_div_iff₀ (sq_pos_of_pos hh)]
      linarith
    · have h1 : (Real.sin α) ^ 2 < s₂ ^ 2 :=
        pow_lt_pow_left₀ hsin_lt (by linarith) (by norm_num)
      have h2 : s₂ ^ 2 = turingBandUpper a b c d d₁ d₂ * h ^ 2 / 4 := by
        dsimp [s₂]; rw [div_pow, mul_pow, Real.sq_sqrt hqp_pos.le]; ring
      rw [h2, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)] at h1
      rw [div_lt_iff₀ (sq_pos_of_pos hh)]
      linarith
  have hneg : modeDet a b c d d₁ d₂ (4 * (Real.sin α) ^ 2 / h ^ 2) < 0 :=
    (modeDet_neg_iff_mem_band hd₁ hd₂ hdisc).mpr hq_mem
  obtain ⟨μ, v₁, v₂, hμ, hv, h₁, h₂⟩ := exists_pos_eigen_of_det_neg hneg
  exact ⟨m, μ, v₁, v₂, hm_ge, hm_lt_n, hμ, hv, h₁, h₂⟩

end Turing

/-! ## 3. No Turing instability for complex-balanced CRNs with arbitrary unequal diffusion -/

namespace Network

open scoped BigOperators

/-- **No Turing instability for complex-balanced networks with arbitrary unequal diffusion.**
Let `N` be a weakly reversible reaction network with a positive complex-balanced equilibrium `x*`
at rate constants `κ`.  For *any* nonnegative diagonal diffusion coefficients `d : S → ℝ` (not
necessarily equal!) and any wavenumber squared `q ≥ 0`, every nonzero complexified stoichiometric
eigenvector `h` of the Turing mode matrix `J_ℂ - q diag(d)` has eigenvalue `μ` with `Re(μ) < 0`.

The proof uses the fact that the Horn–Jackson entropy Hessian `diag(1 / x*_s)` is diagonal and
strictly positive definite, so adding `-q diag(d)` only makes the real part of the entropy-weighted
Rayleigh quotient more negative. -/
theorem complexBalanced_no_turing_instability {S : Type} [Fintype S] [DecidableEq S]
    (N : Network S) (κ : N.RateConstants) (hwr : N.WeaklyReversible)
    {xstar : Concentration S} (hxs : xstar.Positive)
    (hcb : N.IsComplexBalanced κ xstar)
    (d : S → ℝ) (hd : ∀ s, 0 ≤ d s) {q : ℝ} (hq : 0 ≤ q)
    {μ : ℂ} {h : S → ℂ} (hh_stoich : N.IsComplexifiedStoichVector h) (hh_ne : h ≠ 0)
    (heig : ((N.massActionJacobian κ xstar).map (algebraMap ℝ ℂ) -
        Matrix.diagonal (fun s => ((q * d s : ℝ) : ℂ))).mulVec h = μ • h) :
    μ.re < 0 := by
  let a : S → ℝ := fun s => (h s).re
  let b : S → ℝ := fun s => (h s).im
  have ha_mem : a ∈ N.stoichSubspace := hh_stoich.1
  have hb_mem : b ∈ N.stoichSubspace := hh_stoich.2
  have hnorm_pos : 0 < entropyHessianQuadratic xstar a + entropyHessianQuadratic xstar b := by
    have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      apply hh_ne
      funext s
      exact Complex.ext (congrFun hboth.1 s) (congrFun hboth.2 s)
    rcases hne_ab with ha0 | hb0
    · exact add_pos_of_pos_of_nonneg (entropyHessianQuadratic_pos hxs ha0)
        (entropyHessianQuadratic_nonneg hxs b)
    · exact add_pos_of_nonneg_of_pos (entropyHessianQuadratic_nonneg hxs a)
        (entropyHessianQuadratic_pos hxs hb0)
  -- Real and imaginary parts of the eigenvalue equation
  have heig' : ∀ s : S,
      ((N.massActionJacobian κ xstar).map (algebraMap ℝ ℂ)).mulVec h s -
        ((q * d s : ℝ) : ℂ) * h s = μ * h s := by
    intro s
    have hs := congrFun heig s
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hs
    exact hs
  have hre_eq : ∀ s : S,
      ((N.massActionJacobian κ xstar).mulVec a) s - q * d s * a s =
        μ.re * a s - μ.im * b s := by
    intro s
    have hs_re := congrArg Complex.re (heig' s)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum] at hs_re
    simpa [a, b, Matrix.mulVec, dotProduct] using hs_re
  have him_eq : ∀ s : S,
      ((N.massActionJacobian κ xstar).mulVec b) s - q * d s * b s =
        μ.re * b s + μ.im * a s := by
    intro s
    have hs_im := congrArg Complex.im (heig' s)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.im_sum] at hs_im
    simpa [a, b, Matrix.mulVec, dotProduct] using hs_im
  -- Entropy-weighted Rayleigh quotient identity
  have hrayleigh :
      μ.re * (entropyHessianQuadratic xstar a + entropyHessianQuadratic xstar b) =
        (entropyHessianPairing xstar a ((N.massActionJacobian κ xstar).mulVec a) +
          entropyHessianPairing xstar b ((N.massActionJacobian κ xstar).mulVec b)) -
        ∑ s : S, q * d s * ((a s) ^ 2 + (b s) ^ 2) / xstar s := by
    unfold entropyHessianQuadratic entropyHessianPairing
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr := hre_eq s
    have hi := him_eq s
    have hxs_ne : xstar s ≠ 0 := (hxs s).ne'
    have hcomb : a s * (((N.massActionJacobian κ xstar).mulVec a) s - q * d s * a s) +
        b s * (((N.massActionJacobian κ xstar).mulVec b) s - q * d s * b s) =
        μ.re * (a s ^ 2 + b s ^ 2) := by
      rw [hr, hi]; ring
    field_simp
    linarith [hcomb]
  -- Reaction dissipation is strictly negative
  have hreact_neg :
      entropyHessianPairing xstar a ((N.massActionJacobian κ xstar).mulVec a) +
        entropyHessianPairing xstar b ((N.massActionJacobian κ xstar).mulVec b) < 0 := by
    have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      apply hh_ne
      funext s
      exact Complex.ext (congrFun hboth.1 s) (congrFun hboth.2 s)
    have hle_a : entropyHessianPairing xstar a ((N.massActionJacobian κ xstar).mulVec a) ≤ 0 := by
      by_cases ha0 : a = 0
      · simp [ha0, entropyHessianPairing]
      · exact (N.complexBalanceJacobianQuadratic_strict_on_stoich κ hwr hxs hcb ha_mem ha0).le
    have hle_b : entropyHessianPairing xstar b ((N.massActionJacobian κ xstar).mulVec b) ≤ 0 := by
      by_cases hb0 : b = 0
      · simp [hb0, entropyHessianPairing]
      · exact (N.complexBalanceJacobianQuadratic_strict_on_stoich κ hwr hxs hcb hb_mem hb0).le
    rcases hne_ab with ha0 | hb0
    · have ha_lt : entropyHessianPairing xstar a ((N.massActionJacobian κ xstar).mulVec a) < 0 :=
        N.complexBalanceJacobianQuadratic_strict_on_stoich κ hwr hxs hcb ha_mem ha0
      linarith
    · have hb_lt : entropyHessianPairing xstar b ((N.massActionJacobian κ xstar).mulVec b) < 0 :=
        N.complexBalanceJacobianQuadratic_strict_on_stoich κ hwr hxs hcb hb_mem hb0
      linarith
  -- Diffusion dissipation is nonnegative
  have hdiff_nonneg : 0 ≤ ∑ s : S, q * d s * ((a s) ^ 2 + (b s) ^ 2) / xstar s := by
    refine Finset.sum_nonneg fun s _ => ?_
    exact div_nonneg (mul_nonneg (mul_nonneg hq (hd s)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (hxs s).le
  have hprod_neg : μ.re * (entropyHessianQuadratic xstar a + entropyHessianQuadratic xstar b) < 0 := by
    linarith [hrayleigh, hreact_neg, hdiff_nonneg]
  nlinarith [hnorm_pos, hprod_neg]

/-- **Weakly reversible deficiency-zero networks never exhibit Turing instability** (for any
nonnegative diagonal diffusion coefficients `d : S → ℝ`, even unequal ones, at any positive
steady state). -/
theorem deficiencyZero_no_turing_instability {S : Type} [Fintype S] [DecidableEq S]
    (N : Network S) (κ : N.RateConstants) (hwr : N.WeaklyReversible)
    (hdz : N.DeficiencyZero) {xstar : Concentration S} (hxs : xstar.Positive)
    (hss : N.IsMassActionSteadyState κ xstar)
    (d : S → ℝ) (hd : ∀ s, 0 ≤ d s) {q : ℝ} (hq : 0 ≤ q)
    {μ : ℂ} {h : S → ℂ} (hh_stoich : N.IsComplexifiedStoichVector h) (hh_ne : h ≠ 0)
    (heig : ((N.massActionJacobian κ xstar).map (algebraMap ℝ ℂ) -
        Matrix.diagonal (fun s => ((q * d s : ℝ) : ℂ))).mulVec h = μ • h) :
    μ.re < 0 := by
  have hcb : N.IsComplexBalanced κ xstar :=
    N.isComplexBalanced_of_steadyState_of_deficiencyZero hdz κ hss
  exact N.complexBalanced_no_turing_instability κ hwr hxs hcb d hd hq hh_stoich hh_ne heig

end Network

end CRNT

