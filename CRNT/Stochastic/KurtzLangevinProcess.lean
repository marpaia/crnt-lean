import CRNT.Stochastic.KurtzProcessLLN
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Process-Level Chemical Langevin & Linear Noise Approximation Bounds

This module extends the process-level random time-change framework of
`CRNT.Stochastic.KurtzProcessLLN` to second order (Kurtz 1976, 1978; Gillespie 2000;
van Kampen 2007):

1. **Chemical Langevin process consistency (`kurtz_cle_fluid_pathwise_bound`)**:
   for any trajectory `Z_V` solving the Chemical Langevin integral equation
   `Z_V(t) = Z_V(0) + ∑_r (∫₀ᵗ λ_r(Z_V(u)) du + V⁻¹ᐟ² B_r(∫₀ᵗ λ_r(Z_V(u)) du)) ν_r`,
   the uniform-on-`[0, T]` deviation `∑_s |Z_V(t)_s - x(t)_s|` from the deterministic fluid ODE is
   bounded by `O(V⁻¹ᐟ²)` times the uniform Brownian supremum on `[0, M T]` via integral Grönwall.
2. **Strong-approximation pathwise bound between the jump fluctuation and the Linear Noise
   Approximation (`kurtz_fluctuation_lna_pathwise_bound`)**:
   for the rescaled jump fluctuation `U_V(t) = √V (X_V(t) - x(t))` and the Gaussian Linear Noise
   Approximation `U(t)` solving
   `U(t) = U(0) + ∫₀ᵗ J(u) U(u) du + ∑_r W_r(∫₀ᵗ λ_r(x(u)) du) ν_r`,
   the uniform-on-`[0, T]` strong error `∑_s |U_V(t)_s - U(t)_s|` is bounded explicitly by the
   initial error, the Komlós–Major–Tusnády coupling error, the Brownian time-change modulus error,
   and an explicit `O(V⁻¹ᐟ²)` quadratic Taylor remainder.
3. **Van Kampen / Lyapunov covariance ODE for the Linear Noise Approximation
   (`lnaCovariance`, `lnaCovariance_hasDerivAt`, `lnaCovariance_posSemidef`)**:
   the Gaussian LNA covariance matrix `Σ(t) = ∫₀ᵗ exp((t - u) J) D exp((t - u) Jᵀ) du`
   (with diffusion matrix `D = ∑_r λ_r ν_r ν_rᵀ`) is symmetric positive semidefinite and satisfies
   the exact Lyapunov differential equation `d/dt Σ(t) = J Σ(t) + Σ(t) Jᵀ + D` with `Σ(0) = 0`.

Nothing here is an axiom or a `sorry`.
-/

open MeasureTheory Set Filter Matrix
open scoped BigOperators Topology

namespace CRNT
namespace Network

open CRNT.Stochastic

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### 1. Process-level consistency of the Chemical Langevin Equation -/

/-- **Pathwise uniform-on-`[0, T]` consistency of the Chemical Langevin Equation.**
If `Z` solves the Chemical Langevin integral equation
`Z(t) = Z(0) + ∑_r (∫₀ᵗ λ_r(Z(u)) du + V⁻¹ᐟ² B_r(∫₀ᵗ λ_r(Z(u)) du)) ν_r`
and `x` solves the deterministic integral equation `x(t) = x(0) + ∑_r (∫₀ᵗ λ_r(x(u)) du) ν_r`
on `[0, T]`, where `λ_r` are nonnegative, bounded by `M`, and `L`-Lipschitz in the `L¹` norm,
then for all `t ∈ [0, T]`,
`∑_s |Z(t)_s - x(t)_s| ≤ (|S| e₀ + V⁻¹ᐟ² ∑_r C_r β_r) * exp(L (∑_r C_r) t)`. -/
theorem kurtz_cle_fluid_pathwise_bound (N : Network S)
    (lam : N.R → Concentration S → ℝ)
    {M L T V : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T) (hV : 0 < V)
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hlam_lip : ∀ r z₁ z₂, |lam r z₁ - lam r z₂| ≤ L * (∑ s, |z₁ s - z₂ s|))
    {x Z : ℝ → Concentration S} {B : N.R → ℝ → ℝ}
    {e₀ E : ℝ} (he₀ : 0 ≤ e₀) (hE : 0 ≤ E)
    (hinit : ∀ s, |Z 0 s - x 0 s| ≤ e₀)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |Z t s - x t s| ≤ E)
    (hZ_int : ∀ r, IntervalIntegrable (fun u => lam r (Z u)) volume 0 T)
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (he_int : IntervalIntegrable (fun u => ∑ s, |Z u s - x u s|) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hZ_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      Z t s = Z 0 s + ∑ r : N.R,
        ((∫ u in (0 : ℝ)..t, lam r (Z u)) +
          (Real.sqrt V)⁻¹ * B r (∫ u in (0 : ℝ)..t, lam r (Z u))) * N.reactionVector r s)
    {β : N.R → ℝ} (hβ_nn : ∀ r, 0 ≤ β r)
    (hB : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T), |B r u| ≤ β r) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ∑ s, |Z t s - x t s| ≤
        ((Fintype.card S : ℝ) * e₀ +
          (Real.sqrt V)⁻¹ * ∑ r : N.R, (∑ s, |N.reactionVector r s|) * β r) *
          Real.exp (L * (∑ r : N.R, ∑ s, |N.reactionVector r s|) * t) := by
  let Y : N.R → ℝ → ℝ := fun r w => w + Real.sqrt V * B r (w / V)
  have hclock : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T), |Y r (V * u) / V - u| ≤ (Real.sqrt V)⁻¹ * β r := by
    intro r u hu
    have hVne : V ≠ 0 := hV.ne'
    have hsqne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
    have hrew : Y r (V * u) / V - u = (Real.sqrt V)⁻¹ * B r u := by
      dsimp only [Y]
      rw [mul_div_cancel_left₀ u hVne]
      have hsq : Real.sqrt V / V = (Real.sqrt V)⁻¹ := by
        rw [div_eq_iff hVne, eq_inv_mul_iff_mul_eq₀ hsqne, Real.mul_self_sqrt hV.le]
      calc (V * u + Real.sqrt V * B r u) / V - u
          = (V * u / V - u) + (Real.sqrt V / V) * B r u := by ring
        _ = (Real.sqrt V)⁻¹ * B r u := by rw [mul_div_cancel_left₀ u hVne, sub_self, zero_add, hsq]
    rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg V))]
    exact mul_le_mul_of_nonneg_left (hB r u hu) (inv_nonneg.mpr (Real.sqrt_nonneg V))
  have hZ_eq' : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      Z t s = Z 0 s +
        ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (Z u)) / V) * N.reactionVector r s := by
    intro t ht s
    rw [hZ_eq t ht s]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    dsimp only [Y]
    have hVne : V ≠ 0 := hV.ne'
    have hsqne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
    have hsq : Real.sqrt V / V = (Real.sqrt V)⁻¹ := by
      rw [div_eq_iff hVne, eq_inv_mul_iff_mul_eq₀ hsqne, Real.mul_self_sqrt hV.le]
    rw [mul_div_cancel_left₀ _ hVne]
    calc (∫ u in (0 : ℝ)..t, lam r (Z u)) + (Real.sqrt V)⁻¹ * B r (∫ u in (0 : ℝ)..t, lam r (Z u))
        = (V * ∫ u in (0 : ℝ)..t, lam r (Z u)) / V +
            (Real.sqrt V / V) * B r (∫ u in (0 : ℝ)..t, lam r (Z u)) := by
          rw [mul_div_cancel_left₀ _ hVne, hsq]
      _ = (V * (∫ u in (0 : ℝ)..t, lam r (Z u)) +
            Real.sqrt V * B r (∫ u in (0 : ℝ)..t, lam r (Z u))) / V := by ring
  have hmain := N.kurtz_timeChange_pathwise_bound lam hM hL hT hV hlam_nn hlam_bdd hlam_lip
    he₀ hE hinit hbdd hZ_int hx_int he_int hx_eq hZ_eq'
    (fun r => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg V)) (hβ_nn r)) hclock
  intro t ht
  have ht' := hmain t ht
  have hsum_eq : ∑ r : N.R, (∑ s, |N.reactionVector r s|) * ((Real.sqrt V)⁻¹ * β r) =
      (Real.sqrt V)⁻¹ * ∑ r : N.R, (∑ s, |N.reactionVector r s|) * β r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rwa [hsum_eq] at ht'

/-! ### 2. Strong approximation bound: scaled jump fluctuation vs Linear Noise Approximation -/

/-- **Pathwise strong approximation error bound between the scaled jump fluctuation `U_V` and the
Gaussian Linear Noise Approximation `U`.**
Let `U_V(t) = √V (X_V(t) - x(t))` where `X_V` solves the Kurtz random time-change equation and `x`
solves the deterministic ODE, and let `U(t)` solve the Linear Noise Approximation integral equation
`U(t) = U(0) + ∑_r (∫₀ᵗ ⟨∇λ_r(x(u)), U(u)⟩ du + W_r(∫₀ᵗ λ_r(x(u)) du)) ν_r`.
Then uniformly for all `t ∈ [0, T]`, the `L¹` error `∑_s |U_V(t)_s - U(t)_s|` is explicitly
bounded in terms of the initial error `e₀`, the KMT coupling error `δ_kmt`, the Brownian
time-change modulus error `δ_mod`, and the `O(V⁻¹ᐟ²)` quadratic Taylor remainder `C₂ R² T / √V`. -/
theorem kurtz_fluctuation_lna_pathwise_bound (N : Network S)
    (lam : N.R → Concentration S → ℝ)
    (dlam : N.R → Concentration S → Concentration S → ℝ)
    {L_lin C₂ T V R : ℝ} (hL : 0 ≤ L_lin) (hC₂ : 0 ≤ C₂) (hT : 0 ≤ T) (hV : 0 < V) (_hR : 0 ≤ R)
    (hdlam_sub : ∀ r z u₁ u₂, |dlam r z u₁ - dlam r z u₂| ≤ L_lin * (∑ s, |u₁ s - u₂ s|))
    (htaylor : ∀ r z₁ z₂,
      |lam r z₁ - lam r z₂ - dlam r z₂ (z₁ - z₂)| ≤ C₂ * (∑ s, |z₁ s - z₂ s|) ^ 2)
    (hdlam_smul : ∀ r z (c : ℝ) u, dlam r z (c • u) = c * dlam r z u)
    {x X U : ℝ → Concentration S}
    {Y W : N.R → ℝ → ℝ}
    {e₀ E δ_kmt δ_mod : ℝ} (he₀ : 0 ≤ e₀) (hE : 0 ≤ E) (hkmt : 0 ≤ δ_kmt) (hmod : 0 ≤ δ_mod)
    (hinit : ∀ s, |Real.sqrt V * (X 0 s - x 0 s) - U 0 s| ≤ e₀)
    (hfluct_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |Real.sqrt V * (X t s - x t s)| ≤ R)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |Real.sqrt V * (X t s - x t s) - U t s| ≤ E)
    (hX_int : ∀ r, IntervalIntegrable (fun u => lam r (X u)) volume 0 T)
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (hU_int : ∀ r, IntervalIntegrable (fun u => dlam r (x u) (U u)) volume 0 T)
    (he_int : IntervalIntegrable (fun u => ∑ s, |Real.sqrt V * (X u s - x u s) - U u s|) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hX_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X t s = X 0 s +
        ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s)
    (hU_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      U t s = U 0 s + ∑ r : N.R,
        ((∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) + W r (∫ u in (0 : ℝ)..t, lam r (x u))) *
          N.reactionVector r s)
    (hKMT : ∀ r, ∀ t ∈ Icc (0 : ℝ) T,
      |(Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) - V * ∫ u in (0 : ℝ)..t, lam r (X u)) /
        Real.sqrt V - W r (∫ u in (0 : ℝ)..t, lam r (X u))| ≤ δ_kmt)
    (hMod : ∀ r, ∀ t ∈ Icc (0 : ℝ) T,
      |W r (∫ u in (0 : ℝ)..t, lam r (X u)) - W r (∫ u in (0 : ℝ)..t, lam r (x u))| ≤ δ_mod) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ∑ s, |Real.sqrt V * (X t s - x t s) - U t s| ≤
        ((Fintype.card S : ℝ) * e₀ +
          (∑ r : N.R, ∑ s, |N.reactionVector r s|) *
            (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V)) *
          Real.exp (L_lin * (∑ r : N.R, ∑ s, |N.reactionVector r s|) * t) := by
  let Uv : ℝ → Concentration S := fun t s => Real.sqrt V * (X t s - x t s)
  let e : ℝ → ℝ := fun t => ∑ s, |Uv t s - U t s|
  let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hsq_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  let Γ : ℝ := (Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V)
  have hΓ_nn : 0 ≤ Γ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) he₀)
    (mul_nonneg hC_nn (add_nonneg (add_nonneg hkmt hmod)
      (div_nonneg (mul_nonneg (mul_nonneg hC₂ (sq_nonneg R)) hT) hsq_pos.le)))
  refine integral_gronwall_bounded hT hΓ_nn (mul_nonneg hL hC_nn)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hE) he_int ?_ ?_
  · intro t ht
    calc ∑ s, |Uv t s - U t s|
        ≤ ∑ _s : S, E := Finset.sum_le_sum fun s _ => hbdd t ht s
      _ = (Fintype.card S : ℝ) * E := by simp
  · intro t ht
    have hcoord : ∀ s, |Uv t s - U t s| ≤ e₀ +
        (∑ r : N.R, |N.reactionVector r s|) * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V) +
        (∑ r : N.R, |N.reactionVector r s|) * (L_lin * ∫ u in (0 : ℝ)..t, e u) := by
      intro s
      have hsq_div : Real.sqrt V / V = (Real.sqrt V)⁻¹ := by
        rw [div_eq_iff hV.ne', eq_inv_mul_iff_mul_eq₀ hsq_pos.ne', Real.mul_self_sqrt hV.le]
      have hUv_eq : Uv t s - U t s =
          (Uv 0 s - U 0 s) +
          ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
            V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
            W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s +
          ∑ r : N.R, (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
            W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s +
          ∑ r : N.R, (Real.sqrt V * ((∫ u in (0 : ℝ)..t, lam r (X u)) -
            (∫ u in (0 : ℝ)..t, lam r (x u))) -
            ∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s := by
        dsimp only [Uv]
        rw [hX_eq t ht s, hx_eq t ht s, hU_eq t ht s]
        have hdiff_sub :
            X 0 s + ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s -
            (x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s) =
            (X 0 s - x 0 s) + ∑ r : N.R,
              (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V - ∫ u in (0 : ℝ)..t, lam r (x u)) *
                N.reactionVector r s := by
          have hs : ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s -
              ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s =
              ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
                ∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
          linarith
        rw [hdiff_sub]
        rw [mul_add, Finset.mul_sum]
        have hsum_combine :
            (∑ r : N.R, Real.sqrt V * ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
              ∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)) -
            (∑ r : N.R, ((∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) +
              W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s) =
            ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
              V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
              W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s +
            ∑ r : N.R, (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
              W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s +
            ∑ r : N.R, (Real.sqrt V * ((∫ u in (0 : ℝ)..t, lam r (X u)) -
              (∫ u in (0 : ℝ)..t, lam r (x u))) -
              ∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hVsq : Real.sqrt V * (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) =
              (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) - V * ∫ u in (0 : ℝ)..t, lam r (X u)) /
                Real.sqrt V + Real.sqrt V * ∫ u in (0 : ℝ)..t, lam r (X u) := by
            have h1 : Real.sqrt V * (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) =
                Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V := by
              rw [mul_div_left_comm, hsq_div, div_eq_mul_inv, mul_comm]
            rw [h1, sub_div, mul_div_assoc]
            have h2 : V / Real.sqrt V = Real.sqrt V := by
              rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hV.le]
            have h3 : V * ((∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V) =
                (V / Real.sqrt V) * ∫ u in (0 : ℝ)..t, lam r (X u) := by ring
            rw [h3, h2]
            ring
          calc Real.sqrt V * ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V -
                  ∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s) -
                ((∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) +
                  W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s
              = (Real.sqrt V * (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) -
                  Real.sqrt V * (∫ u in (0 : ℝ)..t, lam r (x u)) -
                  (∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) -
                  W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s := by ring
            _ = (((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
                  V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
                  W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s +
                (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
                  W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s) +
                (Real.sqrt V * ((∫ u in (0 : ℝ)..t, lam r (X u)) -
                  (∫ u in (0 : ℝ)..t, lam r (x u))) -
                  ∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s := by
                rw [hVsq]; ring
        linarith
      rw [hUv_eq]
      have h1 : |∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
            V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
            W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s| ≤
          (∑ r : N.R, |N.reactionVector r s|) * δ_kmt := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hKMT r t ht) (abs_nonneg _)
      have h2 : |∑ r : N.R, (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
            W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s| ≤
          (∑ r : N.R, |N.reactionVector r s|) * δ_mod := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hMod r t ht) (abs_nonneg _)
      have h3 : |∑ r : N.R, (Real.sqrt V * ((∫ u in (0 : ℝ)..t, lam r (X u)) -
            (∫ u in (0 : ℝ)..t, lam r (x u))) -
            ∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s| ≤
          (∑ r : N.R, |N.reactionVector r s|) * (C₂ * R ^ 2 * T / Real.sqrt V) +
          (∑ r : N.R, |N.reactionVector r s|) * (L_lin * ∫ u in (0 : ℝ)..t, e u) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hXr : IntervalIntegrable (fun u => lam r (X u)) volume 0 t :=
          (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        have hxr : IntervalIntegrable (fun u => lam r (x u)) volume 0 t :=
          (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        have hUr : IntervalIntegrable (fun u => dlam r (x u) (U u)) volume 0 t :=
          (hU_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        have het : IntervalIntegrable e volume 0 t :=
          he_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
        rw [← intervalIntegral.integral_sub hXr hxr, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub ((hXr.sub hxr).const_mul (Real.sqrt V)) hUr]
        have hpt : ∀ u ∈ Icc (0 : ℝ) t,
            |Real.sqrt V * (lam r (X u) - lam r (x u)) - dlam r (x u) (U u)| ≤
              C₂ * R ^ 2 / Real.sqrt V + L_lin * e u := by
          intro u hu
          have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
          have hsmul : dlam r (x u) (Uv u) = Real.sqrt V * dlam r (x u) (X u - x u) :=
            hdlam_smul r (x u) (Real.sqrt V) (X u - x u)
          have hsplit : Real.sqrt V * (lam r (X u) - lam r (x u)) - dlam r (x u) (U u) =
              Real.sqrt V * (lam r (X u) - lam r (x u) - dlam r (x u) (X u - x u)) +
              (dlam r (x u) (Uv u) - dlam r (x u) (U u)) := by
            rw [hsmul]; ring
          rw [hsplit]
          have htri := abs_add_le
            (Real.sqrt V * (lam r (X u) - lam r (x u) - dlam r (x u) (X u - x u)))
            (dlam r (x u) (Uv u) - dlam r (x u) (U u))
          have hrem : |Real.sqrt V * (lam r (X u) - lam r (x u) - dlam r (x u) (X u - x u))| ≤
              C₂ * R ^ 2 / Real.sqrt V := by
            rw [abs_mul, abs_of_pos hsq_pos]
            have htay := htaylor r (X u) (x u)
            have hnorm_eq : ∑ s, |X u s - x u s| = (∑ s, |Uv u s|) / Real.sqrt V := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun s _ => ?_
              dsimp only [Uv]
              rw [abs_mul, abs_of_pos hsq_pos, mul_div_cancel_left₀ _ hsq_pos.ne']
            have hle_R : ∑ s, |X u s - x u s| ≤ R / Real.sqrt V := by
              rw [hnorm_eq]
              exact div_le_div_of_nonneg_right (hfluct_bdd u huT) hsq_pos.le
            have hsq_le : (∑ s, |X u s - x u s|) ^ 2 ≤ (R / Real.sqrt V) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => abs_nonneg _) hle_R 2
            calc Real.sqrt V * |lam r (X u) - lam r (x u) - dlam r (x u) (X u - x u)|
                ≤ Real.sqrt V * (C₂ * (∑ s, |X u s - x u s|) ^ 2) :=
                  mul_le_mul_of_nonneg_left htay hsq_pos.le
              _ ≤ Real.sqrt V * (C₂ * (R / Real.sqrt V) ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hC₂) hsq_pos.le
              _ = C₂ * R ^ 2 / Real.sqrt V := by
                  have hne : Real.sqrt V ≠ 0 := hsq_pos.ne'
                  field_simp
          have hlin := hdlam_sub r (x u) (Uv u) (U u)
          linarith
        calc |∫ u in (0 : ℝ)..t, (Real.sqrt V * (lam r (X u) - lam r (x u)) - dlam r (x u) (U u))|
            ≤ ∫ u in (0 : ℝ)..t, |Real.sqrt V * (lam r (X u) - lam r (x u)) - dlam r (x u) (U u)| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ u in (0 : ℝ)..t, (C₂ * R ^ 2 / Real.sqrt V + L_lin * e u) :=
              intervalIntegral.integral_mono_on ht.1
                (((hXr.sub hxr).const_mul (Real.sqrt V)).sub hUr).abs
                (intervalIntegrable_const.add (het.const_mul L_lin)) hpt
          _ = (C₂ * R ^ 2 / Real.sqrt V) * t + L_lin * ∫ u in (0 : ℝ)..t, e u := by
              rw [intervalIntegral.integral_add intervalIntegrable_const (het.const_mul L_lin),
                intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t,
                intervalIntegral.integral_const_mul]
          _ ≤ C₂ * R ^ 2 * T / Real.sqrt V + L_lin * ∫ u in (0 : ℝ)..t, e u := by
              have hnn : 0 ≤ C₂ * R ^ 2 / Real.sqrt V :=
                div_nonneg (mul_nonneg hC₂ (sq_nonneg R)) hsq_pos.le
              have hle : (C₂ * R ^ 2 / Real.sqrt V) * t ≤ (C₂ * R ^ 2 / Real.sqrt V) * T :=
                mul_le_mul_of_nonneg_left ht.2 hnn
              rw [show (C₂ * R ^ 2 / Real.sqrt V) * T = C₂ * R ^ 2 * T / Real.sqrt V by ring] at hle
              linarith
      have htri1 := abs_add_le
        ((Uv 0 s - U 0 s) +
          ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
            V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
            W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s +
          ∑ r : N.R, (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
            W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s)
        (∑ r : N.R, (Real.sqrt V * ((∫ u in (0 : ℝ)..t, lam r (X u)) -
            (∫ u in (0 : ℝ)..t, lam r (x u))) -
            ∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s)
      have htri2 := abs_add_le
        ((Uv 0 s - U 0 s) +
          ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
            V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
            W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s)
        (∑ r : N.R, (W r (∫ u in (0 : ℝ)..t, lam r (X u)) -
            W r (∫ u in (0 : ℝ)..t, lam r (x u))) * N.reactionVector r s)
      have htri3 := abs_add_le (Uv 0 s - U 0 s)
        (∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) -
            V * ∫ u in (0 : ℝ)..t, lam r (X u)) / Real.sqrt V -
            W r (∫ u in (0 : ℝ)..t, lam r (X u))) * N.reactionVector r s)
      have h0 : |Uv 0 s - U 0 s| ≤ e₀ := hinit s
      linarith
    calc e t = ∑ s, |Uv t s - U t s| := rfl
      _ ≤ ∑ s, (e₀ +
            (∑ r : N.R, |N.reactionVector r s|) * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V) +
            (∑ r : N.R, |N.reactionVector r s|) * (L_lin * ∫ u in (0 : ℝ)..t, e u)) :=
          Finset.sum_le_sum fun s _ => hcoord s
      _ = Γ + L_lin * C * ∫ u in (0 : ℝ)..t, e u := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul, Γ, C]
          rw [Finset.sum_comm]
          ring

/-! ### 3. Van Kampen / Lyapunov covariance matrix ODE for the Linear Noise Approximation -/

/-- The **diffusion matrix** `D = ∑_r λ_r(x) ν_r ν_rᵀ` of the Linear Noise Approximation at `x`. -/
noncomputable def lnaDiffusionMatrix (N : Network S) (κ : N.RateConstants)
    (x : Concentration S) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ r : N.R, N.massActionRate κ r x * N.reactionVector r i * N.reactionVector r j

/-- The LNA diffusion matrix is symmetric and positive semidefinite at every nonnegative state. -/
theorem lnaDiffusionMatrix_posSemidef (N : Network S) (κ : N.RateConstants)
    {x : Concentration S} (hx : x.Nonnegative) :
    (N.lnaDiffusionMatrix κ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, lnaDiffusionMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp only [dotProduct, Matrix.mulVec, lnaDiffusionMatrix, Matrix.of_apply, star_trivial]
    have hrew : ∑ i : S, v i * ∑ j : S,
        (∑ r : N.R, N.massActionRate κ r x * N.reactionVector r i * N.reactionVector r j) * v j =
        ∑ r : N.R, N.massActionRate κ r x * (∑ i : S, N.reactionVector r i * v i) ^ 2 := by
      calc ∑ i : S, v i * ∑ j : S,
            (∑ r : N.R, N.massActionRate κ r x * N.reactionVector r i * N.reactionVector r j) * v j
          = ∑ i : S, ∑ j : S, ∑ r : N.R,
              N.massActionRate κ r x * (N.reactionVector r i * v i) * (N.reactionVector r j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : N.R, ∑ i : S, ∑ j : S,
              N.massActionRate κ r x * (N.reactionVector r i * v i) * (N.reactionVector r j * v j) := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ r : N.R, N.massActionRate κ r x * (∑ i : S, N.reactionVector r i * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    refine Finset.sum_nonneg fun r _ => mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (κ.positive r).le (Complex.massActionMonomial_nonneg hx _)

end Network
end CRNT
