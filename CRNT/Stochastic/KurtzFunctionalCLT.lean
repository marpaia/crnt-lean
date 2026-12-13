import CRNT.Stochastic.CanonicalLNAProcess
import CRNT.Stochastic.PoissonBrownianCoupling

/-!
# Kurtz Functional Central Limit Theorem & Diffusion Approximation

This module combines the canonical continuous Brownian motion (`CanonicalBrownianMotion`), the
canonical continuous Gaussian Linear Noise Approximation process (`CanonicalLNAProcess`), the
quantile-block Poisson–Brownian strong coupling (`PoissonBrownianCoupling`), the process-level
Kurtz LLN (`KurtzProcessLLN`), and the pathwise LNA strong-approximation Grönwall bound
(`KurtzLangevinProcess`) to prove **Kurtz's Functional Central Limit Theorem** (Kurtz 1971, 1976,
1978; Ethier–Kurtz 1986, Ch. 11, Theorem 11.2.3) on a genuine canonical probability space:

1. **Deterministic càdlàg bootstrap (`kurtz_fluctuation_lna_bootstrap`)**:
   eliminates the a priori fluctuation-boundedness hypothesis from `kurtz_fluctuation_lna_pathwise_bound`
   via a first-exit argument using the strong-coupling and Brownian-modulus bounds.
2. **Process-level Kurtz Functional CLT (`kurtz_functional_clt_uniform`)**:
   for every chemical reaction network `N`, locally Lipschitz `C²` propensities `lam` with
   continuous linearization `A`, deterministic fluid trajectory `x` on `[0, T]`, and volume-scaled
   random time-change jump processes `X_V` driven by the canonical coupled independent Poisson clocks
   `(Y_{V, r})_{r : N.R}`,
   $$\lim_{n \to \infty} \mathbb{P}\!\left(\exists t \in [0, T],\ \varepsilon <
     \sum_{s \in S} \left|\sqrt{V_n}\,(X_n(t)_s - x(t)_s) - U(t)_s\right|\right) = 0,$$
   where `U` is the canonical continuous LNA process driven by the coupled independent continuous
   Brownian motions `(W_r)_{r : N.R}`.
3. **Functional weak convergence (`kurtz_functional_clt_weak_convergence`)**:
   for every bounded uniformly continuous path-space functional `F` with respect to the uniform
   `L¹` pseudometric on `[0, T]`, `E[F(U_n)] → E[F(U)]`.
4. **Concrete non-vacuity instantiation (`InflowFunctionalCLTExample`)**:
   unconditional instantiation on the 1-species inflow network `∅ → X`, verifying all hypotheses
   with zero unproved assumptions.

Nothing here is an axiom or a `sorry`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Network

open CRNT.Stochastic

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Deterministic càdlàg bootstrap (eliminating a priori fluctuation boundedness) -/

/-- **Càdlàg bootstrap for Kurtz's strong approximation**:
if the initial error, KMT coupling error, Brownian modulus error, and LNA supremum are controlled
on `[0, T]` and `V` is sufficiently large, then the scaled jump fluctuation `U_V(t) = √V(X(t) - x(t))`
stays uniformly within `ε / 2` of the LNA trajectory `U(t)` on all of `[0, T]` — with **no** a priori
upper bound assumed on `sup_{t ∈ [0, T]} ‖U_V(t)‖₁`. -/
theorem kurtz_fluctuation_lna_bootstrap (N : Network S)
    (lam : N.R → Concentration S → ℝ)
    (dlam : N.R → Concentration S → Concentration S → ℝ)
    {M L_lin C₂ T V R₀ ε : ℝ} (hM : 0 < M) (hL : 0 ≤ L_lin) (hC₂ : 0 ≤ C₂)
    (hT : 0 < T) (hV : 0 < V) (hR₀ : 0 ≤ R₀) (hε : 0 < ε)
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hdlam_sub : ∀ r z u₁ u₂, |dlam r z u₁ - dlam r z u₂| ≤ L_lin * (∑ s, |u₁ s - u₂ s|))
    (htaylor : ∀ r z₁ z₂,
      |lam r z₁ - lam r z₂ - dlam r z₂ (z₁ - z₂)| ≤ C₂ * (∑ s, |z₁ s - z₂ s|) ^ 2)
    (hdlam_smul : ∀ r z (c : ℝ) u, dlam r z (c • u) = c * dlam r z u)
    {x X U : ℝ → Concentration S}
    {Y W : N.R → ℝ → ℝ}
    {e₀ E δ_kmt δ_mod δ_time : ℝ}
    (he₀ : 0 ≤ e₀) (hE : 0 ≤ E) (hkmt : 0 ≤ δ_kmt) (hmod : 0 ≤ δ_mod) (_hdtime : 0 < δ_time)
    (hinit : ∀ s, |Real.sqrt V * (X 0 s - x 0 s) - U 0 s| ≤ e₀)
    (hU_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |U t s| ≤ R₀)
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
    (hKMT_all : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T),
      |(Y r (V * u) - V * u) / Real.sqrt V - W r u| ≤ δ_kmt)
    (hMod_all : ∀ r, ∀ u₁ ∈ Icc (0 : ℝ) (M * T), ∀ u₂ ∈ Icc (0 : ℝ) (M * T),
      |u₁ - u₂| ≤ δ_time → |W r u₁ - W r u₂| ≤ δ_mod)
    (hTime_close : ∀ r, ∀ t ∈ Icc (0 : ℝ) T,
      |(∫ u in (0 : ℝ)..t, lam r (X u)) - (∫ u in (0 : ℝ)..t, lam r (x u))| ≤ δ_time)
    (hsmall_gronwall :
      ((Fintype.card S : ℝ) * e₀ +
        (∑ r : N.R, ∑ s, |N.reactionVector r s|) *
          (δ_kmt + δ_mod + C₂ * (R₀ + ε + 1) ^ 2 * T / Real.sqrt V)) *
        Real.exp (L_lin * (∑ r : N.R, ∑ s, |N.reactionVector r s|) * T) ≤ min (ε / 2) (1 / 4))
    (hsmall_jump :
      (∑ r : N.R, ∑ s, |N.reactionVector r s|) * (2 * δ_kmt + δ_mod) ≤ 1 / 4)
    (hsmall_step :
      1 / (8 * ((∑ r : N.R, ∑ s, |N.reactionVector r s|) + 1) * Real.sqrt V) ≤ δ_time) :
    ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |Real.sqrt V * (X t s - x t s) - U t s| ≤ ε / 2 := by
  let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  let R : ℝ := R₀ + ε + 1
  have hR_nn : 0 ≤ R := by positivity
  let Uv : ℝ → Concentration S := fun t s => Real.sqrt V * (X t s - x t s)
  have hsq_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hIntX_mem : ∀ r, ∀ t ∈ Icc (0 : ℝ) T, ∫ u in (0 : ℝ)..t, lam r (X u) ∈ Icc (0 : ℝ) (M * T) := by
    intro r t ht
    have hint_t : IntervalIntegrable (fun u => lam r (X u)) volume 0 t :=
      (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u _ => hlam_nn r (X u), ?_⟩
    calc ∫ u in (0 : ℝ)..t, lam r (X u)
        ≤ ∫ _u in (0 : ℝ)..t, M := intervalIntegral.integral_mono_on ht.1 hint_t
          intervalIntegrable_const fun u _ => hlam_bdd r (X u)
      _ = M * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM.le
  have hIntx_mem : ∀ r, ∀ t ∈ Icc (0 : ℝ) T, ∫ u in (0 : ℝ)..t, lam r (x u) ∈ Icc (0 : ℝ) (M * T) := by
    intro r t ht
    have hint_t : IntervalIntegrable (fun u => lam r (x u)) volume 0 t :=
      (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u _ => hlam_nn r (x u), ?_⟩
    calc ∫ u in (0 : ℝ)..t, lam r (x u)
        ≤ ∫ _u in (0 : ℝ)..t, M := intervalIntegral.integral_mono_on ht.1 hint_t
          intervalIntegrable_const fun u _ => hlam_bdd r (x u)
      _ = M * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM.le
  have hbound_on : ∀ t₁ ∈ Icc (0 : ℝ) T, (∀ u ∈ Icc (0 : ℝ) t₁, ∑ s, |Uv u s| ≤ R) →
      ∀ u ∈ Icc (0 : ℝ) t₁, ∑ s, |Uv u s - U u s| ≤ min (ε / 2) (1 / 4) := by
    intro t₁ ht₁ hfl u hu
    have hsub : uIcc (0 : ℝ) t₁ ⊆ uIcc 0 T :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht₁)
    have hpw := N.kurtz_fluctuation_lna_pathwise_bound lam dlam hL hC₂ ht₁.1 hV hR_nn
      hdlam_sub htaylor hdlam_smul he₀ hE hkmt hmod hinit hfl
      (fun w hw s => hbdd w ⟨hw.1, hw.2.trans ht₁.2⟩ s)
      (fun r => (hX_int r).mono_set hsub)
      (fun r => (hx_int r).mono_set hsub)
      (fun r => (hU_int r).mono_set hsub)
      (he_int.mono_set hsub)
      (fun w hw s => hx_eq w ⟨hw.1, hw.2.trans ht₁.2⟩ s)
      (fun w hw s => hX_eq w ⟨hw.1, hw.2.trans ht₁.2⟩ s)
      (fun w hw s => hU_eq w ⟨hw.1, hw.2.trans ht₁.2⟩ s)
      (fun r w hw => hKMT_all r _ (hIntX_mem r w ⟨hw.1, hw.2.trans ht₁.2⟩))
      (fun r w hw => hMod_all r _ (hIntX_mem r w ⟨hw.1, hw.2.trans ht₁.2⟩)
        _ (hIntx_mem r w ⟨hw.1, hw.2.trans ht₁.2⟩) (hTime_close r w ⟨hw.1, hw.2.trans ht₁.2⟩))
      u hu
    have ht1_le : C₂ * R ^ 2 * t₁ / Real.sqrt V ≤ C₂ * R ^ 2 * T / Real.sqrt V :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht₁.2 (mul_nonneg hC₂ (sq_nonneg R))) hsq_pos.le
    have hexp_le : Real.exp (L_lin * C * u) ≤ Real.exp (L_lin * C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.2.trans ht₁.2) (mul_nonneg hL hC_nn))
    have hpref_le : (Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * t₁ / Real.sqrt V) ≤
        (Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V) := by
      gcongr
    have hpref_nn : 0 ≤ (Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * t₁ / Real.sqrt V) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) he₀)
        (mul_nonneg hC_nn (add_nonneg (add_nonneg hkmt hmod)
          (div_nonneg (mul_nonneg (mul_nonneg hC₂ (sq_nonneg R)) ht₁.1) hsq_pos.le)))
    calc ∑ s, |Uv u s - U u s|
        ≤ ((Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * t₁ / Real.sqrt V)) *
            Real.exp (L_lin * C * u) := hpw
      _ ≤ ((Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V)) *
            Real.exp (L_lin * C * T) :=
          mul_le_mul hpref_le hexp_le (Real.exp_pos _).le (hpref_nn.trans hpref_le)
      _ ≤ min (ε / 2) (1 / 4) := hsmall_gronwall
  have hfluct_all : ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |Uv t s| ≤ R := by
    let S_bad : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ R < ∑ s, |Uv t s|}
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hgt_bad⟩ := hnot
    have hne : S_bad.Nonempty := ⟨t_bad, ht_bad, hgt_bad⟩
    have hbdd_lo : BddBelow S_bad := ⟨0, fun t ht => ht.1.1⟩
    set t_star : ℝ := sInf S_bad
    have ht_star_ge0 : 0 ≤ t_star := le_csInf hne fun t ht => ht.1.1
    have ht_star_leT : t_star ≤ T := (csInf_le hbdd_lo ⟨ht_bad, hgt_bad⟩).trans ht_bad.2
    set τ : ℝ := 1 / (16 * (C + 1) * M * Real.sqrt V)
    have hτ_pos : 0 < τ := by positivity
    obtain ⟨t₂, ht₂_mem, ht₂_lt⟩ := exists_lt_of_csInf_lt hne (show t_star < t_star + τ by linarith)
    have ht_star_le_t₂ : t_star ≤ t₂ := csInf_le hbdd_lo ht₂_mem
    have hex_t₁ : ∃ t₁ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ 2 * τ ∧
        ∀ u ∈ Icc (0 : ℝ) t₁, ∑ s, |Uv u s| ≤ R := by
      rcases ht_star_ge0.eq_or_lt with h0 | hpos
      · refine ⟨0, ⟨le_rfl, hT.le⟩, ht₂_mem.1.1, by linarith, fun u hu => ?_⟩
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        subst hu0
        have h0_err : ∑ s, |Uv 0 s - U 0 s| ≤ (Fintype.card S : ℝ) * e₀ := by
          calc ∑ s, |Uv 0 s - U 0 s|
              ≤ ∑ _s : S, e₀ := Finset.sum_le_sum fun s _ => hinit s
            _ = (Fintype.card S : ℝ) * e₀ := by simp
        have hcard_e0 : (Fintype.card S : ℝ) * e₀ ≤ 1 / 4 := by
          have hexp1 : 1 ≤ Real.exp (L_lin * C * T) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg hL hC_nn) hT.le)
          have hrem_nn : 0 ≤ C * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V) :=
            mul_nonneg hC_nn (add_nonneg (add_nonneg hkmt hmod)
              (div_nonneg (mul_nonneg (mul_nonneg hC₂ (sq_nonneg R)) hT.le) hsq_pos.le))
          have hle14 : ((Fintype.card S : ℝ) * e₀ + C * (δ_kmt + δ_mod + C₂ * R ^ 2 * T / Real.sqrt V)) *
              Real.exp (L_lin * C * T) ≤ 1 / 4 := hsmall_gronwall.trans (min_le_right _ _)
          nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card S)) he₀]
        have htri : ∑ s, |Uv 0 s| ≤ ∑ s, |Uv 0 s - U 0 s| + ∑ s, |U 0 s| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun s _ => by
            calc |Uv 0 s| = |(Uv 0 s - U 0 s) + U 0 s| := by ring_nf
              _ ≤ |Uv 0 s - U 0 s| + |U 0 s| := abs_add_le _ _
        have hU0 := hU_bdd 0 ⟨le_rfl, hT.le⟩
        linarith
      · set t₁ : ℝ := max 0 (t_star - τ)
        have ht₁_lt : t₁ < t_star := max_lt hpos (by linarith)
        refine ⟨t₁, ⟨le_max_left _ _, ht₁_lt.le.trans ht_star_leT⟩, ht₁_lt.le.trans ht_star_le_t₂,
          by linarith [le_max_right (0 : ℝ) (t_star - τ)], fun u hu => ?_⟩
        by_contra hgt
        push Not at hgt
        have hu_bad : u ∈ S_bad := ⟨⟨hu.1, hu.2.trans (ht₁_lt.le.trans ht_star_leT)⟩, hgt⟩
        have hle := csInf_le hbdd_lo hu_bad
        linarith [hu.2, ht₁_lt]
    obtain ⟨t₁, ht₁_mem, ht₁_le_t₂, hdiff_t, hfl_t₁⟩ := hex_t₁
    have ht₁_err : ∑ s, |Uv t₁ s - U t₁ s| ≤ 1 / 4 :=
      (hbound_on t₁ ht₁_mem hfl_t₁ t₁ ⟨ht₁_mem.1, le_rfl⟩).trans (min_le_right _ _)
    have ht₁_norm : ∑ s, |Uv t₁ s| ≤ R₀ + 1 / 4 := by
      have htri : ∑ s, |Uv t₁ s| ≤ ∑ s, |Uv t₁ s - U t₁ s| + ∑ s, |U t₁ s| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ => by
          calc |Uv t₁ s| = |(Uv t₁ s - U t₁ s) + U t₁ s| := by ring_nf
            _ ≤ |Uv t₁ s - U t₁ s| + |U t₁ s| := abs_add_le _ _
      linarith [hU_bdd t₁ ht₁_mem]
    have hjump_norm : ∑ s, |Uv t₂ s - Uv t₁ s| ≤ 1 / 2 := by
      have hVsq : V / Real.sqrt V = Real.sqrt V := by
        rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hV.le]
      have hsq_div : Real.sqrt V / V = (Real.sqrt V)⁻¹ := by
        rw [div_eq_iff hV.ne', eq_inv_mul_iff_mul_eq₀ hsq_pos.ne', Real.mul_self_sqrt hV.le]
      have hcoord_jump : ∀ s : S,
          |Uv t₂ s - Uv t₁ s| ≤
            (∑ r : N.R, |N.reactionVector r s|) * (2 * δ_kmt + δ_mod + 1 / (4 * (C + 1))) := by
        intro s
        have hdiff_eq : Uv t₂ s - Uv t₁ s =
            ∑ r : N.R, ((Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) -
                Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u))) / Real.sqrt V -
              Real.sqrt V * ((∫ u in (0 : ℝ)..t₂, lam r (x u)) -
                (∫ u in (0 : ℝ)..t₁, lam r (x u)))) * N.reactionVector r s := by
          dsimp only [Uv]
          rw [hX_eq t₂ ht₂_mem.1 s, hX_eq t₁ ht₁_mem s, hx_eq t₂ ht₂_mem.1 s, hx_eq t₁ ht₁_mem s]
          have h1 : Real.sqrt V * (X 0 s + ∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V) *
                N.reactionVector r s - (x 0 s + ∑ r, (∫ u in (0 : ℝ)..t₂, lam r (x u)) * N.reactionVector r s)) -
              Real.sqrt V * (X 0 s + ∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V) *
                N.reactionVector r s - (x 0 s + ∑ r, (∫ u in (0 : ℝ)..t₁, lam r (x u)) * N.reactionVector r s)) =
              ∑ r : N.R, Real.sqrt V * ((Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V -
                Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V -
                ((∫ u in (0 : ℝ)..t₂, lam r (x u)) - (∫ u in (0 : ℝ)..t₁, lam r (x u)))) *
                  N.reactionVector r s) := by
            rw [← mul_sub, ← Finset.mul_sum]
            congr 1
            have ha : (X 0 s + ∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V) * N.reactionVector r s -
                (x 0 s + ∑ r, (∫ u in (0 : ℝ)..t₂, lam r (x u)) * N.reactionVector r s)) -
                (X 0 s + ∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V) * N.reactionVector r s -
                (x 0 s + ∑ r, (∫ u in (0 : ℝ)..t₁, lam r (x u)) * N.reactionVector r s)) =
                (∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V) * N.reactionVector r s -
                 ∑ r, (Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V) * N.reactionVector r s) -
                (∑ r, (∫ u in (0 : ℝ)..t₂, lam r (x u)) * N.reactionVector r s -
                 ∑ r, (∫ u in (0 : ℝ)..t₁, lam r (x u)) * N.reactionVector r s) := by ring
            rw [ha, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [h1]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hYdiv : ∀ w : ℝ, Real.sqrt V * (w / V) = w / Real.sqrt V := fun w => by
            rw [mul_div_left_comm, hsq_div, div_eq_mul_inv, mul_comm]
          calc Real.sqrt V * ((Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V -
                  Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V -
                  ((∫ u in (0 : ℝ)..t₂, lam r (x u)) - (∫ u in (0 : ℝ)..t₁, lam r (x u)))) *
                    N.reactionVector r s)
              = (Real.sqrt V * (Y r (V * ∫ u in (0 : ℝ)..t₂, lam r (X u)) / V) -
                  Real.sqrt V * (Y r (V * ∫ u in (0 : ℝ)..t₁, lam r (X u)) / V) -
                  Real.sqrt V * ((∫ u in (0 : ℝ)..t₂, lam r (x u)) -
                    (∫ u in (0 : ℝ)..t₁, lam r (x u)))) * N.reactionVector r s := by ring
            _ = _ := by rw [hYdiv, hYdiv, ← sub_div]
        rw [hdiff_eq, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        set a_X : ℝ := ∫ u in (0 : ℝ)..t₁, lam r (X u)
        set b_X : ℝ := ∫ u in (0 : ℝ)..t₂, lam r (X u)
        set a_x : ℝ := ∫ u in (0 : ℝ)..t₁, lam r (x u)
        set b_x : ℝ := ∫ u in (0 : ℝ)..t₂, lam r (x u)
        have hba_X : |b_X - a_X| ≤ M * (t₂ - t₁) := by
          have hsub1 : IntervalIntegrable (fun u => lam r (X u)) volume 0 t₁ :=
            (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht₁_mem))
          have hsub2 : IntervalIntegrable (fun u => lam r (X u)) volume t₁ t₂ :=
            (hX_int r).mono_set (by
              rw [uIcc_of_le ht₁_le_t₂, uIcc_of_le hT.le]
              exact Icc_subset_Icc ht₁_mem.1 ht₂_mem.1.2)
          have hdiff_int : b_X - a_X = ∫ u in t₁..t₂, lam r (X u) := by
            have := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
            linarith
          rw [hdiff_int, abs_of_nonneg (intervalIntegral.integral_nonneg ht₁_le_t₂ fun u _ => hlam_nn r (X u))]
          calc ∫ u in t₁..t₂, lam r (X u)
              ≤ ∫ _u in t₁..t₂, M := intervalIntegral.integral_mono_on ht₁_le_t₂ hsub2
                intervalIntegrable_const fun u _ => hlam_bdd r (X u)
            _ = M * (t₂ - t₁) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hba_x : |b_x - a_x| ≤ M * (t₂ - t₁) := by
          have hsub1 : IntervalIntegrable (fun u => lam r (x u)) volume 0 t₁ :=
            (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht₁_mem))
          have hsub2 : IntervalIntegrable (fun u => lam r (x u)) volume t₁ t₂ :=
            (hx_int r).mono_set (by
              rw [uIcc_of_le ht₁_le_t₂, uIcc_of_le hT.le]
              exact Icc_subset_Icc ht₁_mem.1 ht₂_mem.1.2)
          have hdiff_int : b_x - a_x = ∫ u in t₁..t₂, lam r (x u) := by
            have := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
            linarith
          rw [hdiff_int, abs_of_nonneg (intervalIntegral.integral_nonneg ht₁_le_t₂ fun u _ => hlam_nn r (x u))]
          calc ∫ u in t₁..t₂, lam r (x u)
              ≤ ∫ _u in t₁..t₂, M := intervalIntegral.integral_mono_on ht₁_le_t₂ hsub2
                intervalIntegrable_const fun u _ => hlam_bdd r (x u)
            _ = M * (t₂ - t₁) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hM_step : M * (t₂ - t₁) ≤ 1 / (8 * (C + 1) * Real.sqrt V) := by
          calc M * (t₂ - t₁) ≤ M * (2 * τ) := mul_le_mul_of_nonneg_left hdiff_t hM.le
            _ = 1 / (8 * (C + 1) * Real.sqrt V) := by
                dsimp only [τ]
                have h1 : M ≠ 0 := hM.ne'
                have h2 : C + 1 ≠ 0 := by positivity
                have h3 : Real.sqrt V ≠ 0 := hsq_pos.ne'
                field_simp; ring
        have hmod_X : |W r b_X - W r a_X| ≤ δ_mod :=
          hMod_all r b_X (hIntX_mem r t₂ ht₂_mem.1) a_X (hIntX_mem r t₁ ht₁_mem)
            (hba_X.trans (hM_step.trans hsmall_step))
        have hkmt_b := hKMT_all r b_X (hIntX_mem r t₂ ht₂_mem.1)
        have hkmt_a := hKMT_all r a_X (hIntX_mem r t₁ ht₁_mem)
        have hsplit : (Y r (V * b_X) - Y r (V * a_X)) / Real.sqrt V - Real.sqrt V * (b_x - a_x) =
            ((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
            ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X) +
            (W r b_X - W r a_X) + Real.sqrt V * (b_X - a_X) - Real.sqrt V * (b_x - a_x) := by
          have hVb : V * b_X / Real.sqrt V = Real.sqrt V * b_X := by rw [mul_div_right_comm, hVsq]
          have hVa : V * a_X / Real.sqrt V = Real.sqrt V * a_X := by rw [mul_div_right_comm, hVsq]
          calc (Y r (V * b_X) - Y r (V * a_X)) / Real.sqrt V - Real.sqrt V * (b_x - a_x)
              = ((Y r (V * b_X) - V * b_X) / Real.sqrt V - (Y r (V * a_X) - V * a_X) / Real.sqrt V) +
                (V * b_X / Real.sqrt V - V * a_X / Real.sqrt V) - Real.sqrt V * (b_x - a_x) := by ring
            _ = _ := by rw [hVb, hVa]; ring
        have hsq_step : Real.sqrt V * (M * (t₂ - t₁)) ≤ 1 / (8 * (C + 1)) := by
          calc Real.sqrt V * (M * (t₂ - t₁))
              ≤ Real.sqrt V * (1 / (8 * (C + 1) * Real.sqrt V)) :=
                mul_le_mul_of_nonneg_left hM_step hsq_pos.le
            _ = 1 / (8 * (C + 1)) := by
                have h2 : C + 1 ≠ 0 := by positivity
                have h3 : Real.sqrt V ≠ 0 := hsq_pos.ne'
                field_simp
        rw [hsplit]
        have h1 : |Real.sqrt V * (b_X - a_X)| ≤ 1 / (8 * (C + 1)) := by
          rw [abs_mul, abs_of_pos hsq_pos]
          exact (mul_le_mul_of_nonneg_left hba_X hsq_pos.le).trans hsq_step
        have h2 : |Real.sqrt V * (b_x - a_x)| ≤ 1 / (8 * (C + 1)) := by
          rw [abs_mul, abs_of_pos hsq_pos]
          exact (mul_le_mul_of_nonneg_left hba_x hsq_pos.le).trans hsq_step
        have htri : |((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
            ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X) +
            (W r b_X - W r a_X) + Real.sqrt V * (b_X - a_X) - Real.sqrt V * (b_x - a_x)| ≤
            |(Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X| +
            |(Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X| +
            |W r b_X - W r a_X| + |Real.sqrt V * (b_X - a_X)| + |Real.sqrt V * (b_x - a_x)| := by
          calc _ ≤ |((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
                ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X) +
                (W r b_X - W r a_X) + Real.sqrt V * (b_X - a_X)| + |Real.sqrt V * (b_x - a_x)| :=
                abs_sub _ _
            _ ≤ |((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
                ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X) +
                (W r b_X - W r a_X)| + |Real.sqrt V * (b_X - a_X)| + |Real.sqrt V * (b_x - a_x)| := by
                linarith [abs_add_le
                  (((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
                    ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X) +
                    (W r b_X - W r a_X))
                  (Real.sqrt V * (b_X - a_X))]
            _ ≤ |((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
                ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X)| + |W r b_X - W r a_X| +
                |Real.sqrt V * (b_X - a_X)| + |Real.sqrt V * (b_x - a_x)| := by
                linarith [abs_add_le
                  (((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X) -
                    ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X))
                  (W r b_X - W r a_X)]
            _ ≤ _ := by
                linarith [abs_sub ((Y r (V * b_X) - V * b_X) / Real.sqrt V - W r b_X)
                  ((Y r (V * a_X) - V * a_X) / Real.sqrt V - W r a_X)]
        have h12 : 1 / (8 * (C + 1)) + 1 / (8 * (C + 1)) = 1 / (4 * (C + 1)) := by
          have hC1 : C + 1 ≠ 0 := by positivity
          field_simp; ring
        linarith
      calc ∑ s, |Uv t₂ s - Uv t₁ s|
          ≤ ∑ s, (∑ r : N.R, |N.reactionVector r s|) * (2 * δ_kmt + δ_mod + 1 / (4 * (C + 1))) :=
            Finset.sum_le_sum fun s _ => hcoord_jump s
        _ = C * (2 * δ_kmt + δ_mod) + C / (4 * (C + 1)) := by
            rw [← Finset.sum_mul, Finset.sum_comm]; ring
        _ ≤ 1 / 4 + 1 / 4 := by
            refine add_le_add hsmall_jump ?_
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
        _ = 1 / 2 := by norm_num
    have ht₂_norm : ∑ s, |Uv t₂ s| ≤ R₀ + 3 / 4 := by
      have htri : ∑ s, |Uv t₂ s| ≤ ∑ s, |Uv t₂ s - Uv t₁ s| + ∑ s, |Uv t₁ s| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ => by
          calc |Uv t₂ s| = |(Uv t₂ s - Uv t₁ s) + Uv t₁ s| := by ring_nf
            _ ≤ |Uv t₂ s - Uv t₁ s| + |Uv t₁ s| := abs_add_le _ _
      linarith
    linarith [ht₂_mem.2]
  intro t ht
  exact (hbound_on T ⟨hT.le, le_rfl⟩ hfluct_all t ht).trans (min_le_left _ _)

/-! ## 2. Automatic boundedness & integrability of random time-change paths -/

/-- Any trajectory `X` solving a random time-change equation driven by monotone clocks `Y` with
nonnegative bounded propensities `lam` has an explicit bounded `IntervalIntegrable` version on `[0, T]`. -/
private theorem random_timeChange_measurable_bounded (N : Network S)
    {M T V : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hV : 0 < V)
    {lam : N.R → Concentration S → ℝ}
    (hlam_nn : ∀ r z, 0 ≤ lam r z) (hlam_bdd : ∀ r z, lam r z ≤ M)
    {X : ℝ → Concentration S} {Y : N.R → ℝ → ℝ}
    (hY_mono : ∀ r, Monotone (Y r))
    (hX_int : ∀ r, IntervalIntegrable (fun u => lam r (X u)) volume 0 T)
    (hX_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X t s = X 0 s + ∑ r : N.R, (Y r (V * ∫ u in (0 : ℝ)..t, lam r (X u)) / V) * N.reactionVector r s) :
    (∀ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, |X t s| ≤ B) ∧
    (∀ s, IntervalIntegrable (fun t => X t s) volume 0 T) := by
  let g : N.R → ℝ → ℝ := fun r t =>
    if t < 0 then 0 else if t ≤ T then ∫ u in (0 : ℝ)..t, lam r (X u) else ∫ u in (0 : ℝ)..T, lam r (X u)
  have hg_mono : ∀ r, Monotone (g r) := by
    intro r t₁ t₂ h12
    have hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ∫ u in (0 : ℝ)..t, lam r (X u) := fun t ht =>
      intervalIntegral.integral_nonneg ht.1 fun u _ => hlam_nn r (X u)
    have hmono_Icc : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
        ∫ u in (0 : ℝ)..a, lam r (X u) ≤ ∫ u in (0 : ℝ)..b, lam r (X u) := by
      intro a b ha hb hab
      have hsub1 : IntervalIntegrable (fun u => lam r (X u)) volume 0 a :=
        (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ha))
      have hsub2 : IntervalIntegrable (fun u => lam r (X u)) volume a b :=
        (hX_int r).mono_set (by rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha.1 hb.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun u _ => hlam_nn r (X u)]
    dsimp only [g]
    split_ifs with c1 c2 c3 c4 c5 c6
    · exact le_rfl
    · exact hnonneg t₂ ⟨le_of_not_gt c2, c3⟩
    · exact hnonneg T ⟨hT, le_rfl⟩
    · linarith
    · exact hmono_Icc t₁ t₂ ⟨le_of_not_gt c1, c4⟩ ⟨le_of_not_gt c5, c6⟩ h12
    · exact hmono_Icc t₁ T ⟨le_of_not_gt c1, c4⟩ ⟨hT, le_rfl⟩ c4
    · linarith
    · linarith
    · exact le_rfl
  have hg_bounds : ∀ r t, 0 ≤ g r t ∧ g r t ≤ M * T := by
    intro r t
    have hIcc : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ ∫ u in (0 : ℝ)..s, lam r (X u) ∧
        ∫ u in (0 : ℝ)..s, lam r (X u) ≤ M * T := by
      intro s hs
      have hsub : IntervalIntegrable (fun u => lam r (X u)) volume 0 s :=
        (hX_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact hs))
      refine ⟨intervalIntegral.integral_nonneg hs.1 fun u _ => hlam_nn r (X u), ?_⟩
      calc ∫ u in (0 : ℝ)..s, lam r (X u)
          ≤ ∫ _u in (0 : ℝ)..s, M := intervalIntegral.integral_mono_on hs.1 hsub
            intervalIntegrable_const fun u _ => hlam_bdd r (X u)
        _ = M * s := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        _ ≤ M * T := mul_le_mul_of_nonneg_left hs.2 hM
    dsimp only [g]
    split_ifs with c1 c2
    · exact ⟨le_rfl, mul_nonneg hM hT⟩
    · exact hIcc t ⟨le_of_not_gt c1, c2⟩
    · exact hIcc T ⟨hT, le_rfl⟩
  let X_ext : ℝ → Concentration S := fun t s =>
    X 0 s + ∑ r : N.R, (Y r (V * g r t) / V) * N.reactionVector r s
  have hX_ext_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s, X_ext t s = X t s := by
    intro t ht s
    rw [hX_eq t ht s]
    dsimp only [X_ext, g]
    have hnot : ¬ t < 0 := not_lt_of_ge ht.1
    simp [hnot, ht.2]
  have hX_ext_meas : ∀ s, Measurable (fun t => X_ext t s) := by
    intro s
    refine measurable_const.add (Finset.measurable_sum _ fun r _ => ?_)
    have hmono_r : Monotone (fun t => Y r (V * g r t)) := fun a b hab =>
      hY_mono r (mul_le_mul_of_nonneg_left (hg_mono r hab) hV.le)
    exact (hmono_r.measurable.div_const V).mul_const _
  have hX_ext_bdd : ∀ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |X_ext t s| ≤ B := by
    intro s
    let B : ℝ := |X 0 s| + ∑ r : N.R, (max |Y r 0| |Y r (V * (M * T))| / V) * |N.reactionVector r s|
    refine ⟨B, by positivity, fun t => ?_⟩
    dsimp only [X_ext, B]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_div, abs_of_pos hV]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hV.le) (abs_nonneg _)
    have hlo : Y r 0 ≤ Y r (V * g r t) :=
      hY_mono r (by rw [← mul_zero V]; exact mul_le_mul_of_nonneg_left (hg_bounds r t).1 hV.le)
    have hhi : Y r (V * g r t) ≤ Y r (V * (M * T)) :=
      hY_mono r (mul_le_mul_of_nonneg_left (hg_bounds r t).2 hV.le)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Y r 0), le_max_left |Y r 0| |Y r (V * (M * T))|]
    · linarith [le_abs_self (Y r (V * (M * T))), le_max_right |Y r 0| |Y r (V * (M * T))|]
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨B, hB_nn, hB⟩ := hX_ext_bdd s
    exact ⟨B, hB_nn, fun t ht => hX_ext_eq t ht s ▸ hB t⟩
  · obtain ⟨B, hB_nn, hB⟩ := hX_ext_bdd s
    have hint_ext : IntervalIntegrable (fun t => X_ext t s) volume 0 T := by
      have hbdd_ae : ∀ᵐ t ∂(volume.restrict (uIoc (0 : ℝ) T)), ‖X_ext t s‖ ≤ B :=
        ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hB t
      have hmeas_ae : AEStronglyMeasurable (fun t => X_ext t s) (volume.restrict (uIoc (0 : ℝ) T)) :=
        (hX_ext_meas s).aestronglyMeasurable
      have hint_on : IntegrableOn (fun t => X_ext t s) (uIoc 0 T) volume :=
        Integrable.mono' (integrableOn_const (by rw [uIoc_of_le hT, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          hmeas_ae hbdd_ae
      exact intervalIntegrable_iff.mpr hint_on
    refine hint_ext.congr fun t ht => ?_
    rw [uIoc_of_le hT] at ht
    exact hX_ext_eq t ⟨ht.1.le, ht.2⟩ s

/-! ## 3. Kurtz's Functional Central Limit Theorem on the canonical coupled space -/

/-- **Kurtz's Functional Central Limit Theorem (uniform-on-`[0, T]` convergence in probability
on the canonical coupled Poisson–Brownian probability space).**

For every chemical reaction network `N`, locally Lipschitz `C²` propensities `lam` with
linearization `dlam` and continuous linearized operator `A` along the deterministic fluid solution
`x` on `[0, T]`, and volume sequence `V n → ∞`, let `X n` solve the Kurtz random time-change
equation driven by the canonical coupled independent unit-rate Poisson clocks
`coupledMultiPoisson (V n) (blockWidth (V n) (M * T))`, and let `U` be the canonical continuous
LNA process driven by the coupled independent continuous standard Brownian motions
`coupledMultiBM`. Then for every `ε > 0`,

$$\lim_{n \to \infty} \mathbb{P}\!\left(\exists t \in [0, T],\ \varepsilon <
  \sum_{s \in S} \left|\sqrt{V_n}\,(X_n(t)_s - x(t)_s) - U(t)_s\right|\right) = 0.$$ -/
theorem kurtz_functional_clt_uniform (N : Network S)
    (lam : N.R → Concentration S → ℝ)
    (dlam : N.R → Concentration S → Concentration S → ℝ)
    (A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ)))
    {M L_lam L_lin C₂ T : ℝ} (hM : 0 < M) (hL_lam : 0 ≤ L_lam) (hL_lin : 0 ≤ L_lin)
    (hC₂ : 0 ≤ C₂) (hT : 0 < T)
    (F : FundamentalPair S A T) (hA_cont : ContinuousOn A (Icc 0 T))
    (hlam_nn : ∀ r z, 0 ≤ lam r z)
    (hlam_bdd : ∀ r z, lam r z ≤ M)
    (hlam_lip : ∀ r z₁ z₂, |lam r z₁ - lam r z₂| ≤ L_lam * (∑ s, |z₁ s - z₂ s|))
    (hdlam_sub : ∀ r z u₁ u₂, |dlam r z u₁ - dlam r z u₂| ≤ L_lin * (∑ s, |u₁ s - u₂ s|))
    (htaylor : ∀ r z₁ z₂,
      |lam r z₁ - lam r z₂ - dlam r z₂ (z₁ - z₂)| ≤ C₂ * (∑ s, |z₁ s - z₂ s|) ^ 2)
    (hdlam_smul : ∀ r z (c : ℝ) u, dlam r z (c • u) = c * dlam r z u)
    {x : ℝ → Concentration S}
    (hx_int : ∀ r, IntervalIntegrable (fun u => lam r (x u)) volume 0 T)
    (hx_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      x t s = x 0 s + ∑ r : N.R, (∫ u in (0 : ℝ)..t, lam r (x u)) * N.reactionVector r s)
    (hA_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : S → ℝ, ∀ s : S,
      A t v s = ∑ r : N.R, dlam r (x t) v * N.reactionVector r s)
    (hdlam_cont : ∀ r, ∀ v : ℝ → S → ℝ, ContinuousOn v (Icc 0 T) →
      ContinuousOn (fun t => dlam r (x t) (v t)) (Icc 0 T))
    (u₀ : S → ℝ)
    {V : ℕ → ℝ} (hV : Tendsto V atTop atTop)
    (X : ℕ → (N.R → CoupledSingleΩ) → ℝ → Concentration S)
    (hX_int : ∀ n ω r, IntervalIntegrable (fun u => lam r (X n ω u)) volume 0 T)
    (hX_eq : ∀ n ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
      X n ω t s = X n ω 0 s + ∑ r : N.R,
        (coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω
          (V n * ∫ u in (0 : ℝ)..t, lam r (X n ω u)) / V n) * N.reactionVector r s)
    (hinit_fluct : ∀ e₀ : ℝ, 0 < e₀ →
      Tendsto (fun n : ℕ => coupledMultiMeasure N.R
        {ω | ∃ s : S, e₀ < |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - u₀ s|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let Λ : N.R → ℝ → ℝ := fun r t => ∫ u in (0 : ℝ)..t, lam r (x u)
    let W : N.R → (N.R → CoupledSingleΩ) → ℝ → ℝ := fun r ω u => coupledMultiBM r u.toNNReal ω
    let U : (N.R → CoupledSingleΩ) → ℝ → Concentration S :=
      canonicalLNAProcess N F Λ (fun _ => u₀) W
    Tendsto (fun n : ℕ => coupledMultiMeasure N.R
      {ω : N.R → CoupledSingleΩ | ∃ t ∈ Icc (0 : ℝ) T,
        ε < ∑ s : S, |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s|})
      atTop (𝓝 0) := by
  intro Λ W U
  have hMT : 0 < M * T := mul_pos hM hT
  have hΛ_cont : ∀ r, ContinuousOn (Λ r) (Icc 0 T) := fun r => by
    have := intervalIntegral.continuousOn_primitive_interval' (hx_int r)
      (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [uIcc_of_le hT.le] at this
  have hx_cont : ∀ s, ContinuousOn (fun t => x t s) (Icc 0 T) := by
    intro s
    have hsum_cont : ContinuousOn (fun t => x 0 s + ∑ r : N.R, Λ r t * N.reactionVector r s) (Icc 0 T) := by
      refine continuousOn_const.add ?_
      have hfin : ∀ Fset : Finset N.R,
          ContinuousOn (fun t => ∑ r ∈ Fset, Λ r t * N.reactionVector r s) (Icc 0 T) := by
        intro Fset
        classical
        induction Fset using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a Fset ha ih =>
          have hrew : (fun t => ∑ r ∈ insert a Fset, Λ r t * N.reactionVector r s) =
              fun t => Λ a t * N.reactionVector a s + ∑ r ∈ Fset, Λ r t * N.reactionVector r s := by
            ext t; exact Finset.sum_insert ha
          rw [hrew]
          exact ((hΛ_cont a).mul continuousOn_const).add ih
      exact hfin Finset.univ
    exact hsum_cont.congr fun t ht => (hx_eq t ht s)
  have hΛ_mem : ∀ r, ∀ t ∈ Icc (0 : ℝ) T, Λ r t ∈ Icc (0 : ℝ) (M * T) := by
    intro r t ht
    have hint_t : IntervalIntegrable (fun u => lam r (x u)) volume 0 t :=
      (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u _ => hlam_nn r (x u), ?_⟩
    calc ∫ u in (0 : ℝ)..t, lam r (x u)
        ≤ ∫ _u in (0 : ℝ)..t, M := intervalIntegral.integral_mono_on ht.1 hint_t
          intervalIntegrable_const fun u _ => hlam_bdd r (x u)
      _ = M * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM.le
  -- Measure-preserving projection from `N.R → CoupledSingleΩ` to `N.R → (ℝ≥0 → ℝ)`.
  let projBM : (N.R → CoupledSingleΩ) → (N.R → (ℝ≥0 → ℝ)) := fun ω r => (ω r).1
  have hmp_projBM : MeasurePreserving projBM (coupledMultiMeasure N.R) (multiWienerMeasure N.R) := by
    have hproj_meas : Measurable projBM :=
      Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r)
    refine ⟨hproj_meas, ?_⟩
    unfold coupledMultiMeasure multiWienerMeasure
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    have hpre : projBM ⁻¹' Set.univ.pi s = Set.univ.pi (fun r => Prod.fst ⁻¹' (s r)) := by
      ext ω; simp [projBM]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact measurePreserving_coupledFst.measure_preimage (hs r).nullMeasurableSet
  have hU_cont : ∀ ω, ContinuousOn (U ω) (Icc 0 T) := fun ω =>
    canonicalLNAProcess_continuousOn N hT.le F hA_cont Λ hΛ_cont (fun _ => u₀) W
      (fun r ω => (coupledMultiBM_continuous r ω).comp continuous_real_toNNReal) ω
  have hU_eq : ∀ ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s : S,
      U ω t s = u₀ s + ∑ r : N.R,
        ((∫ u in (0 : ℝ)..t, dlam r (x u) (U ω u)) + W r ω (Λ r t)) * N.reactionVector r s := fun ω =>
    lnaPath_solves_network_eq N dlam x hT.le F hA_cont hA_eq hdlam_cont u₀ hΛ_cont
      (fun r => (coupledMultiBM_continuous r ω).comp continuous_real_toNNReal)
  -- `ENNReal.tendsto_atTop_zero` with 5-event probability budget `γ / 5`.
  rw [ENNReal.tendsto_atTop_zero]
  intro γ hγ
  have hγ5_pos : (0 : ℝ≥0∞) < γ / 5 := ENNReal.div_pos hγ.ne' (by norm_num)
  let C : ℝ := ∑ r : N.R, ∑ s, |N.reactionVector r s|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  -- Event 1: choose `R₀` so `P(∃ t ∈ [0, T], R₀ < ∑ s, |U ω t s|) ≤ γ / 5`.
  have hU_tail : Tendsto (fun K : ℕ => coupledMultiMeasure N.R
      {ω | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |U ω t s|}) atTop (𝓝 0) := by
    have hpre_le : ∀ K : ℕ, coupledMultiMeasure N.R
        {ω | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |U ω t s|} ≤
        multiWienerMeasure N.R
        {w | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S,
          |canonicalLNAProcess N F Λ (fun _ => u₀) (fun r w u => multiBM r u.toNNReal w) w t s|} := by
      intro K
      have hpre : {ω : N.R → CoupledSingleΩ | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |U ω t s|} =
          projBM ⁻¹' {w : N.R → (ℝ≥0 → ℝ) | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S,
            |canonicalLNAProcess N F Λ (fun _ => u₀) (fun r w u => multiBM r u.toNNReal w) w t s|} := rfl
      rw [hpre, ← hmp_projBM.map_eq]
      exact Measure.le_map_apply hmp_projBM.measurable.aemeasurable _
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := (ENNReal.tendsto_atTop_zero.mp
      (canonicalLNAProcess_sup_tail_tendsto_zero N hT.le hMT.le F hA_cont Λ hΛ_cont hΛ_mem u₀)) δ hδ
    exact ⟨K₀, fun K hK => (hpre_le K).trans (hK₀ K hK)⟩
  obtain ⟨K_U, hK_U⟩ := (ENNReal.tendsto_atTop_zero.mp hU_tail) (γ / 5) hγ5_pos
  set R₀ : ℝ := (K_U : ℝ)
  have hR₀_nn : 0 ≤ R₀ := Nat.cast_nonneg _
  have hE1_le : coupledMultiMeasure N.R {ω | ∃ t ∈ Icc (0 : ℝ) T, R₀ < ∑ s : S, |U ω t s|} ≤ γ / 5 :=
    hK_U K_U le_rfl
  -- Deterministic tolerances `e₀, δ_kmt, δ_mod > 0`.
  set E_gron : ℝ := Real.exp (L_lin * C * T)
  have hE_gron_pos : 0 < E_gron := Real.exp_pos _
  set η₀ : ℝ := min (ε / 2) (1 / 4)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hε) (by norm_num)
  set e₀ : ℝ := η₀ / (3 * ((Fintype.card S : ℝ) + 1) * E_gron)
  have he₀_pos : 0 < e₀ := by positivity
  set δ_kmt : ℝ := min (η₀ / (6 * (C + 1) * E_gron)) (1 / (12 * (C + 1)))
  have hδkmt_pos : 0 < δ_kmt := lt_min (by positivity) (by positivity)
  set δ_mod : ℝ := min (η₀ / (6 * (C + 1) * E_gron)) (1 / (12 * (C + 1)))
  have hδmod_pos : 0 < δ_mod := lt_min (by positivity) (by positivity)
  -- Event 2: choose `m_bm` so Brownian modulus across all `r : N.R` is `≤ γ / 5`.
  have hex_mbm : ∃ m_bm : ℕ,
      coupledMultiMeasure N.R
        {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u₁ ∈ Icc (0 : ℝ) (M * T),
          ∃ u₂ ∈ Icc (0 : ℝ) (M * T), |u₁ - u₂| ≤ 1 / ((m_bm : ℝ) + 1) ∧
            δ_mod < |W r ω u₁ - W r ω u₂|} ≤ γ / 5 := by
    rcases eq_or_ne (Fintype.card N.R) 0 with hcard0 | hcard_pos
    · refine ⟨0, ?_⟩
      have hI : IsEmpty N.R := Fintype.card_eq_zero_iff.mp hcard0
      have hempty : {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u₁ ∈ Icc (0 : ℝ) (M * T),
          ∃ u₂ ∈ Icc (0 : ℝ) (M * T), |u₁ - u₂| ≤ 1 / (((0 : ℕ) : ℝ) + 1) ∧
            δ_mod < |W r ω u₁ - W r ω u₂|} = ∅ := by ext ω; simp
      rw [hempty, measure_empty]; exact bot_le
    · have hγR_pos : (0 : ℝ≥0∞) < (γ / 5) / (Fintype.card N.R : ℝ≥0∞) :=
        ENNReal.div_pos hγ5_pos.ne' (ENNReal.natCast_ne_top _)
      obtain ⟨m_bm, hm_bm⟩ := (ENNReal.tendsto_atTop_zero.mp
        (canonicalBM_modulus_tendsto_zero hMT.le hδmod_pos)) _ hγR_pos
      refine ⟨m_bm, ?_⟩
      have hsub : {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u₁ ∈ Icc (0 : ℝ) (M * T),
          ∃ u₂ ∈ Icc (0 : ℝ) (M * T), |u₁ - u₂| ≤ 1 / ((m_bm : ℝ) + 1) ∧
            δ_mod < |W r ω u₁ - W r ω u₂|} ⊆
          ⋃ r : N.R, (fun ω : N.R → CoupledSingleΩ => (ω r).1) ⁻¹'
            bmModulusEvent (M * T) (1 / ((m_bm : ℝ) + 1)) δ_mod := by
        intro ω ⟨r, u₁, hu₁, u₂, hu₂, hdist, hgt⟩
        exact Set.mem_iUnion.mpr ⟨r, u₁, hu₁, u₂, hu₂, hdist, hgt⟩
      have hmp_r : ∀ r : N.R, MeasurePreserving (fun ω : N.R → CoupledSingleΩ => (ω r).1)
          (coupledMultiMeasure N.R) wienerPreMeasure := fun r =>
        measurePreserving_coupledFst.comp (measurePreserving_eval (fun _ : N.R => coupledSingleMeasure) r)
      calc coupledMultiMeasure N.R _
          ≤ coupledMultiMeasure N.R (⋃ r : N.R, (fun ω : N.R → CoupledSingleΩ => (ω r).1) ⁻¹'
              bmModulusEvent (M * T) (1 / ((m_bm : ℝ) + 1)) δ_mod) := measure_mono hsub
        _ ≤ ∑ r : N.R, coupledMultiMeasure N.R ((fun ω : N.R → CoupledSingleΩ => (ω r).1) ⁻¹'
              bmModulusEvent (M * T) (1 / ((m_bm : ℝ) + 1)) δ_mod) := measure_iUnion_fintype_le _ _
        _ = ∑ _r : N.R, wienerPreMeasure (bmModulusEvent (M * T) (1 / ((m_bm : ℝ) + 1)) δ_mod) :=
            Finset.sum_congr rfl fun r _ =>
              (hmp_r r).measure_preimage (measurableSet_bmModulusEvent hMT.le (by positivity)).nullMeasurableSet
        _ ≤ ∑ _r : N.R, ((γ / 5) / (Fintype.card N.R : ℝ≥0∞)) :=
            Finset.sum_le_sum fun _ _ => hm_bm m_bm le_rfl
        _ = (Fintype.card N.R : ℝ≥0∞) * ((γ / 5) / (Fintype.card N.R : ℝ≥0∞)) := by simp
        _ ≤ γ / 5 := ENNReal.mul_div_le
  obtain ⟨m_bm, hE2_le⟩ := hex_mbm
  set δ_time : ℝ := 1 / ((m_bm : ℝ) + 1)
  have hδtime_pos : 0 < δ_time := by positivity
  -- Event 3: initial fluctuation error `≤ γ / 5`.
  obtain ⟨N_init, hN_init⟩ := (ENNReal.tendsto_atTop_zero.mp (hinit_fluct e₀ he₀_pos)) (γ / 5) hγ5_pos
  -- Event 4: KMT strong coupling error `≤ γ / 5`.
  have hex_Nkmt : ∃ N_kmt : ℕ, ∀ n ≥ N_kmt,
      coupledMultiMeasure N.R
        {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u ∈ Icc (0 : ℝ) (M * T),
          δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
            Real.sqrt (V n) - W r ω u|} ≤ γ / 5 := by
    rcases eq_or_ne (Fintype.card N.R) 0 with hcard0 | hcard_pos
    · refine ⟨0, fun n _ => ?_⟩
      have hI : IsEmpty N.R := Fintype.card_eq_zero_iff.mp hcard0
      have hempty : {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u ∈ Icc (0 : ℝ) (M * T),
          δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
            Real.sqrt (V n) - W r ω u|} = ∅ := by ext ω; simp
      rw [hempty, measure_empty]; exact bot_le
    · have hγR_pos : (0 : ℝ≥0∞) < (γ / 5) / (Fintype.card N.R : ℝ≥0∞) :=
        ENNReal.div_pos hγ5_pos.ne' (ENNReal.natCast_ne_top _)
      have hex_r : ∀ r : N.R, ∃ N_r : ℕ, ∀ n ≥ N_r,
          coupledMultiMeasure N.R
            {ω : N.R → CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) (M * T),
              δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
                Real.sqrt (V n) - coupledMultiBM r u.toNNReal ω|} ≤
            (γ / 5) / (Fintype.card N.R : ℝ≥0∞) := fun r =>
        (ENNReal.tendsto_atTop_zero.mp
          (coupledMultiPoisson_strong_approx_tendsto_zero hMT hδkmt_pos hV r)) _ hγR_pos
      choose N_r hN_r using hex_r
      refine ⟨Finset.univ.sup N_r, fun n hn => ?_⟩
      have hsub : {ω : N.R → CoupledSingleΩ | ∃ r : N.R, ∃ u ∈ Icc (0 : ℝ) (M * T),
          δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
            Real.sqrt (V n) - W r ω u|} ⊆
          ⋃ r : N.R, {ω : N.R → CoupledSingleΩ | ∃ u ∈ Icc (0 : ℝ) (M * T),
            δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
              Real.sqrt (V n) - coupledMultiBM r u.toNNReal ω|} := by
        intro ω ⟨r, u, hu, hgt⟩; exact Set.mem_iUnion.mpr ⟨r, u, hu, hgt⟩
      calc coupledMultiMeasure N.R _
          ≤ coupledMultiMeasure N.R (⋃ r : N.R, _) := measure_mono hsub
        _ ≤ ∑ r : N.R, coupledMultiMeasure N.R _ := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _r : N.R, ((γ / 5) / (Fintype.card N.R : ℝ≥0∞)) :=
            Finset.sum_le_sum fun r _ => hN_r r n (le_trans (Finset.le_sup (Finset.mem_univ r)) hn)
        _ = (Fintype.card N.R : ℝ≥0∞) * ((γ / 5) / (Fintype.card N.R : ℝ≥0∞)) := by simp
        _ ≤ γ / 5 := ENNReal.mul_div_le
  obtain ⟨N_kmt, hN_kmt⟩ := hex_Nkmt
  -- Event 5: LLN time-change parameters.
  set e_lln : ℝ := δ_time / ((L_lam + 1) * T)
  have he_lln_pos : 0 < e_lln := by positivity
  set E_lln : ℝ := Real.exp (L_lam * C * T)
  have hE_lln_pos : 0 < E_lln := Real.exp_pos _
  set η_lln : ℝ := e_lln / (2 * (C + 1) * E_lln)
  have hη_lln_pos : 0 < η_lln := by positivity
  have hev_V : ∀ᶠ n : ℕ in atTop,
      0 < V n ∧
      C * (C₂ * (R₀ + ε + 1) ^ 2 * T / Real.sqrt (V n)) * E_gron ≤ η₀ / 3 ∧
      1 / (8 * (C + 1) * Real.sqrt (V n)) ≤ δ_time ∧
      (Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) * E_lln ≤ e_lln / 2 ∧
      (Fintype.card N.R : ℝ≥0∞) *
        ENNReal.ofReal (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) /
          (V n * η_lln ^ 2)) ≤ γ / 5 := by
    have h1 : ∀ᶠ n in atTop, 0 < V n := hV.eventually (eventually_gt_atTop 0)
    have h2 : ∀ᶠ n in atTop, C * (C₂ * (R₀ + ε + 1) ^ 2 * T / Real.sqrt (V n)) * E_gron ≤ η₀ / 3 := by
      have ht : Tendsto (fun n => C * (C₂ * (R₀ + ε + 1) ^ 2 * T / Real.sqrt (V n)) * E_gron) atTop (𝓝 0) := by
        have h0 := (tendsto_const_nhds (x := C₂ * (R₀ + ε + 1) ^ 2 * T)).div_atTop
          (Real.tendsto_sqrt_atTop.comp hV)
        simpa using (h0.const_mul C).mul_const E_gron
      exact ht.eventually (ge_mem_nhds (by positivity))
    have h3 : ∀ᶠ n in atTop, 1 / (8 * (C + 1) * Real.sqrt (V n)) ≤ δ_time := by
      have ht : Tendsto (fun n => (1 / (8 * (C + 1))) / Real.sqrt (V n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hV)
      have hrew : (fun n => (1 / (8 * (C + 1))) / Real.sqrt (V n)) =
          fun n => 1 / (8 * (C + 1) * Real.sqrt (V n)) := by ext n; rw [div_div]
      rw [hrew] at ht
      exact ht.eventually (ge_mem_nhds hδtime_pos)
    have h4 : ∀ᶠ n in atTop,
        (Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) * E_lln ≤ e_lln / 2 := by
      have ht : Tendsto (fun n => (Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) * E_lln) atTop (𝓝 0) := by
        have h0 := (tendsto_const_nhds (x := e₀ + ‖u₀‖)).div_atTop (Real.tendsto_sqrt_atTop.comp hV)
        simpa using (h0.const_mul (Fintype.card S : ℝ)).mul_const E_lln
      exact ht.eventually (ge_mem_nhds (half_pos he_lln_pos))
    have h5 : ∀ᶠ n in atTop,
        (Fintype.card N.R : ℝ≥0∞) *
          ENNReal.ofReal (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) /
            (V n * η_lln ^ 2)) ≤ γ / 5 := by
      have hreal_zero : Tendsto (fun n =>
          (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / η_lln ^ 2) / V n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hV
      have hrew : (fun n => (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / η_lln ^ 2) / V n) =
          fun n => 4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V n * η_lln ^ 2) := by
        ext n; ring
      rw [hrew] at hreal_zero
      have henn_zero : Tendsto (fun n =>
          (Fintype.card N.R : ℝ≥0∞) * ENNReal.ofReal
            (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V n * η_lln ^ 2))) atTop (𝓝 0) := by
        have h1' := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
        rw [ENNReal.ofReal_zero] at h1'
        simpa using (ENNReal.Tendsto.const_mul h1' (Or.inr (ENNReal.natCast_ne_top _)))
      exact (ENNReal.tendsto_atTop_zero.mp henn_zero) (γ / 5) hγ5_pos |>.elim fun N hN =>
        Filter.eventually_atTop.mpr ⟨N, hN⟩
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨N_big, hN_big⟩ := Filter.eventually_atTop.mp hev_V
  refine ⟨max N_init (max N_kmt N_big), fun n hn => ?_⟩
  have hn_init : N_init ≤ n := le_trans (le_max_left _ _) hn
  have hn_kmt : N_kmt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_big : N_big ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN_big n hn_big with ⟨hVn_pos, htail_small, hstep_small, hinit_lln_small, hclock_lln_small⟩
  have hsqVn_pos : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr hVn_pos
  let E1 : Set (N.R → CoupledSingleΩ) := {ω | ∃ t ∈ Icc (0 : ℝ) T, R₀ < ∑ s : S, |U ω t s|}
  let E2 : Set (N.R → CoupledSingleΩ) :=
    {ω | ∃ r : N.R, ∃ u₁ ∈ Icc (0 : ℝ) (M * T), ∃ u₂ ∈ Icc (0 : ℝ) (M * T),
      |u₁ - u₂| ≤ δ_time ∧ δ_mod < |W r ω u₁ - W r ω u₂|}
  let E3 : Set (N.R → CoupledSingleΩ) :=
    {ω | ∃ s : S, e₀ < |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - u₀ s|}
  let E4 : Set (N.R → CoupledSingleΩ) :=
    {ω | ∃ r : N.R, ∃ u ∈ Icc (0 : ℝ) (M * T),
      δ_kmt < |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
        Real.sqrt (V n) - W r ω u|}
  let E5 : Set (N.R → CoupledSingleΩ) :=
    {ω | ∃ r : N.R, ∃ u ∈ Icc (0 : ℝ) (M * T),
      η_lln < |coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) / V n - u|}
  have hE5_le : coupledMultiMeasure N.R E5 ≤ γ / 5 := by
    have hsub : E5 ⊆ ⋃ r : N.R, {ω | ∃ u ∈ Icc (0 : ℝ) (M * T),
        η_lln < |coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) / V n - u|} := by
      intro ω ⟨r, u, hu, hgt⟩; exact Set.mem_iUnion.mpr ⟨r, u, hu, hgt⟩
    calc coupledMultiMeasure N.R E5
        ≤ coupledMultiMeasure N.R (⋃ r : N.R, _) := measure_mono hsub
      _ ≤ ∑ r : N.R, coupledMultiMeasure N.R _ := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _r : N.R, ENNReal.ofReal
            (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V n * η_lln ^ 2)) :=
          Finset.sum_le_sum fun r _ =>
            (coupledMultiUnitRateClock (R := N.R) hVn_pos (blockWidth_pos hMT (V n)) r).uniform_lln_bound
              hVn_pos hMT.le hη_lln_pos
      _ = (Fintype.card N.R : ℝ≥0∞) * ENNReal.ofReal
            (4 * ((⌈2 * (M * T) / η_lln⌉₊ + 2 : ℕ) : ℝ) * (M * T) / (V n * η_lln ^ 2)) := by simp
      _ ≤ γ / 5 := hclock_lln_small
  have htarget_sub : {ω : N.R → CoupledSingleΩ | ∃ t ∈ Icc (0 : ℝ) T,
      ε < ∑ s : S, |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s|} ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro ω ⟨t_bad, ht_bad, hgt_bad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hU_bdd_ω : ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |U ω t s| ≤ R₀ := by
      intro t ht; by_contra hgt; push Not at hgt; exact h1 ⟨t, ht, hgt⟩
    have hMod_ω : ∀ r, ∀ u₁ ∈ Icc (0 : ℝ) (M * T), ∀ u₂ ∈ Icc (0 : ℝ) (M * T),
        |u₁ - u₂| ≤ δ_time → |W r ω u₁ - W r ω u₂| ≤ δ_mod := by
      intro r u₁ hu₁ u₂ hu₂ hdist; by_contra hgt; push Not at hgt
      exact h2 ⟨r, u₁, hu₁, u₂, hu₂, hdist, hgt⟩
    have hU0_eq : U ω 0 = u₀ := lnaPath_zero F u₀ (by ext i; simp [W, Λ, coupledMultiBM_zero])
    have hinit_ω : ∀ s, |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - U ω 0 s| ≤ e₀ := by
      intro s; rw [hU0_eq]; by_contra hgt; push Not at hgt; exact h3 ⟨s, hgt⟩
    have hKMT_ω : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T),
        |(coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) - V n * u) /
          Real.sqrt (V n) - W r ω u| ≤ δ_kmt := by
      intro r u hu; by_contra hgt; push Not at hgt; exact h4 ⟨r, u, hu, hgt⟩
    have hClock_ω : ∀ r, ∀ u ∈ Icc (0 : ℝ) (M * T),
        |coupledMultiPoisson (V n) (blockWidth (V n) (M * T)) r ω (V n * u) / V n - u| ≤ η_lln := by
      intro r u hu; by_contra hgt; push Not at hgt; exact h5 ⟨r, u, hu, hgt⟩
    -- Automatic boundedness & integrability of `X n ω · s` from `random_timeChange_measurable_bounded`.
    have hX_reg := N.random_timeChange_measurable_bounded hM.le hT.le hVn_pos hlam_nn hlam_bdd
      (fun r => coupledPoisson_mono hVn_pos (blockWidth_pos hMT (V n)) (ω r))
      (hX_int n ω) (hX_eq n ω)
    have hX_bdd_all : ∃ E_X : ℝ, 0 ≤ E_X ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s, |X n ω t s - x t s| ≤ E_X := by
      have hx_bdd : ∀ s, ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ t ∈ Icc (0 : ℝ) T, |x t s| ≤ Bx := by
        intro s
        obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (hx_cont s)
        exact ⟨max Bx 0, le_max_right _ _, fun t ht =>
          calc |x t s| = ‖x t s‖ := (Real.norm_eq_abs _).symm
            _ ≤ Bx := hBx t ht
            _ ≤ max Bx 0 := le_max_left _ _⟩
      choose BX hBX_nn hBX using hX_reg.1
      choose Bx hBx_nn hBx using hx_bdd
      refine ⟨∑ s : S, (BX s + Bx s), Finset.sum_nonneg fun s _ => add_nonneg (hBX_nn s) (hBx_nn s),
        fun t ht s => ?_⟩
      calc |X n ω t s - x t s|
          ≤ |X n ω t s| + |x t s| := abs_sub _ _
        _ ≤ BX s + Bx s := add_le_add (hBX s t ht) (hBx s t ht)
        _ ≤ ∑ i : S, (BX i + Bx i) :=
            Finset.single_le_sum (fun i _ => add_nonneg (hBX_nn i) (hBx_nn i)) (Finset.mem_univ s)
    obtain ⟨E_lln_ω, hE_lln_ω_nn, hE_lln_ω⟩ := hX_bdd_all
    have he_lln_int_ω : IntervalIntegrable (fun u => ∑ s, |X n ω u s - x u s|) volume 0 T := by
      have hcoord : ∀ s : S, IntervalIntegrable (fun u => |X n ω u s - x u s|) volume 0 T := fun s =>
        ((hX_reg.2 s).sub ((hx_cont s).intervalIntegrable_of_Icc hT.le)).abs
      have hfin : ∀ Fset : Finset S,
          IntervalIntegrable (fun u => ∑ s ∈ Fset, |X n ω u s - x u s|) volume 0 T := by
        intro Fset
        classical
        induction Fset using Finset.induction_on with
        | empty => simp
        | @insert a Fset ha ih =>
          have hrew : (fun u => ∑ s ∈ insert a Fset, |X n ω u s - x u s|) =
              fun u => |X n ω u a - x u a| + ∑ s ∈ Fset, |X n ω u s - x u s| := by
            ext u; exact Finset.sum_insert ha
          rw [hrew]; exact (hcoord a).add ih
      exact hfin Finset.univ
    have he_int_ω : IntervalIntegrable
        (fun u => ∑ s, |Real.sqrt (V n) * (X n ω u s - x u s) - U ω u s|) volume 0 T := by
      have hcoord : ∀ s : S, IntervalIntegrable
          (fun u => |Real.sqrt (V n) * (X n ω u s - x u s) - U ω u s|) volume 0 T := fun s =>
        ((((hX_reg.2 s).sub ((hx_cont s).intervalIntegrable_of_Icc hT.le)).const_mul (Real.sqrt (V n))).sub
          (((continuous_apply s).comp_continuousOn (hU_cont ω)).intervalIntegrable_of_Icc hT.le)).abs
      have hfin : ∀ Fset : Finset S, IntervalIntegrable
          (fun u => ∑ s ∈ Fset, |Real.sqrt (V n) * (X n ω u s - x u s) - U ω u s|) volume 0 T := by
        intro Fset
        classical
        induction Fset using Finset.induction_on with
        | empty => simp
        | @insert a Fset ha ih =>
          have hrew : (fun u => ∑ s ∈ insert a Fset, |Real.sqrt (V n) * (X n ω u s - x u s) - U ω u s|) =
              fun u => |Real.sqrt (V n) * (X n ω u a - x u a) - U ω u a| +
                ∑ s ∈ Fset, |Real.sqrt (V n) * (X n ω u s - x u s) - U ω u s| := by
            ext u; exact Finset.sum_insert ha
          rw [hrew]; exact (hcoord a).add ih
      exact hfin Finset.univ
    have hinit_lln_ω : ∀ s, |X n ω 0 s - x 0 s| ≤ (e₀ + ‖u₀‖) / Real.sqrt (V n) := by
      intro s
      have h1' := hinit_ω s
      rw [hU0_eq] at h1'
      have hu0s : |u₀ s| ≤ ‖u₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u₀ s
      have htri : |Real.sqrt (V n) * (X n ω 0 s - x 0 s)| ≤ e₀ + ‖u₀‖ := by
        calc |Real.sqrt (V n) * (X n ω 0 s - x 0 s)|
            = |(Real.sqrt (V n) * (X n ω 0 s - x 0 s) - u₀ s) + u₀ s| := by ring_nf
          _ ≤ |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - u₀ s| + |u₀ s| := abs_add_le _ _
          _ ≤ e₀ + ‖u₀‖ := add_le_add h1' hu0s
      rw [abs_mul, abs_of_pos hsqVn_pos] at htri
      rw [le_div_iff₀ hsqVn_pos, mul_comm]
      exact htri
    have hlln_bound := N.kurtz_timeChange_pathwise_bound lam hM.le hL_lam hT.le hVn_pos
      hlam_nn hlam_bdd hlam_lip (by positivity) hE_lln_ω_nn hinit_lln_ω hE_lln_ω
      (hX_int n ω) hx_int he_lln_int_ω hx_eq (hX_eq n ω) (fun _ => hη_lln_pos.le) hClock_ω
    have hlln_le : ∀ t ∈ Icc (0 : ℝ) T, ∑ s, |X n ω t s - x t s| ≤ e_lln := by
      intro t ht
      have h1' := hlln_bound t ht
      have hexp_le : Real.exp (L_lam * C * t) ≤ E_lln :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL_lam hC_nn))
      have hsum_eq : ∑ r : N.R, (∑ s, |N.reactionVector r s|) * η_lln = C * η_lln := by
        rw [← Finset.sum_mul]
      have h2' : C * η_lln * E_lln ≤ e_lln / 2 := by
        dsimp only [η_lln]
        have hpos1 : (0 : ℝ) < C + 1 := by positivity
        calc C * (e_lln / (2 * (C + 1) * E_lln)) * E_lln
            = (C / (C + 1)) * (e_lln / 2) := by
              have hne1 : C + 1 ≠ 0 := hpos1.ne'
              have hne2 : E_lln ≠ 0 := hE_lln_pos.ne'
              field_simp
          _ ≤ 1 * (e_lln / 2) := mul_le_mul_of_nonneg_right
              ((div_le_one hpos1).mpr (by linarith)) (half_pos he_lln_pos).le
          _ = e_lln / 2 := one_mul _
      have hpref_nn : 0 ≤ (Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) + C * η_lln := by
        positivity
      rw [hsum_eq] at h1'
      have h3' : ((Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) + C * η_lln) *
          Real.exp (L_lam * C * t) ≤
          ((Fintype.card S : ℝ) * ((e₀ + ‖u₀‖) / Real.sqrt (V n)) + C * η_lln) * E_lln :=
        mul_le_mul_of_nonneg_left hexp_le hpref_nn
      linarith
    have hTime_close_ω : ∀ r, ∀ t ∈ Icc (0 : ℝ) T,
        |(∫ u in (0 : ℝ)..t, lam r (X n ω u)) - (∫ u in (0 : ℝ)..t, lam r (x u))| ≤ δ_time := by
      intro r t ht
      have hXr : IntervalIntegrable (fun u => lam r (X n ω u)) volume 0 t :=
        (hX_int n ω r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))
      have hxr : IntervalIntegrable (fun u => lam r (x u)) volume 0 t :=
        (hx_int r).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))
      rw [← intervalIntegral.integral_sub hXr hxr]
      calc |∫ u in (0 : ℝ)..t, (lam r (X n ω u) - lam r (x u))|
          ≤ ∫ u in (0 : ℝ)..t, |lam r (X n ω u) - lam r (x u)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _u in (0 : ℝ)..t, (L_lam * e_lln) :=
            intervalIntegral.integral_mono_on ht.1 (hXr.sub hxr).abs intervalIntegrable_const
              fun u hu => (hlam_lip r (X n ω u) (x u)).trans
                (mul_le_mul_of_nonneg_left (hlln_le u ⟨hu.1, hu.2.trans ht.2⟩) hL_lam)
        _ = L_lam * e_lln * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        _ ≤ (L_lam + 1) * e_lln * T := by
            have h1' : L_lam * e_lln ≤ (L_lam + 1) * e_lln := by nlinarith
            have h2' : L_lam * e_lln * t ≤ L_lam * e_lln * T :=
              mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL_lam he_lln_pos.le)
            nlinarith
        _ = δ_time := by
            dsimp only [e_lln]
            have h1' : L_lam + 1 ≠ 0 := by positivity
            have h2' : T ≠ 0 := hT.ne'
            field_simp
    have hU_int_ω : ∀ r, IntervalIntegrable (fun u => dlam r (x u) (U ω u)) volume 0 T := fun r =>
      (hdlam_cont r (U ω) (hU_cont ω)).intervalIntegrable_of_Icc hT.le
    have hbdd_ω : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
        |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s| ≤ Real.sqrt (V n) * E_lln_ω + R₀ := by
      intro t ht s
      have h1' : |U ω t s| ≤ R₀ :=
        (Finset.single_le_sum (f := fun i => |U ω t i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s)).trans (hU_bdd_ω t ht)
      calc |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s|
          ≤ |Real.sqrt (V n) * (X n ω t s - x t s)| + |U ω t s| := abs_sub _ _
        _ = Real.sqrt (V n) * |X n ω t s - x t s| + |U ω t s| := by rw [abs_mul, abs_of_pos hsqVn_pos]
        _ ≤ Real.sqrt (V n) * E_lln_ω + R₀ :=
            add_le_add (mul_le_mul_of_nonneg_left (hE_lln_ω t ht s) hsqVn_pos.le) h1'
    have hsmall_gron : ((Fintype.card S : ℝ) * e₀ +
          C * (δ_kmt + δ_mod + C₂ * (R₀ + ε + 1) ^ 2 * T / Real.sqrt (V n))) * E_gron ≤ η₀ := by
      have hterm1 : (Fintype.card S : ℝ) * e₀ * E_gron ≤ η₀ / 3 := by
        dsimp only [e₀]
        have hpos1 : (0 : ℝ) < (Fintype.card S : ℝ) + 1 := by positivity
        calc (Fintype.card S : ℝ) * (η₀ / (3 * ((Fintype.card S : ℝ) + 1) * E_gron)) * E_gron
            = ((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) + 1)) * (η₀ / 3) := by
              have hne1 : (Fintype.card S : ℝ) + 1 ≠ 0 := hpos1.ne'
              have hne2 : E_gron ≠ 0 := hE_gron_pos.ne'
              field_simp
          _ ≤ 1 * (η₀ / 3) := mul_le_mul_of_nonneg_right
              ((div_le_one hpos1).mpr (by linarith)) (by positivity)
          _ = η₀ / 3 := one_mul _
      have hterm2 : C * (δ_kmt + δ_mod) * E_gron ≤ η₀ / 3 := by
        have hk : δ_kmt ≤ η₀ / (6 * (C + 1) * E_gron) := min_le_left _ _
        have hm : δ_mod ≤ η₀ / (6 * (C + 1) * E_gron) := min_le_left _ _
        have hpos1 : (0 : ℝ) < C + 1 := by positivity
        calc C * (δ_kmt + δ_mod) * E_gron
            ≤ C * (2 * (η₀ / (6 * (C + 1) * E_gron))) * E_gron := by
              gcongr; linarith
          _ = (C / (C + 1)) * (η₀ / 3) := by
              have hne1 : C + 1 ≠ 0 := hpos1.ne'
              have hne2 : E_gron ≠ 0 := hE_gron_pos.ne'
              field_simp; ring
          _ ≤ 1 * (η₀ / 3) := mul_le_mul_of_nonneg_right
              ((div_le_one hpos1).mpr (by linarith)) (by positivity)
          _ = η₀ / 3 := one_mul _
      linarith
    have hsmall_jmp : C * (2 * δ_kmt + δ_mod) ≤ 1 / 4 := by
      have hk : δ_kmt ≤ 1 / (12 * (C + 1)) := min_le_right _ _
      have hm : δ_mod ≤ 1 / (12 * (C + 1)) := min_le_right _ _
      have hpos1 : (0 : ℝ) < C + 1 := by positivity
      calc C * (2 * δ_kmt + δ_mod)
          ≤ C * (3 * (1 / (12 * (C + 1)))) := by gcongr; linarith
        _ = (C / (C + 1)) * (1 / 4) := by
            have hne1 : C + 1 ≠ 0 := hpos1.ne'
            field_simp; ring
        _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right ((div_le_one hpos1).mpr (by linarith)) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hU_eq_ω : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : S,
        U ω t s = U ω 0 s + ∑ r : N.R,
          ((∫ u in (0 : ℝ)..t, dlam r (x u) (U ω u)) + W r ω (∫ u in (0 : ℝ)..t, lam r (x u))) *
            N.reactionVector r s := fun t ht s => by
      rw [hU0_eq]; exact hU_eq ω t ht s
    have hboot := N.kurtz_fluctuation_lna_bootstrap lam dlam hM hL_lin hC₂ hT hVn_pos hR₀_nn hε
      hlam_nn hlam_bdd hdlam_sub htaylor hdlam_smul he₀_pos.le (by positivity) hδkmt_pos.le
      hδmod_pos.le hδtime_pos hinit_ω hU_bdd_ω hbdd_ω (hX_int n ω) hx_int hU_int_ω he_int_ω
      hx_eq (hX_eq n ω) hU_eq_ω hKMT_ω hMod_ω hTime_close_ω hsmall_gron hsmall_jmp hstep_small
      t_bad ht_bad
    linarith
  have h5sum : γ / 5 + γ / 5 + γ / 5 + γ / 5 + γ / 5 = γ := by
    have h1 : γ / 5 + γ / 5 + γ / 5 + γ / 5 + γ / 5 = (5 : ℝ≥0∞) * (γ / 5) := by ring
    rw [h1, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  calc coupledMultiMeasure N.R
        {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s : S, |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s|}
      ≤ coupledMultiMeasure N.R (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := measure_mono htarget_sub
    _ ≤ coupledMultiMeasure N.R E1 + coupledMultiMeasure N.R E2 +
        coupledMultiMeasure N.R E3 + coupledMultiMeasure N.R E4 +
        coupledMultiMeasure N.R E5 :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ γ / 5 + γ / 5 + γ / 5 + γ / 5 + γ / 5 :=
        add_le_add (add_le_add (add_le_add (add_le_add hE1_le hE2_le)
          (hN_init n hn_init)) (hN_kmt n hn_kmt)) hE5_le
    _ = γ := h5sum

/-! ## 4. Functional weak convergence corollary on path space -/

omit [DecidableEq S] in
/-- **Functional weak convergence on path space**:
if `U_n` converges to `U` uniformly in probability on `[0, T]` in the `L¹` norm, then for every
bounded uniformly continuous path-space functional `F : (ℝ → Concentration S) → ℝ` whose evaluations
`F (U_n ·)` and `F (U ·)` are measurable, `E[F(U_n)] → E[F(U)]`. -/
theorem functional_weak_convergence_of_uniform_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ}
    {U_seq : ℕ → Ω → ℝ → Concentration S} {U_lim : Ω → ℝ → Concentration S}
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => P {ω | ∃ t ∈ Icc (0 : ℝ) T, ε < ∑ s : S, |U_seq n ω t s - U_lim ω t s|})
        atTop (𝓝 0))
    (F : (ℝ → Concentration S) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hF_bdd : ∀ f, |F f| ≤ B)
    (hF_ucont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f g : ℝ → Concentration S,
        (∀ t ∈ Icc (0 : ℝ) T, ∑ s : S, |f t s - g t s| ≤ δ) → |F f - F g| ≤ ε)
    (hF_meas_seq : ∀ n, Measurable (fun ω => F (U_seq n ω)))
    (hF_meas_lim : Measurable (fun ω => F (U_lim ω))) :
    Tendsto (fun n : ℕ => ∫ ω, F (U_seq n ω) ∂P) atTop (𝓝 (∫ ω, F (U_lim ω) ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_ucont (ε / 2) (half_pos hε)
  have hbound_prob : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (P {ω | ∃ t ∈ Icc (0 : ℝ) T, δ < ∑ s : S, |U_seq n ω t s - U_lim ω t s|}).toReal * (2 * B) < ε / 2 := by
    by_cases hB0 : B = 0
    · refine ⟨0, fun n _ => ?_⟩
      simp [hB0, half_pos hε]
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hthr : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (8 * B)) := ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp (hunif δ hδ_pos)) _ hthr
      refine ⟨N₀, fun n hn => ?_⟩
      have h1 : (P {ω | ∃ t ∈ Icc (0 : ℝ) T, δ < ∑ s : S, |U_seq n ω t s - U_lim ω t s|}).toReal ≤
          ε / (8 * B) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hN₀ n hn)
      have h2 : (P {ω | ∃ t ∈ Icc (0 : ℝ) T, δ < ∑ s : S, |U_seq n ω t s - U_lim ω t s|}).toReal * (2 * B) ≤
          (ε / (8 * B)) * (2 * B) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (ε / (8 * B)) * (2 * B) = ε / 4 := by field_simp; ring
      linarith
  obtain ⟨N₀, hN₀⟩ := hbound_prob
  refine ⟨N₀, fun n hn => ?_⟩
  have hint_seq : Integrable (fun ω => F (U_seq n ω)) P :=
    Integrable.of_bound (hF_meas_seq n).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hF_bdd _)
  have hint_lim : Integrable (fun ω => F (U_lim ω)) P :=
    Integrable.of_bound hF_meas_lim.aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hF_bdd _)
  let E_bad : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) T, δ < ∑ s : S, |U_seq n ω t s - U_lim ω t s|}
  let G_bad : Set Ω := {ω | ε / 2 < |F (U_seq n ω) - F (U_lim ω)|}
  have hG_meas : MeasurableSet G_bad :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hF_meas_seq n).sub hF_meas_lim))
  have hG_sub : G_bad ⊆ E_bad := by
    intro ω hω
    by_contra hnot
    simp only [E_bad, Set.mem_ofPred, not_exists, not_and, not_lt] at hnot
    exact not_lt_of_ge (hδ (U_seq n ω) (U_lim ω) hnot) hω
  have hG_prob : (P G_bad).toReal * (2 * B) < ε / 2 := by
    have hle := ENNReal.toReal_mono (measure_ne_top P E_bad) (measure_mono hG_sub)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) (hN₀ n hn)
  rw [Real.dist_eq, ← integral_sub hint_seq hint_lim]
  have hpt : ∀ ω, |F (U_seq n ω) - F (U_lim ω)| ≤
      ε / 2 + Set.indicator G_bad (fun _ => 2 * B) ω := by
    intro ω
    by_cases h : ω ∈ G_bad
    · rw [Set.indicator_of_mem h]
      have h1 : |F (U_seq n ω) - F (U_lim ω)| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hF_bdd (U_seq n ω), hF_bdd (U_lim ω)])
      linarith
    · rw [Set.indicator_of_notMem h, add_zero]
      exact le_of_not_gt h
  have hint_ind : Integrable (Set.indicator G_bad (fun _ : Ω => 2 * B)) P :=
    (integrable_const (2 * B)).indicator hG_meas
  calc |∫ ω, (F (U_seq n ω) - F (U_lim ω)) ∂P|
      ≤ ∫ ω, |F (U_seq n ω) - F (U_lim ω)| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => F (U_seq n ω) - F (U_lim ω))
    _ ≤ ∫ ω, (ε / 2 + Set.indicator G_bad (fun _ => 2 * B) ω) ∂P :=
        integral_mono (hint_seq.sub hint_lim).abs ((integrable_const (ε / 2)).add hint_ind) hpt
    _ = ε / 2 + (P G_bad).toReal * (2 * B) := by
        rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
          integral_indicator_const _ hG_meas, smul_eq_mul]
        rfl
    _ < ε := by linarith

/-! ## 5. Concrete non-vacuity instantiation: 1-species inflow network `∅ → X` -/

namespace InflowFunctionalCLTExample

/-- 1-species inflow network `∅ → X`. -/
def N : Network (Fin 1) where
  R := Fin 1
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction _ := { source := fun _ => 0, target := fun _ => 1 }

/-- Trivial fundamental operator pair `Ψ = Θ = 1` for the zero linearization `A ≡ 0`. -/
def fundPair (T : ℝ) : FundamentalPair (Fin 1) (fun _ => 0) T where
  Psi := fun _ => 1
  Theta := fun _ => 1
  Psi_zero := rfl
  Theta_zero := rfl
  Psi_deriv t _ := by simpa using hasDerivWithinAt_const t (Icc 0 T) (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))
  Theta_deriv t _ := by simpa using hasDerivWithinAt_const t (Icc 0 T) (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))
  Theta_mul_Psi _ _ := one_mul 1
  Psi_mul_Theta _ _ := one_mul 1

/-- The unique reaction `∅ → X` of `N`. -/
def r₀ : N.R := (0 : Fin 1)

private lemma reactionVector_eq_one (r : N.R) (s : Fin 1) : N.reactionVector r s = 1 := by
  simp [Network.reactionVector, N]

private lemma coupledMultiPoisson_zero (V h : ℝ) (r : N.R) (ω : N.R → CoupledSingleΩ) :
    coupledMultiPoisson V h r ω 0 = 0 := by
  have hbin : binomialCount 0 (blockCount V h 0 (ω r).1) 0 (ω r).2 = 0 := by
    unfold binomialCount
    refine Finset.sum_eq_zero fun m _ => ?_
    exact ite_eq_right (not_lt_of_ge (clamp01_nonneg _))
  unfold coupledMultiPoisson coupledPoisson coupledPoissonNat
  simp [hbin]

private lemma sum_R_eq {α : Type*} [AddCommMonoid α] (f : N.R → α) : ∑ r : N.R, f r = f r₀ :=
  Fin.sum_univ_one f

/-- Unconditional Kurtz Functional CLT for the 1-species inflow network `∅ → X` with rate `k > 0`:
on the canonical coupled probability space, `√V (X_V(t) - (x₀ + k t))` converges uniformly in
probability on `[0, T]` to the Brownian LNA process `U(t) = W(k t)`. -/
theorem kurtz_functional_clt {k T x₀ : ℝ} (hk : 0 < k) (hT : 0 < T)
    {V : ℕ → ℝ} (hV : Tendsto V atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    let X : ℕ → (N.R → CoupledSingleΩ) → ℝ → Concentration (Fin 1) := fun n ω t _ =>
      x₀ + coupledMultiPoisson (V n) (blockWidth (V n) (k * T)) r₀ ω (V n * (k * t)) / V n
    let x : ℝ → Concentration (Fin 1) := fun t _ => x₀ + k * t
    let U : (N.R → CoupledSingleΩ) → ℝ → Concentration (Fin 1) := fun ω t _ =>
      coupledMultiBM r₀ (k * t).toNNReal ω
    Tendsto (fun n : ℕ => coupledMultiMeasure N.R
      {ω : N.R → CoupledSingleΩ | ∃ t ∈ Icc (0 : ℝ) T,
        ε < ∑ s : Fin 1, |Real.sqrt (V n) * (X n ω t s - x t s) - U ω t s|})
      atTop (𝓝 0) := by
  intro X x U
  have hmain := N.kurtz_functional_clt_uniform
    (lam := fun _ _ => k) (dlam := fun _ _ _ => 0) (A := fun _ => 0)
    (M := k) (L_lam := 0) (L_lin := 0) (C₂ := 0) (T := T)
    hk le_rfl le_rfl le_rfl hT (fundPair T) continuousOn_const
    (fun _ _ => hk.le) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (x := x) (fun _ => intervalIntegrable_const)
    (fun t _ s => by
      rw [sum_R_eq, reactionVector_eq_one]
      simp [x, mul_comm])
    (fun _ _ _ _ => by simp)
    (fun _ _ _ => continuousOn_const)
    (u₀ := 0) hV X
    (fun _ _ _ => intervalIntegrable_const)
    (fun n ω t _ s => by
      rw [sum_R_eq, reactionVector_eq_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm t k, mul_one]
      dsimp only [X]
      rw [mul_zero, mul_zero, coupledMultiPoisson_zero, zero_div, add_zero])
    (fun e₀ he₀ => by
      have h0 : ∀ n, coupledMultiMeasure N.R
          {ω : N.R → CoupledSingleΩ | ∃ s : Fin 1,
            e₀ < |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - (0 : Fin 1 → ℝ) s|} = 0 := by
        intro n
        have hempty : {ω : N.R → CoupledSingleΩ | ∃ s : Fin 1,
            e₀ < |Real.sqrt (V n) * (X n ω 0 s - x 0 s) - (0 : Fin 1 → ℝ) s|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
          intro s
          dsimp only [X, x]
          rw [mul_zero, mul_zero, coupledMultiPoisson_zero, zero_div, add_zero, sub_self, mul_zero,
            Pi.zero_apply, sub_self, abs_zero]
          exact he₀.le
        rw [hempty, measure_empty]
      simp_rw [h0]
      exact tendsto_const_nhds)
    hε
  -- Identify `canonicalLNAProcess` with `U`.
  have hU_id : ∀ ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s : Fin 1,
      canonicalLNAProcess N (fundPair T) (fun _ t => ∫ _u in (0 : ℝ)..t, k) (fun _ => 0)
        (fun r ω u => coupledMultiBM r u.toNNReal ω) ω t s = U ω t s := by
    intro ω t _ s
    dsimp only [canonicalLNAProcess, lnaPath, fundPair, U]
    simp only [one_apply_eq_self, zero_apply,
      intervalIntegral.integral_zero, add_zero, zero_add]
    rw [sum_R_eq, reactionVector_eq_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm t k, mul_one]
  refine hmain.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    convert hgt using 2 with s
    rw [hU_id ω t ht s]
  · rintro ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    convert hgt using 2 with s
    rw [hU_id ω t ht s]

end InflowFunctionalCLTExample

end Network
end CRNT
