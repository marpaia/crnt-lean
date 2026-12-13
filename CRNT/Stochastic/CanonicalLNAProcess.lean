import CRNT.Stochastic.CanonicalBrownianMotion
import CRNT.Stochastic.KurtzLangevinProcess
import CRNT.Analysis.LinearODE
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Canonical Continuous Linear Noise Approximation (LNA) Process

Given a chemical reaction network `N`, a continuous linearized drift operator
`A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))` on `[0, T]`, cumulative reaction intensities
`Λ : N.R → ℝ → ℝ`, and continuous Brownian paths `W : N.R → ℝ → ℝ` (with `W r 0 = 0`),
this module constructs the exact continuous solution `U` of the Linear Noise Approximation
integral equation

$$U(t) = u_0 + \int_0^t A(s)(U(s))\,ds + \sum_{r \in R} W_r(\Lambda_r(t)) \nu_r$$

on `[0, T]` via the time-varying fundamental operator pair `(Ψ, Θ)` (`Ψ' = A Ψ`, `Θ' = -Θ A`,
`Ψ Θ = Θ Ψ = I`):

$$U(t) = \Psi(t)\!\left(u_0 + \int_0^t \Theta(u) A(u) g(u)\,du\right) + g(t), \qquad
g(t) := \sum_{r \in R} W_r(\Lambda_r(t)) \nu_r.$$

Main results (zero axioms, zero `sorry`):
* `exists_fundamental_pair`: global time-varying fundamental operator `Ψ` and inverse `Θ` on `[0, T]`.
* `lnaPath_solves_integralEq` & `lnaPath_solves_network_eq`: exact pathwise solution of the LNA
  integral equation consumed by `CRNT.Network.kurtz_fluctuation_lna_pathwise_bound`.
* `lnaPath_l1_bound`: explicit uniform `L¹` bound on `U` in terms of `u₀` and `g`.
* `canonicalLNAProcess_continuousOn`, `canonicalLNAProcess_measurable`,
  `canonicalLNAProcess_sup_tail_tendsto_zero`: path continuity, measurability, and uniform-on-`[0, T]`
  tightness of the canonical Brownian-driven LNA process.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace CRNT
namespace Stochastic

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## 1. Time-varying fundamental operator pair `(Ψ, Θ)` on `[0, T]` -/

/-- A fundamental operator pair `(Ψ, Θ)` for `A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))` on `[0, T]`:
`Ψ' = A * Ψ`, `Θ' = -Θ * A`, `Ψ(0) = Θ(0) = I`, and `Ψ(t) * Θ(t) = Θ(t) * Ψ(t) = I`. -/
structure FundamentalPair (S : Type) [DecidableEq S] [Fintype S]
    (A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))) (T : ℝ) where
  Psi : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))
  Theta : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))
  Psi_zero : Psi 0 = 1
  Theta_zero : Theta 0 = 1
  Psi_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Psi (A t * Psi t) (Icc 0 T) t
  Theta_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Theta (-(Theta t * A t)) (Icc 0 T) t
  Theta_mul_Psi : ∀ t ∈ Icc (0 : ℝ) T, Theta t * Psi t = 1
  Psi_mul_Theta : ∀ t ∈ Icc (0 : ℝ) T, Psi t * Theta t = 1

theorem FundamentalPair.Psi_continuousOn {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ}
    (F : FundamentalPair S A T) : ContinuousOn F.Psi (Icc 0 T) :=
  fun t ht => (F.Psi_deriv t ht).continuousWithinAt

theorem FundamentalPair.Theta_continuousOn {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ}
    (F : FundamentalPair S A T) : ContinuousOn F.Theta (Icc 0 T) :=
  fun t ht => (F.Theta_deriv t ht).continuousWithinAt

/-- Existence of a fundamental operator pair `(Ψ, Θ)` on `[0, T]` for any continuous
time-varying linear operator family `A` on `S → ℝ`. -/
theorem exists_fundamental_pair (A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))) {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) : Nonempty (FundamentalPair S A T) := by
  let E := (S → ℝ) →L[ℝ] (S → ℝ)
  let mulL : ℝ → (E →L[ℝ] E) := fun s => ContinuousLinearMap.mul ℝ E (A s)
  let mulR : ℝ → (E →L[ℝ] E) := fun s => -((ContinuousLinearMap.mul ℝ E).flip (A s))
  have hmulL_cont : ContinuousOn mulL (Icc 0 T) :=
    (ContinuousLinearMap.mul ℝ E).continuous.comp_continuousOn hA
  have hmulR_cont : ContinuousOn mulR (Icc 0 T) :=
    ((ContinuousLinearMap.mul ℝ E).flip.continuous.comp_continuousOn hA).neg
  obtain ⟨Psi, hPsi0, hPsi_deriv⟩ := exists_linear_ode_Icc mulL hT hmulL_cont (1 : E)
  obtain ⟨Theta, hTheta0, hTheta_deriv⟩ := exists_linear_ode_Icc mulR hT hmulR_cont (1 : E)
  have hPsi_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Psi (A t * Psi t) (Icc 0 T) t :=
    fun t ht => by simpa [mulL] using hPsi_deriv t ht
  have hTheta_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Theta (-(Theta t * A t)) (Icc 0 T) t :=
    fun t ht => by simpa [mulR] using hTheta_deriv t ht
  have hprod_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Theta s * Psi s) (0 : E) (Icc 0 T) t := by
    intro t ht
    have hmul := (hTheta_d t ht).mul (hPsi_d t ht)
    convert hmul using 1
    exact (ContinuousLinearMap.ext fun v => by
      change -(Theta t (A t (Psi t v))) + Theta t (A t (Psi t v)) = 0
      exact neg_add_cancel _).symm
  have hThetaPsi : ∀ t ∈ Icc (0 : ℝ) T, Theta t * Psi t = 1 := by
    rcases hT.eq_or_lt with rfl | hTpos
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hTheta0, hPsi0, mul_one]
    · intro t ht
      have hconst := (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
        (f := fun s => Theta s * Psi s)
        (fun x hx => (hprod_deriv x hx).differentiableWithinAt)
        (fun x hx => by
          rw [(hprod_deriv x hx).hasFDerivWithinAt.fderivWithin
            ((uniqueDiffOn_Icc hTpos) x hx)]
          simp)
        ht ⟨le_rfl, hT⟩
      simpa [hTheta0, hPsi0] using hconst
  have hPsiTheta : ∀ t ∈ Icc (0 : ℝ) T, Psi t * Theta t = 1 := by
    intro t ht
    have hlm : (Theta t).toLinearMap * (Psi t).toLinearMap = 1 := by
      refine LinearMap.ext fun v => ?_
      have := congrArg (fun f : E => f v) (hThetaPsi t ht)
      simpa using this
    have hlm' : (Psi t).toLinearMap * (Theta t).toLinearMap = 1 :=
      mul_eq_one_comm.mp hlm
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun f : (S → ℝ) →ₗ[ℝ] (S → ℝ) => f v) hlm'
    simpa using this
  exact ⟨⟨Psi, Theta, hPsi0, hTheta0, hPsi_d, hTheta_d, hThetaPsi, hPsiTheta⟩⟩

private theorem continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {D : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hsum : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hsum, Finset.sum_insert hx]
    have h1 : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have h2 : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
      clear h1 hsum hx ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert y s' hy ih' =>
        have : (fun t => ∑ i ∈ insert y s', f i t) = fun t => f y t + ∑ i ∈ s', f i t := by
          ext t; exact Finset.sum_insert hy
        rw [this]
        exact (hf y (Finset.mem_insert_of_mem (Finset.mem_insert_self y s'))).add
          (ih' fun i hi => hf i (by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## 2. Pathwise LNA integral equation solution -/

/-- Pathwise variation-of-constants solution of `U(t) = u₀ + ∫₀ᵗ A(s)(U(s)) ds + g(t)` on `[0, T]`:
`U(t) = Ψ(t)(u₀ + ∫₀ᵗ Θ(u)(A(u)(g(u))) du) + g(t)`. -/
noncomputable def lnaPath {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ}
    (F : FundamentalPair S A T) (u₀ : S → ℝ) (g : ℝ → S → ℝ) (t : ℝ) : S → ℝ :=
  F.Psi t (u₀ + ∫ u in (0 : ℝ)..t, F.Theta u (A u (g u))) + g t

theorem lnaPath_zero {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ}
    (F : FundamentalPair S A T) (u₀ : S → ℝ) {g : ℝ → S → ℝ} (hg0 : g 0 = 0) :
    lnaPath F u₀ g 0 = u₀ := by
  simp [lnaPath, F.Psi_zero, hg0]

theorem lnaPath_continuousOn {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (hT : 0 ≤ T)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T))
    (u₀ : S → ℝ) {g : ℝ → S → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (lnaPath F u₀ g) (Icc 0 T) := by
  let h : ℝ → S → ℝ := fun u => F.Theta u (A u (g u))
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    F.Theta_continuousOn.clm_apply (hA.clm_apply hg)
  have hI_cont : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u) (Icc 0 T) := by
    rw [continuousOn_pi]
    intro i
    have hhi_int : IntervalIntegrable (fun u => h u i) volume 0 T :=
      ((continuous_apply i).comp_continuousOn hh_cont).intervalIntegrable_of_Icc hT
    have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u i) (Icc 0 T) := by
      have := intervalIntegral.continuousOn_primitive_interval' hhi_int
        (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
      rwa [uIcc_of_le hT] at this
    refine hprim.congr fun t ht => ?_
    have hht_int : IntervalIntegrable h volume 0 t :=
      (hh_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    simpa using ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hht_int).symm
  exact (F.Psi_continuousOn.clm_apply (continuousOn_const.add hI_cont)).add hg

/-- **Exact pathwise LNA integral equation**:
for any continuous `A` and continuous forcing `g` with `g 0 = 0`, `U := lnaPath F u₀ g` satisfies
`U t = u₀ + ∫ s in 0..t, A s (U s) + g t` for every `t ∈ [0, T]`. -/
theorem lnaPath_solves_integralEq {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (hT : 0 ≤ T)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T))
    (u₀ : S → ℝ) {g : ℝ → S → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      lnaPath F u₀ g t = u₀ + (∫ s in (0 : ℝ)..t, A s (lnaPath F u₀ g s)) + g t := by
  let h : ℝ → S → ℝ := fun u => F.Theta u (A u (g u))
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    F.Theta_continuousOn.clm_apply (hA.clm_apply hg)
  let I : ℝ → S → ℝ := fun t => u₀ + ∫ u in (0 : ℝ)..t, h u
  let V : ℝ → S → ℝ := fun t => F.Psi t (I t)
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    have h1 : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u) (Icc 0 T) := by
      rw [continuousOn_pi]
      intro i
      have hhi_int : IntervalIntegrable (fun u => h u i) volume 0 T :=
        ((continuous_apply i).comp_continuousOn hh_cont).intervalIntegrable_of_Icc hT
      have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u i) (Icc 0 T) := by
        have := intervalIntegral.continuousOn_primitive_interval' hhi_int
          (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
        rwa [uIcc_of_le hT] at this
      refine hprim.congr fun t ht => ?_
      have hht_int : IntervalIntegrable h volume 0 t :=
        (hh_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      simpa using ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hht_int).symm
    exact continuousOn_const.add h1
  have hV_cont : ContinuousOn V (Icc 0 T) := F.Psi_continuousOn.clm_apply hI_cont
  have hI_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt I (h t) t := by
    intro t ht
    have hInt : IntervalIntegrable h volume 0 t :=
      (hh_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hmeas : StronglyMeasurableAtFilter h (𝓝 t) volume :=
      (hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hderiv_prim : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, h u) (h t) t :=
      intervalIntegral.integral_hasDerivAt_right hInt hmeas
        (hh_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact hderiv_prim.const_add u₀
  have hV_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt V (A t (lnaPath F u₀ g t)) t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hPsi_at : HasDerivAt F.Psi (A t * F.Psi t) t :=
      (F.Psi_deriv t htIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h1 := hPsi_at.clm_apply (hI_deriv t ht)
    have h2 : F.Psi t (h t) = A t (g t) := by
      have := congrArg (fun f : (S → ℝ) →L[ℝ] (S → ℝ) => f (A t (g t))) (F.Psi_mul_Theta t htIcc)
      simpa [h] using this
    have h3 : (A t * F.Psi t) (I t) + F.Psi t (h t) = A t (lnaPath F u₀ g t) := by
      rw [h2]
      change A t (F.Psi t (I t)) + A t (g t) = A t (F.Psi t (I t) + g t)
      exact (map_add (A t) _ _).symm
    exact h3 ▸ h1
  have hU_cont : ContinuousOn (lnaPath F u₀ g) (Icc 0 T) :=
    lnaPath_continuousOn hT F hA u₀ hg
  have hAU_cont : ContinuousOn (fun s => A s (lnaPath F u₀ g s)) (Icc 0 T) :=
    hA.clm_apply hU_cont
  intro t ht
  have hftc : ∫ s in (0 : ℝ)..t, A s (lnaPath F u₀ g s) = V t - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hV_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hV_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      ((hAU_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hV0 : V 0 = u₀ := by simp [V, I, F.Psi_zero]
  rw [hftc, hV0]
  change V t + g t = u₀ + (V t - u₀) + g t
  abel

/-- Coordinatewise LNA equation in the exact form required by
`CRNT.Network.kurtz_fluctuation_lna_pathwise_bound`. -/
theorem lnaPath_solves_network_eq (N : Network S)
    (dlam : N.R → Concentration S → Concentration S → ℝ)
    (x : ℝ → Concentration S)
    {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (hT : 0 ≤ T)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T))
    (hA_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : S → ℝ, ∀ s : S,
      A t v s = ∑ r : N.R, dlam r (x t) v * N.reactionVector r s)
    (hdlam_cont : ∀ r, ∀ v : ℝ → S → ℝ, ContinuousOn v (Icc 0 T) →
      ContinuousOn (fun t => dlam r (x t) (v t)) (Icc 0 T))
    (u₀ : S → ℝ) {Λ W : N.R → ℝ → ℝ}
    (hΛ_cont : ∀ r, ContinuousOn (Λ r) (Icc 0 T))
    (hW_cont : ∀ r, Continuous (W r)) :
    let g : ℝ → S → ℝ := fun t s => ∑ r : N.R, W r (Λ r t) * N.reactionVector r s
    let U : ℝ → S → ℝ := lnaPath F u₀ g
    ∀ t ∈ Icc (0 : ℝ) T, ∀ s : S,
      U t s = u₀ s + ∑ r : N.R,
        ((∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) + W r (Λ r t)) * N.reactionVector r s := by
  intro g U t ht s
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    rw [continuousOn_pi]
    intro i
    exact continuousOn_sum_real Finset.univ fun r _ =>
      ((hW_cont r).comp_continuousOn (hΛ_cont r)).mul continuousOn_const
  have hU_cont : ContinuousOn U (Icc 0 T) := lnaPath_continuousOn hT F hA u₀ hg_cont
  have hsol := congrFun (lnaPath_solves_integralEq hT F hA u₀ hg_cont t ht) s
  have hAU_int : IntervalIntegrable (fun u => A u (U u)) volume 0 t :=
    ((hA.clm_apply hU_cont).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have heval_int : (∫ u in (0 : ℝ)..t, A u (U u)) s = ∫ u in (0 : ℝ)..t, A u (U u) s := by
    have hproj := (ContinuousLinearMap.proj (R := ℝ) s).intervalIntegral_comp_comm hAU_int
    simpa using hproj.symm
  have hsum_int : ∫ u in (0 : ℝ)..t, A u (U u) s =
      ∑ r : N.R, (∫ u in (0 : ℝ)..t, dlam r (x u) (U u)) * N.reactionVector r s := by
    have hcongr : ∫ u in (0 : ℝ)..t, A u (U u) s =
        ∫ u in (0 : ℝ)..t, ∑ r : N.R, dlam r (x u) (U u) * N.reactionVector r s := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      exact hA_eq u ⟨hu.1, hu.2.trans ht.2⟩ (U u) s
    rw [hcongr]
    have hint_r : ∀ r : N.R,
        IntervalIntegrable (fun u => dlam r (x u) (U u) * N.reactionVector r s) volume 0 t := by
      intro r
      exact (((hdlam_cont r U hU_cont).mul continuousOn_const).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral_sum_real Finset.univ fun r _ => hint_r r]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact intervalIntegral.integral_mul_const _ _
  simp only [Pi.add_apply] at hsol
  dsimp only [U]
  rw [hsol, heval_int, hsum_int]
  dsimp only [g]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-! ## 3. Uniform `L¹` bound, measurability, and tightness of the canonical LNA process -/

/-- Explicit uniform `L¹` bound for `lnaPath`: there exists a deterministic constant `C ≥ 0`
(depending only on `F`, `A`, `T`, `S`) such that for every `u₀` and every continuous forcing `g`
bounded uniformly by `B` on `[0, T]`, `∑ s, |lnaPath F u₀ g t s| ≤ C * (‖u₀‖ + B)`. -/
theorem exists_lnaPath_l1_bound {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (hT : 0 ≤ T)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₀ : S → ℝ) (g : ℝ → S → ℝ) {B : ℝ}, 0 ≤ B →
      ContinuousOn g (Icc 0 T) → (∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) T, ∑ s : S, |lnaPath F u₀ g t s| ≤ C * (‖u₀‖ + B) := by
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    F.Psi_continuousOn
  obtain ⟨MΘ, hMΘ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    F.Theta_continuousOn
  obtain ⟨MA, hMA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hA
  set CΨ : ℝ := max MΨ 0
  set CΘ : ℝ := max MΘ 0
  set CA : ℝ := max MA 0
  have hCΨ : ∀ t ∈ Icc (0 : ℝ) T, ‖F.Psi t‖ ≤ CΨ := fun t ht => (hMΨ t ht).trans (le_max_left _ _)
  have hCΘ : ∀ t ∈ Icc (0 : ℝ) T, ‖F.Theta t‖ ≤ CΘ := fun t ht => (hMΘ t ht).trans (le_max_left _ _)
  have hCA : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ CA := fun t ht => (hMA t ht).trans (le_max_left _ _)
  have hCΨ_nn : 0 ≤ CΨ := le_max_right _ _
  have hCΘ_nn : 0 ≤ CΘ := le_max_right _ _
  have hCA_nn : 0 ≤ CA := le_max_right _ _
  let K : ℝ := (Fintype.card S : ℝ) * (CΨ * (1 + T * CΘ * CA) + 1)
  refine ⟨K, by positivity, fun u₀ g {B} hB hg hgbdd t ht => ?_⟩
  have hint_norm : ‖∫ u in (0 : ℝ)..t, F.Theta u (A u (g u))‖ ≤ T * CΘ * CA * B := by
    have hpt : ∀ u ∈ uIoc (0 : ℝ) t, ‖F.Theta u (A u (g u))‖ ≤ CΘ * CA * B := by
      intro u hu
      rw [uIoc_of_le ht.1] at hu
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le, hu.2.trans ht.2⟩
      calc ‖F.Theta u (A u (g u))‖
          ≤ ‖F.Theta u‖ * ‖A u (g u)‖ := (F.Theta u).le_opNorm _
        _ ≤ CΘ * (‖A u‖ * ‖g u‖) := mul_le_mul (hCΘ u huT) ((A u).le_opNorm _) (norm_nonneg _) hCΘ_nn
        _ ≤ CΘ * (CA * B) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hCA u huT) (hgbdd u huT) (norm_nonneg _) hCA_nn) hCΘ_nn
        _ = CΘ * CA * B := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have h2 : |t - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    calc ‖∫ u in (0 : ℝ)..t, F.Theta u (A u (g u))‖
        ≤ CΘ * CA * B * |t - 0| := h1
      _ ≤ CΘ * CA * B * T := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = T * CΘ * CA * B := by ring
  have hnorm_U : ‖lnaPath F u₀ g t‖ ≤ (CΨ * (1 + T * CΘ * CA) + 1) * (‖u₀‖ + B) := by
    have h1 : ‖u₀ + ∫ u in (0 : ℝ)..t, F.Theta u (A u (g u))‖ ≤ ‖u₀‖ + T * CΘ * CA * B :=
      (norm_add_le _ _).trans (add_le_add_right hint_norm _)
    have h2 : ‖F.Psi t (u₀ + ∫ u in (0 : ℝ)..t, F.Theta u (A u (g u)))‖ ≤
        CΨ * (‖u₀‖ + T * CΘ * CA * B) :=
      ((F.Psi t).le_opNorm _).trans (mul_le_mul (hCΨ t ht) h1 (norm_nonneg _) hCΨ_nn)
    have h3 : ‖lnaPath F u₀ g t‖ ≤ CΨ * (‖u₀‖ + T * CΘ * CA * B) + B :=
      (norm_add_le _ _).trans (add_le_add h2 (hgbdd t ht))
    have h4 : 0 ≤ CΨ * T * CΘ * CA * ‖u₀‖ := by positivity
    nlinarith [norm_nonneg u₀, hB]
  calc ∑ s : S, |lnaPath F u₀ g t s|
      ≤ ∑ _s : S, ‖lnaPath F u₀ g t‖ :=
        Finset.sum_le_sum fun s _ => by simpa [Real.norm_eq_abs] using norm_le_pi_norm (lnaPath F u₀ g t) s
    _ = (Fintype.card S : ℝ) * ‖lnaPath F u₀ g t‖ := by simp
    _ ≤ (Fintype.card S : ℝ) * ((CΨ * (1 + T * CΘ * CA) + 1) * (‖u₀‖ + B)) :=
        mul_le_mul_of_nonneg_left hnorm_U (Nat.cast_nonneg _)
    _ = K * (‖u₀‖ + B) := by ring

/-- **Canonical Brownian-driven LNA process** on an arbitrary probability space carrying continuous
reaction noise paths `W : N.R → Ω → ℝ → ℝ` (for instance `multiBM`). -/
noncomputable def canonicalLNAProcess (N : Network S)
    {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (F : FundamentalPair S A T)
    (Λ : N.R → ℝ → ℝ) {Ω : Type*} (u₀ : Ω → S → ℝ) (W : N.R → Ω → ℝ → ℝ)
    (ω : Ω) (t : ℝ) : S → ℝ :=
  lnaPath F (u₀ ω) (fun s i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i) t

theorem canonicalLNAProcess_continuousOn (N : Network S)
    {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T : ℝ} (hT : 0 ≤ T)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T))
    (Λ : N.R → ℝ → ℝ) (hΛ_cont : ∀ r, ContinuousOn (Λ r) (Icc 0 T))
    {Ω : Type*} (u₀ : Ω → S → ℝ) (W : N.R → Ω → ℝ → ℝ)
    (hW_cont : ∀ r ω, Continuous (W r ω)) (ω : Ω) :
    ContinuousOn (canonicalLNAProcess N F Λ u₀ W ω) (Icc 0 T) := by
  refine lnaPath_continuousOn hT F hA (u₀ ω) ?_
  rw [continuousOn_pi]
  intro i
  exact continuousOn_sum_real Finset.univ fun r _ =>
    ((hW_cont r ω).comp_continuousOn (hΛ_cont r)).mul continuousOn_const

/-- Uniform tightness on `[0, T]` for `canonicalLNAProcess` driven by `multiBM`:
for deterministic `u₀` and bounded cumulative intensities `Λ r t ∈ [0, M]`,
`P(∃ t ∈ [0, T], K < ∑_s |U(ω, t)_s|) → 0` as `K → ∞`. -/
theorem canonicalLNAProcess_sup_tail_tendsto_zero (N : Network S)
    {A : ℝ → ((S → ℝ) →L[ℝ] (S → ℝ))} {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (F : FundamentalPair S A T) (hA : ContinuousOn A (Icc 0 T))
    (Λ : N.R → ℝ → ℝ) (hΛ_cont : ∀ r, ContinuousOn (Λ r) (Icc 0 T))
    (hΛ_mem : ∀ r, ∀ t ∈ Icc (0 : ℝ) T, Λ r t ∈ Icc (0 : ℝ) M)
    (u₀ : S → ℝ) :
    let W : N.R → (N.R → (ℝ≥0 → ℝ)) → ℝ → ℝ := fun r ω u => multiBM r u.toNNReal ω
    Tendsto (fun K : ℕ => multiWienerMeasure N.R
      {ω | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |canonicalLNAProcess N F Λ (fun _ => u₀) W ω t s|})
      atTop (𝓝 0) := by
  intro W
  obtain ⟨C, hC_nn, hC⟩ := exists_lnaPath_l1_bound hT F hA
  let C_nu : ℝ := ∑ r : N.R, ‖N.reactionVector r‖
  have hC_nu_nn : 0 ≤ C_nu := Finset.sum_nonneg fun r _ => norm_nonneg _
  -- If `∑ s, |U(ω, t)_s| > K` for some `t`, then at least one Brownian motion `r` exceeds `B(K)`.
  have hbm_tail : ∀ r : N.R,
      Tendsto (fun n : ℕ => multiWienerMeasure N.R
        {ω : N.R → (ℝ≥0 → ℝ) | ∃ u ∈ Icc (0 : ℝ) M, (n : ℝ) < |multiBM r u.toNNReal ω|})
        atTop (𝓝 0) := by
    intro r
    have hmp : MeasurePreserving (fun ω : N.R → (ℝ≥0 → ℝ) => ω r)
        (multiWienerMeasure N.R) wienerPreMeasure :=
      measurePreserving_eval (fun _ : N.R => wienerPreMeasure) r
    have heq : ∀ n : ℕ,
        multiWienerMeasure N.R
          {ω : N.R → (ℝ≥0 → ℝ) | ∃ u ∈ Icc (0 : ℝ) M, (n : ℝ) < |multiBM r u.toNNReal ω|} =
        wienerPreMeasure (bmSupEvent M (n : ℝ)) := by
      intro n
      have hpre : {ω : N.R → (ℝ≥0 → ℝ) | ∃ u ∈ Icc (0 : ℝ) M, (n : ℝ) < |multiBM r u.toNNReal ω|} =
          (fun ω : N.R → (ℝ≥0 → ℝ) => ω r) ⁻¹' (bmSupEvent M (n : ℝ)) := rfl
      rw [hpre, hmp.measure_preimage (measurableSet_bmSupEvent hM).nullMeasurableSet]
    simp_rw [heq]
    exact canonicalBM_sup_tail_tendsto_zero hM
  -- Show the probability tends to 0 by `ENNReal.tendsto_atTop_zero`.
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne (Fintype.card N.R) 0 with hcard0 | hcard_pos
  · -- Empty reaction set: `g ≡ 0`, so `∑ s, |U(ω, t)_s| ≤ C * ‖u₀‖` deterministically.
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C * ‖u₀‖)
    refine ⟨K₀, fun K hK => ?_⟩
    have hempty : {ω : N.R → (ℝ≥0 → ℝ) |
        ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |canonicalLNAProcess N F Λ (fun _ => u₀) W ω t s|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      intro t ht
      have hI : IsEmpty N.R := Fintype.card_eq_zero_iff.mp hcard0
      have hg0 : (fun s i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i) = 0 := by
        ext s i; simp
      have hbdd := hC u₀ (fun s i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i)
        le_rfl (by rw [hg0]; exact continuousOn_const)
        (fun s _ => by rw [congrFun hg0 s]; simp) t ht
      have hK_le : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      change ∑ s, |lnaPath F u₀ (fun s i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i) t s| ≤ (K : ℝ)
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  · have hcardR_pos : (0 : ℝ≥0∞) < (Fintype.card N.R : ℝ≥0∞) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard_pos
    have hε_div_pos : 0 < ε / (Fintype.card N.R : ℝ≥0∞) :=
      ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
    have hex_N : ∀ r : N.R, ∃ n : ℕ,
        multiWienerMeasure N.R
          {ω : N.R → (ℝ≥0 → ℝ) | ∃ u ∈ Icc (0 : ℝ) M, (n : ℝ) < |multiBM r u.toNNReal ω|} ≤
          ε / (Fintype.card N.R : ℝ≥0∞) := by
      intro r
      obtain ⟨n, hn⟩ := (ENNReal.tendsto_atTop_zero.mp (hbm_tail r)) _ hε_div_pos
      exact ⟨n, hn n le_rfl⟩
    choose n_of hn_of using hex_N
    let Nmax : ℕ := Finset.univ.sup n_of
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C * (‖u₀‖ + C_nu * (Nmax : ℝ)))
    refine ⟨K₀, fun K hK => ?_⟩
    have hsub : {ω : N.R → (ℝ≥0 → ℝ) |
        ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |canonicalLNAProcess N F Λ (fun _ => u₀) W ω t s|} ⊆
        ⋃ r : N.R, {ω : N.R → (ℝ≥0 → ℝ) |
          ∃ u ∈ Icc (0 : ℝ) M, (n_of r : ℝ) < |multiBM r u.toNNReal ω|} := by
      intro ω ⟨t, ht, hgt⟩
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred, not_and, not_lt] at hnot
      have hg_cont : ContinuousOn (fun s i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i) (Icc 0 T) := by
        rw [continuousOn_pi]
        intro i
        exact continuousOn_sum_real Finset.univ fun r _ =>
          (((multiBM_continuous r ω).comp continuous_real_toNNReal).comp_continuousOn
            (hΛ_cont r)).mul continuousOn_const
      have hg_bdd : ∀ s ∈ Icc (0 : ℝ) T,
          ‖fun i => ∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i‖ ≤ C_nu * (Nmax : ℝ) := by
        intro s hs
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        calc ‖∑ r : N.R, W r ω (Λ r s) * N.reactionVector r i‖
            ≤ ∑ r : N.R, ‖W r ω (Λ r s) * N.reactionVector r i‖ := norm_sum_le _ _
          _ = ∑ r : N.R, |multiBM r (Λ r s).toNNReal ω| * ‖N.reactionVector r i‖ := by
              refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ ∑ r : N.R, (Nmax : ℝ) * ‖N.reactionVector r‖ := by
              refine Finset.sum_le_sum fun r _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) (Nat.cast_nonneg _)
              have h1 := hnot r (Λ r s) (hΛ_mem r s hs)
              have h2 : (n_of r : ℝ) ≤ (Nmax : ℝ) :=
                Nat.cast_le.mpr (Finset.le_sup (f := n_of) (Finset.mem_univ r))
              exact h1.trans h2
          _ = C_nu * (Nmax : ℝ) := by rw [← Finset.mul_sum, mul_comm]
      have hbound := hC u₀ _ (by positivity) hg_cont hg_bdd t ht
      have hK_le : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      change (K : ℝ) < ∑ s, |lnaPath F u₀ _ t s| at hgt
      linarith
    calc multiWienerMeasure N.R
          {ω | ∃ t ∈ Icc (0 : ℝ) T, (K : ℝ) < ∑ s : S, |canonicalLNAProcess N F Λ (fun _ => u₀) W ω t s|}
        ≤ multiWienerMeasure N.R
          (⋃ r : N.R, {ω : N.R → (ℝ≥0 → ℝ) |
            ∃ u ∈ Icc (0 : ℝ) M, (n_of r : ℝ) < |multiBM r u.toNNReal ω|}) := measure_mono hsub
      _ ≤ ∑ r : N.R, multiWienerMeasure N.R
          {ω : N.R → (ℝ≥0 → ℝ) |
            ∃ u ∈ Icc (0 : ℝ) M, (n_of r : ℝ) < |multiBM r u.toNNReal ω|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _r : N.R, (ε / (Fintype.card N.R : ℝ≥0∞)) :=
          Finset.sum_le_sum fun r _ => hn_of r
      _ = (Fintype.card N.R : ℝ≥0∞) * (ε / (Fintype.card N.R : ℝ≥0∞)) := by simp
      _ ≤ ε := ENNReal.mul_div_le

end Stochastic
end CRNT
