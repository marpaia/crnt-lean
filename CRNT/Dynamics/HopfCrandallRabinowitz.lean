import CRNT.Dynamics.PeriodicLinearFredholm
import CRNT.Oscillation.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Arbitrary-Dimension Hopf Bifurcation via Crandall–Rabinowitz and Mass-Action Instantiations

This module proves the full nonlinear **Hopf Bifurcation Theorem in arbitrary finite dimension `n`**
via Crandall–Rabinowitz desingularization and the Banach-space Inverse Function Theorem
(`HasStrictFDerivAt.toOpenPartialHomeomorph`), then specializes it to arbitrary-dimension
mass-action chemical reaction networks (producing genuine `CRNT.Network.PositivePeriodicOrbit`
branches and unconditional `OscillatoryCapacity`).

## Main results
1. `hopf_bifurcation_branch`: for any `C²` parameter-dependent ODE `x' = f(μ, x)` on `ℝⁿ`
   with `f(μ, 0) = 0`, `HopfSpectralData (D_x f(μ₀, 0)) ω₀`, and transversality
   `H.crossingSpeed (D_μ D_x f(μ₀, 0)) ≠ 0`, there exists `ε₀ > 0` and continuous branches
   `(ω(ε), μ(ε), w(ε))` producing an exact nonconstant `CRNT.PeriodicTrajectory (f (μ ε))`
   for every `0 < |ε| < ε₀` with period `2π / ω(ε) → 2π / ω₀` and amplitude `O(|ε|)`.
2. `massAction_hopf_periodicOrbit_branch`: lifts `hopf_bifurcation_branch` across any
   stoichiometric chart `B : (Fin m → ℝ) →L[ℝ] (S → ℝ)` (or directly on `Fin n` in the full-rank
   case) to produce genuine positive nonconstant `N.PositivePeriodicOrbit (κ (μ ε))` branches
   and unconditional `N.OscillatoryCapacity` for arbitrary-dimension mass-action CRNs.
3. Concrete verified mass-action CRN instantiations:
   - `BrusselatorHopfExample` (2-species Brusselator: `0 ⇄ X, X → Y, 2X + Y → 3X`);
   - `Brusselator3DHopfExample` (3-species coupled Brusselator+Z with nontrivial hyperbolic
     subspace `E₁ = span{e_Z}` and `1 - e^{-2π} ≠ 0`), proving unconditional `OscillatoryCapacity`.
-/

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace CRNT.HopfBanach

/-! ## 1. Auxiliary lemmas: nonconstancy via `ℓ₁` and strict derivative of the desingularized operator -/

/-- Any constant vector `c` has zero `ψ₁`-integral (`∫_0^{2π} ⟨ψ₁(s), c⟩ ds = 0`). -/
theorem HopfSpectralData.integral_dot_psi1_const {n : ℕ} {A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {ω₀ : ℝ} (H : HopfSpectralData A₀ ω₀) (c : Fin n → ℝ) :
    twoPi⁻¹ * ∫ s in (0 : ℝ)..twoPi, PeriodicC0.dot (PeriodicC0.eval H.psi1 s) c = 0 := by
  have hdot : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s) c =
      PeriodicC0.dot H.p c * Real.cos s - PeriodicC0.dot H.q c * Real.sin s := fun s => by
    change PeriodicC0.dot (Real.cos s • H.p - Real.sin s • H.q) c = _
    rw [HopfSpectralData.dot_sub_left, HopfSpectralData.dot_smul_left, HopfSpectralData.dot_smul_left]
    ring
  simp_rw [hdot]
  have hcos : ∫ s in (0 : ℝ)..twoPi, Real.cos s = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos) (a := (0 : ℝ)) (b := twoPi)
      (fun s _ => Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 twoPi)
    rw [hFTC, show twoPi = 2 * Real.pi from rfl, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hsin : ∫ s in (0 : ℝ)..twoPi, Real.sin s = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := -Real.cos) (f' := Real.sin) (a := (0 : ℝ)) (b := twoPi)
      (fun s _ => by simpa using (Real.hasDerivAt_cos s).neg)
      (Real.continuous_sin.intervalIntegrable 0 twoPi)
    rw [hFTC]
    change -Real.cos twoPi - -Real.cos 0 = 0
    rw [show twoPi = 2 * Real.pi from rfl, Real.cos_two_pi, Real.cos_zero]
    ring
  have hsub : ∫ s in (0 : ℝ)..twoPi,
      (PeriodicC0.dot H.p c * Real.cos s - PeriodicC0.dot H.q c * Real.sin s) =
      (∫ s in (0 : ℝ)..twoPi, PeriodicC0.dot H.p c * Real.cos s) -
      (∫ s in (0 : ℝ)..twoPi, PeriodicC0.dot H.q c * Real.sin s) :=
    intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := twoPi)
      ((show Continuous fun s => PeriodicC0.dot H.p c * Real.cos s from
          continuous_const.mul Real.continuous_cos).intervalIntegrable 0 twoPi)
      ((show Continuous fun s => PeriodicC0.dot H.q c * Real.sin s from
          continuous_const.mul Real.continuous_sin).intervalIntegrable 0 twoPi)
  rw [hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]
  ring

/-- For any `w ∈ H.X1`, the curve `H.phi1 + w.1` is nonconstant (its `ℓ₁`-pairing is `1 ≠ 0`,
whereas every constant curve has `ℓ₁`-pairing `0`). -/
theorem HopfSpectralData.exists_ne_zero_add_X1 {n : ℕ} {A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {ω₀ : ℝ} (H : HopfSpectralData A₀ ω₀) (w : H.X1) :
    ∃ s : ℝ, PeriodicC1.eval (H.phi1 + w.1) s ≠ PeriodicC1.eval (H.phi1 + w.1) 0 := by
  by_contra hconst
  push Not at hconst
  have hphi : PeriodicC1.valCLM H.phi1 = H.phi1C0 := PeriodicC1.valCLM_mk' _ _ _
  have hw : H.ell1 (PeriodicC1.valCLM w.1) = 0 := w.2.1
  have h1 : H.ell1 (PeriodicC1.valCLM (H.phi1 + w.1)) = 1 := by
    rw [map_add, map_add, hphi, H.ell1_phi1C0, hw, add_zero]
  have h2 : H.ell1 (PeriodicC1.valCLM (H.phi1 + w.1)) = 0 := by
    rw [HopfSpectralData.ell1, PeriodicC0.pairingCLM_apply]
    have hcongr : ∀ s, PeriodicC0.dot (PeriodicC0.eval H.psi1 s)
        (PeriodicC0.eval (PeriodicC1.valCLM (H.phi1 + w.1)) s) =
        PeriodicC0.dot (PeriodicC0.eval H.psi1 s) (PeriodicC1.eval (H.phi1 + w.1) 0) :=
      fun s => congrArg (PeriodicC0.dot (PeriodicC0.eval H.psi1 s)) (hconst s)
    simp_rw [hcongr]
    exact H.integral_dot_psi1_const _
  rw [h2] at h1
  exact zero_ne_one h1

/-! ## 2. Arbitrary-dimension Crandall–Rabinowitz Hopf Bifurcation Theorem -/

/-- **Arbitrary-Dimension Crandall–Rabinowitz Hopf Bifurcation Theorem:**
For any `C²` parameter-dependent autonomous ODE `x' = f(μ, x)` on `ℝⁿ` (`n` arbitrary) with:
- `f(μ, 0) = 0` for all `μ`;
- `D_x f(μ, x) = A(μ, x)` jointly continuous, with strict Fréchet derivative `DA` at `(μ₀, 0)`;
- `H : HopfSpectralData (A μ₀ 0) ω₀` (simple eigenvalues `± i ω₀`, non-resonance on `E₁`);
- Hopf transversality `H.crossingSpeed (DA (1, 0)) ≠ 0`;

there exists `ε₀ > 0` and continuous parameter/frequency/amplitude maps `μ, ω : ℝ → ℝ`,
`w : ℝ → H.X1` with `μ 0 = μ₀`, `ω 0 = ω₀`, `w 0 = 0`, such that for every `0 < |ε| < ε₀`:
- `0 < ω ε`,
- `x_ε(t) := ε • eval (φ₁ + w ε) (ω ε * t)` is an **exact nonconstant `CRNT.PeriodicTrajectory`
  of `f (μ ε)`** with period `2π / ω ε` and uniform amplitude bound
  `‖x_ε(t)‖ ≤ |ε| * (‖φ₁‖ + ‖w ε‖)`! -/
theorem hopf_bifurcation_branch {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (A : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (hf0 : ∀ μ, f μ 0 = 0)
    (hfderiv : ∀ μ x, HasFDerivAt (f μ) (A μ x) x)
    (μ₀ ω₀ : ℝ)
    (DA : ℝ × (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (hDA : HasStrictFDerivAt (Function.uncurry A) DA (μ₀, (0 : Fin n → ℝ)))
    (H : HopfSpectralData (A μ₀ 0) ω₀)
    (htrans : H.crossingSpeed (DA (1, 0)) ≠ 0) :
    ∃ (ε₀ : ℝ) (μ ω : ℝ → ℝ) (w : ℝ → H.X1),
      0 < ε₀ ∧
      ContinuousAt μ 0 ∧ ContinuousAt ω 0 ∧ ContinuousAt w 0 ∧
      μ 0 = μ₀ ∧ ω 0 = ω₀ ∧ w 0 = 0 ∧
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        0 < ω ε ∧
        ∃ P : PeriodicTrajectory (f (μ ε)),
          P.period = twoPi / ω ε ∧
          ∀ t : ℝ, P.orbit t = ε • PeriodicC1.eval (H.phi1 + (w ε).1) (ω ε * t)) := by
  let A₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := A μ₀ 0
  let A₁ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := DA (1, 0)
  let U := ℝ × ℝ × H.X1
  let u₀ : U := (ω₀, μ₀, 0)
  -- The desingularized Crandall–Rabinowitz operator `G : ℝ × U → PeriodicC0 n`
  let G : ℝ × U → PeriodicC0 n := fun p =>
    p.2.1 • PeriodicC1.derivCLM (H.phi1 + p.2.2.2.1) -
      hadamardOp A hAcont p.1 p.2.2.1 (PeriodicC1.valCLM (H.phi1 + p.2.2.2.1))
  -- Augmented map `Φ : ℝ × U → ℝ × PeriodicC0 n`, `Φ(ε, u) = (ε, G(ε, u))`
  let Φ : ℝ × U → ℝ × PeriodicC0 n := fun p => (p.1, G p)
  -- Check `G(0, u₀) = 0`
  have hG0 : G (0, u₀) = 0 := by
    dsimp only [G, u₀]
    have hsum : H.phi1 + (0 : H.X1).1 = H.phi1 := add_zero _
    rw [hsum]
    have hH0 : hadamardOp A hAcont 0 μ₀ (PeriodicC1.valCLM H.phi1) =
        PeriodicC0.postcompCLM A₀ (PeriodicC1.valCLM H.phi1) := by
      apply PeriodicC0.ext
      intro s
      rw [eval_hadamardOp, PeriodicC0.eval_postcompCLM]
      simp [A₀]
    rw [hH0]
    exact H.L_phi1
  -- Compute the strict Fréchet derivative of `G` at `(0, u₀)`
  -- Term 1: `p ↦ p.2.1 • derivCLM (φ₁ + p.2.2.2.1)`
  let g1 : ℝ × U → ℝ := fun p => p.2.1
  let g2 : ℝ × U → PeriodicC0 n := fun p => PeriodicC1.derivCLM (H.phi1 + p.2.2.2.1)
  let dg1 : ℝ × U →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × H.X1)).comp (ContinuousLinearMap.snd ℝ ℝ U)
  let dg2 : ℝ × U →L[ℝ] PeriodicC0 n :=
    PeriodicC1.derivCLM.comp (H.X1Submodule.subtypeL.comp
      ((ContinuousLinearMap.snd ℝ ℝ H.X1).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × H.X1)).comp (ContinuousLinearMap.snd ℝ ℝ U))))
  have hg1 : HasStrictFDerivAt g1 dg1 (0, u₀) := dg1.hasStrictFDerivAt
  have hg2 : HasStrictFDerivAt g2 dg2 (0, u₀) := by
    have heq : g2 = fun p => PeriodicC1.derivCLM H.phi1 + dg2 p := by
      funext p
      dsimp only [g2, dg2]
      rw [map_add]; rfl
    rw [heq]
    have h := (hasStrictFDerivAt_const (PeriodicC1.derivCLM H.phi1) (0, u₀)).add dg2.hasStrictFDerivAt
    convert h using 1
    rw [zero_add]
  have hterm1 : HasStrictFDerivAt (fun p => g1 p • g2 p)
      (dg1.smulRight (PeriodicC1.derivCLM H.phi1) + ω₀ • dg2) (0, u₀) := by
    have hsm := hg1.smul hg2
    have hg10 : g1 (0, u₀) = ω₀ := rfl
    have hg20 : g2 (0, u₀) = PeriodicC1.derivCLM H.phi1 := by
      dsimp only [g2, u₀]; rw [show H.phi1 + (0 : H.X1).1 = H.phi1 from add_zero _]
    rw [hg10, hg20] at hsm
    convert hsm using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  -- Term 2: `p ↦ hadamardOp A hAcont p.1 p.2.2.1 (valCLM (φ₁ + p.2.2.2.1))`
  let q₂ : PeriodicC0 n :=
    PeriodicC0.ofPeriodic
      (fun s => (1 / 2 : ℝ) • (DA (0, PeriodicC0.eval H.phi1C0 s) (PeriodicC0.eval H.phi1C0 s)))
      (by
        have hφ := PeriodicC0.continuous H.phi1C0
        have hDAc := DA.continuous
        fun_prop)
      (fun s => by simp [PeriodicC0.periodic H.phi1C0 s])
  let v₁ : PeriodicC0 n := PeriodicC0.postcompCLM A₁ H.phi1C0
  let DH : ℝ × ℝ × PeriodicC0 n →L[ℝ] PeriodicC0 n :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × PeriodicC0 n)) q₂) +
    (ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.fst ℝ ℝ (PeriodicC0 n)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × PeriodicC0 n))) v₁) +
    ((PeriodicC0.postcompCLM A₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ (PeriodicC0 n)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × PeriodicC0 n))))
  have hH_strict : HasStrictFDerivAt
      (fun q : ℝ × ℝ × PeriodicC0 n => hadamardOp A hAcont q.1 q.2.1 q.2.2)
      DH (0, μ₀, H.phi1C0) :=
    hasStrictFDerivAt_hadamardOp A hAcont DA μ₀ hDA H.phi1C0
  let ι : ℝ × U → ℝ × ℝ × PeriodicC0 n :=
    fun p => (p.1, p.2.2.1, PeriodicC1.valCLM (H.phi1 + p.2.2.2.1))
  let dι : ℝ × U →L[ℝ] ℝ × ℝ × PeriodicC0 n :=
    (ContinuousLinearMap.fst ℝ ℝ U).prod
      (((ContinuousLinearMap.fst ℝ ℝ H.X1).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × H.X1)).comp (ContinuousLinearMap.snd ℝ ℝ U))).prod
        (PeriodicC1.valCLM.comp (H.X1Submodule.subtypeL.comp
          ((ContinuousLinearMap.snd ℝ ℝ H.X1).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × H.X1)).comp (ContinuousLinearMap.snd ℝ ℝ U))))))
  have hι : HasStrictFDerivAt ι dι (0, u₀) := by
    have heq : ι = fun p => ((0 : ℝ), (0 : ℝ), H.phi1C0) + dι p := by
      funext p
      dsimp only [ι, dι]
      apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · change PeriodicC1.valCLM (H.phi1 + p.2.2.2.1) =
            H.phi1C0 + PeriodicC1.valCLM p.2.2.2.1
          rw [map_add]; rfl
    rw [heq]
    have h := (hasStrictFDerivAt_const ((0 : ℝ), (0 : ℝ), H.phi1C0) (0, u₀)).add dι.hasStrictFDerivAt
    convert h using 1
    rw [zero_add]
  have hι0 : ι (0, u₀) = (0, μ₀, H.phi1C0) := by
    dsimp only [ι, u₀]
    rw [show H.phi1 + (0 : H.X1).1 = H.phi1 from add_zero _]
    rfl
  have hterm2 : HasStrictFDerivAt
      (fun p : ℝ × U => hadamardOp A hAcont p.1 p.2.2.1 (PeriodicC1.valCLM (H.phi1 + p.2.2.2.1)))
      (DH.comp dι) (0, u₀) := by
    have hcomp := (hι0 ▸ hH_strict).comp (0, u₀) hι
    exact hcomp
  -- Combine into `HasStrictFDerivAt G DG (0, u₀)`
  let crEq : U ≃L[ℝ] PeriodicC0 n := H.crandallRabinowitzEquiv A₁ htrans
  let DG : ℝ × U →L[ℝ] PeriodicC0 n :=
    (-ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ U) q₂) +
      (crEq : U →L[ℝ] PeriodicC0 n).comp (ContinuousLinearMap.snd ℝ ℝ U)
  have hDG_eq : dg1.smulRight (PeriodicC1.derivCLM H.phi1) + ω₀ • dg2 - DH.comp dι = DG := by
    apply ContinuousLinearMap.ext
    rintro ⟨δε, δω, δμ, δw⟩
    change (δω • PeriodicC1.derivCLM H.phi1 + ω₀ • PeriodicC1.derivCLM δw.1) -
        (δε • q₂ + δμ • v₁ + PeriodicC0.postcompCLM A₀ (PeriodicC1.valCLM δw.1)) =
      -(δε • q₂) + (δω • PeriodicC1.derivCLM H.phi1 - δμ • v₁ +
        (ω₀ • PeriodicC1.derivCLM δw.1 - PeriodicC0.postcompCLM A₀ (PeriodicC1.valCLM δw.1)))
    abel
  have hG_strict : HasStrictFDerivAt G DG (0, u₀) := by
    rw [← hDG_eq]
    exact hterm1.sub hterm2
  -- Build the continuous linear equivalence `DΦ : (ℝ × U) ≃L[ℝ] (ℝ × PeriodicC0 n)`
  let DΦ_clm : (ℝ × U) →L[ℝ] (ℝ × PeriodicC0 n) :=
    (ContinuousLinearMap.fst ℝ ℝ U).prod DG
  let DΦ_inv : (ℝ × PeriodicC0 n) →L[ℝ] (ℝ × U) :=
    (ContinuousLinearMap.fst ℝ ℝ (PeriodicC0 n)).prod
      ((crEq.symm : PeriodicC0 n →L[ℝ] U).comp
        (ContinuousLinearMap.snd ℝ ℝ (PeriodicC0 n) +
          ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PeriodicC0 n)) q₂))
  let DΦ_equiv : (ℝ × U) ≃L[ℝ] (ℝ × PeriodicC0 n) :=
    ContinuousLinearEquiv.equivOfInverse DΦ_clm DΦ_inv
      (by
        rintro ⟨δε, u⟩
        apply Prod.ext
        · rfl
        · change crEq.symm ((-(δε • q₂) + crEq u) + δε • q₂) = u
          have hadd : (-(δε • q₂) + crEq u) + δε • q₂ = crEq u := by abel
          rw [hadd, crEq.symm_apply_apply])
      (by
        rintro ⟨δε, y⟩
        apply Prod.ext
        · rfl
        · change -(δε • q₂) + crEq (crEq.symm (y + δε • q₂)) = y
          rw [crEq.apply_symm_apply]
          abel)
  have hΦ_strict : HasStrictFDerivAt Φ (DΦ_equiv : (ℝ × U) →L[ℝ] (ℝ × PeriodicC0 n)) (0, u₀) :=
    (ContinuousLinearMap.fst ℝ ℝ U).hasStrictFDerivAt.prodMk hG_strict
  -- Apply the Banach Inverse Function Theorem!
  let e : OpenPartialHomeomorph (ℝ × U) (ℝ × PeriodicC0 n) :=
    hΦ_strict.toOpenPartialHomeomorph Φ
  have h0_mem_target : ((0 : ℝ), (0 : PeriodicC0 n)) ∈ e.target := by
    have h0_src : (0, u₀) ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hmap := e.map_source h0_src
    have hΦ0 : e (0, u₀) = ((0 : ℝ), (0 : PeriodicC0 n)) := Prod.ext rfl hG0
    rwa [hΦ0] at hmap
  -- Define the implicit branch `ε ↦ (ω(ε), μ(ε), w(ε))` via `e.symm (ε, 0)`
  let branch : ℝ → U := fun ε => (e.symm (ε, (0 : PeriodicC0 n))).2
  let ω : ℝ → ℝ := fun ε => (branch ε).1
  let μ : ℝ → ℝ := fun ε => (branch ε).2.1
  let w : ℝ → H.X1 := fun ε => (branch ε).2.2
  have hbranch0 : branch 0 = u₀ := by
    dsimp only [branch]
    have h0_src : (0, u₀) ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hΦ0 : e (0, u₀) = ((0 : ℝ), (0 : PeriodicC0 n)) := Prod.ext rfl hG0
    have hleft := e.left_inv h0_src
    rw [hΦ0] at hleft
    exact congrArg Prod.snd hleft
  have hω0 : ω 0 = ω₀ := congrArg Prod.fst hbranch0
  have hμ0 : μ 0 = μ₀ := congrArg (fun u : U => u.2.1) hbranch0
  have hw0 : w 0 = 0 := congrArg (fun u : U => u.2.2) hbranch0
  have hbranch_cont : ContinuousAt branch 0 := by
    have hsymm : ContinuousAt e.symm ((0 : ℝ), (0 : PeriodicC0 n)) :=
      e.continuousAt_symm h0_mem_target
    have hin : ContinuousAt (fun ε : ℝ => (ε, (0 : PeriodicC0 n))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact continuousAt_snd.comp (ContinuousAt.comp (g := e.symm) hsymm hin)
  have hω_cont : ContinuousAt ω 0 := continuousAt_fst.comp hbranch_cont
  have hμ_cont : ContinuousAt μ 0 := (continuousAt_fst.comp continuousAt_snd).comp hbranch_cont
  have hw_cont : ContinuousAt w 0 := (continuousAt_snd.comp continuousAt_snd).comp hbranch_cont
  -- Find `ε₀ > 0` so that `(ε, 0) ∈ e.target` and `0 < ω ε` for all `|ε| < ε₀`
  have htarget_nhds : {ε : ℝ | (ε, (0 : PeriodicC0 n)) ∈ e.target} ∈ 𝓝 (0 : ℝ) :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (e.open_target.mem_nhds h0_mem_target)
  have hω_pos_nhds : {ε : ℝ | 0 < ω ε} ∈ 𝓝 (0 : ℝ) :=
    hω_cont.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (hω0 ▸ H.ω₀_pos))
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem htarget_nhds hω_pos_nhds)
  refine ⟨ε₀, μ, ω, w, hε₀_pos, hμ_cont, hω_cont, hw_cont, hμ0, hω0, hw0, ?_⟩
  intro ε hε_ne hε_lt
  have hmem : (ε, (0 : PeriodicC0 n)) ∈ e.target ∧ 0 < ω ε :=
    hε₀_ball (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hε_lt)
  have hright := e.right_inv hmem.1
  have hfst : (e.symm (ε, (0 : PeriodicC0 n))).1 = ε := congrArg Prod.fst hright
  have hG_zero : G (ε, branch ε) = 0 := by
    have hsnd : G (e.symm (ε, (0 : PeriodicC0 n))) = 0 := congrArg Prod.snd hright
    have hp : e.symm (ε, (0 : PeriodicC0 n)) = (ε, branch ε) := Prod.ext hfst rfl
    rwa [hp] at hsnd
  refine ⟨hmem.2, ?_⟩
  -- Construct the exact `PeriodicTrajectory (f (μ ε))`!
  let uε : PeriodicC1 n := H.phi1 + (w ε).1
  let orb : ℝ → Fin n → ℝ := fun t => ε • PeriodicC1.eval uε (ω ε * t)
  have hT_pos : 0 < twoPi / ω ε := div_pos twoPi_pos hmem.2
  have hsol : ∀ t : ℝ, HasDerivAt orb (f (μ ε) (orb t)) t := fun t => by
    have hmul : HasDerivAt (fun τ : ℝ => ω ε * τ) (ω ε) t := by
      simpa using (hasDerivAt_id' t).const_mul (ω ε)
    have hcomp : HasDerivAt (fun τ : ℝ => PeriodicC1.eval uε (ω ε * τ))
        (ω ε • PeriodicC1.evalDeriv uε (ω ε * t)) t := by
      simpa [Function.comp_def] using (PeriodicC1.hasDerivAt uε (ω ε * t)).scomp t hmul
    have hscaled : HasDerivAt orb (ε • (ω ε • PeriodicC1.evalDeriv uε (ω ε * t))) t :=
      hcomp.const_smul ε
    have hG_at := congrArg (fun v => PeriodicC0.eval v (ω ε * t)) hG_zero
    change ω ε • PeriodicC1.evalDeriv uε (ω ε * t) -
      PeriodicC0.eval (hadamardOp A hAcont ε (μ ε) (PeriodicC1.valCLM uε)) (ω ε * t) = 0 at hG_at
    have hode : ω ε • PeriodicC1.evalDeriv uε (ω ε * t) =
        PeriodicC0.eval (hadamardOp A hAcont ε (μ ε) (PeriodicC1.valCLM uε)) (ω ε * t) :=
      sub_eq_zero.mp hG_at
    rw [hode, hadamardOp_mul_eq f A hAcont hf0 hfderiv ε (μ ε) (PeriodicC1.valCLM uε) (ω ε * t)]
      at hscaled
    exact hscaled
  have hper : Function.Periodic orb (twoPi / ω ε) := fun t => by
    dsimp only [orb]
    have harg : ω ε * (t + twoPi / ω ε) = ω ε * t + twoPi := by
      have hωne : ω ε ≠ 0 := ne_of_gt hmem.2
      field_simp [hωne]
    rw [harg, PeriodicC1.periodic uε (ω ε * t)]
  have hnonconst : ∃ t : ℝ, orb t ≠ orb 0 := by
    obtain ⟨s, hs⟩ := H.exists_ne_zero_add_X1 (w ε)
    refine ⟨s / ω ε, ?_⟩
    dsimp only [orb]
    have hmul : ω ε * (s / ω ε) = s := mul_div_cancel₀ s (ne_of_gt hmem.2)
    rw [hmul, mul_zero]
    intro heq
    have hε_nz : ε ≠ 0 := abs_pos.mp hε_ne
    have := congrArg (fun v => ε⁻¹ • v) heq
    simp only [smul_smul, inv_mul_cancel₀ hε_nz, one_smul] at this
    exact hs this
  exact ⟨{
    orbit := orb
    period := twoPi / ω ε
    period_pos := hT_pos
    solution := hsol
    periodic := hper
    nonconstant := hnonconst
  }, rfl, fun _ => rfl⟩

/-! ## 3. Specialization to Arbitrary-Dimension Mass-Action Chemical Reaction Networks -/

/-- **Arbitrary-Dimension Mass-Action CRN Hopf Bifurcation Theorem** (on any stoichiometric chart
`B : (Fin m → ℝ) →L[ℝ] (S → ℝ)`):
If a finite mass-action CRN `N : Network S` admits a parameter family of rate constants
`κ : ℝ → N.RateConstants` and positive steady states `x₀ : ℝ → Concentration S` (continuous at `μ₀`,
strictly positive at `μ₀`) such that the shifted reduced ODE `f_red(μ, u)` satisfies:
- `B (f_red μ u) = N.massActionVectorField (κ μ) (x₀ μ + B u)` (invariance of the stoichiometric
  chart `x₀ μ + im B`);
- `f_red(μ, 0) = 0`, `D_u f_red(μ, u) = A(μ, u)` jointly continuous with strict Fréchet
  derivative `DA` at `(μ₀, 0)`;
- `H : HopfSpectralData (A μ₀ 0) ω₀` and transversality `H.crossingSpeed (DA (1, 0)) ≠ 0`;
- `B` is injective (automatic for any basis of the stoichiometric subspace `S`, or `B = id` for
  full-rank networks);

then `N` admits a genuine continuous family of **positive nonconstant periodic mass-action orbits**
`N.PositivePeriodicOrbit (κ (μ ε))` for all `0 < |ε| < ε₁`, and in particular has
**unconditional `N.OscillatoryCapacity`**! -/
theorem massAction_hopf_periodicOrbit_branch {S : Type} [DecidableEq S] [Fintype S] {m : ℕ}
    (N : Network S)
    (κ : ℝ → N.RateConstants)
    (x₀ : ℝ → Concentration S)
    (μ₀ ω₀ : ℝ)
    (hx₀_cont : ContinuousAt x₀ μ₀)
    (hx₀_pos : (x₀ μ₀).Positive)
    (B : (Fin m → ℝ) →L[ℝ] (S → ℝ))
    (hB_inj : Function.Injective B)
    (f_red : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (hchart : ∀ μ u, B (f_red μ u) = N.massActionVectorField (κ μ) (x₀ μ + B u))
    (A : ℝ → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (hf0 : ∀ μ, f_red μ 0 = 0)
    (hfderiv : ∀ μ u, HasFDerivAt (f_red μ) (A μ u) u)
    (DA : ℝ × (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (hDA : HasStrictFDerivAt (Function.uncurry A) DA (μ₀, (0 : Fin m → ℝ)))
    (H : HopfSpectralData (A μ₀ 0) ω₀)
    (htrans : H.crossingSpeed (DA (1, 0)) ≠ 0) :
    ∃ (ε₁ : ℝ) (μ ω : ℝ → ℝ),
      0 < ε₁ ∧ μ 0 = μ₀ ∧ ω 0 = ω₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
        0 < ω ε ∧ ∃ P : N.PositivePeriodicOrbit (κ (μ ε)), P.period = twoPi / ω ε := by
  obtain ⟨ε₀, μ, ω, w, hε₀_pos, hμ_cont, hω_cont, hw_cont, hμ0, hω0, hw0, hbranch⟩ :=
    hopf_bifurcation_branch f_red A hAcont hf0 hfderiv μ₀ ω₀ DA hDA H htrans
  -- Guarantee positivity of `x₀ (μ ε) + B (ε • (φ₁ + w ε))` for small `|ε|`
  have hxμ_cont : ContinuousAt (fun ε => x₀ (μ ε)) 0 := (hμ0 ▸ hx₀_cont).comp hμ_cont
  -- Choose a neighborhood of `0` where `‖B‖ * |ε| * (‖φ₁‖ + ‖w ε‖) < x₀(μ ε) s` for all `s`
  have hpos_unif : ∀ s : S,
      {ε : ℝ | ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖)) < x₀ (μ ε) s} ∈ 𝓝 (0 : ℝ) := by
    intro s
    have h1 : ContinuousAt (fun ε : ℝ => ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖))) 0 := by
      have hw_norm : ContinuousAt (fun ε : ℝ => ‖(w ε).1‖) 0 :=
        continuous_norm.continuousAt.comp (continuous_subtype_val.continuousAt.comp hw_cont)
      exact continuousAt_const.mul (continuous_abs.continuousAt.mul (continuousAt_const.add hw_norm))
    have h2 : ContinuousAt (fun ε : ℝ => x₀ (μ ε) s) 0 :=
      (continuous_apply s).continuousAt.comp hxμ_cont
    have hlt0 : ‖B‖ * (|(0 : ℝ)| * (‖H.phi1C0‖ + ‖(w 0).1‖)) < x₀ (μ 0) s := by
      simp only [abs_zero, zero_mul, mul_zero, hμ0]
      exact hx₀_pos s
    have hsub : ContinuousAt (fun ε : ℝ =>
        x₀ (μ ε) s - ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖))) 0 := h2.sub h1
    exact Filter.mem_of_superset
      (hsub.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (sub_pos.mpr hlt0)))
      fun ε hε => Set.mem_ofPred.mpr (sub_pos.mp (Set.mem_Ioi.mp hε))
  have hall_pos : {ε : ℝ | ∀ s : S, ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖)) < x₀ (μ ε) s} ∈
      𝓝 (0 : ℝ) := by
    have hfin : (⋂ s ∈ (Finset.univ : Finset S),
        {ε : ℝ | ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖)) < x₀ (μ ε) s}) ∈ 𝓝 (0 : ℝ) :=
      (Filter.biInter_finset_mem Finset.univ).mpr fun s _ => hpos_unif s
    refine Filter.mem_of_superset hfin ?_
    intro ε hε s
    have := Set.mem_iInter₂.mp hε s (Finset.mem_univ s)
    exact this
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ := Metric.mem_nhds_iff.mp hall_pos
  let ε₁ : ℝ := min ε₀ ε₂
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos hε₂_pos
  refine ⟨ε₁, μ, ω, hε₁_pos, hμ0, hω0, fun ε hε_ne hε_lt => ?_⟩
  have hlt0 : |ε| < ε₀ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hlt2 : |ε| < ε₂ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  obtain ⟨hω_pos, P_red, hP_per, hP_orb⟩ := hbranch ε hε_ne hlt0
  have hpos_bound : ∀ s : S, ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖)) < x₀ (μ ε) s :=
    hε₂_ball (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hlt2)
  refine ⟨hω_pos, ?_⟩
  let orbS : ℝ → Concentration S := fun t => x₀ (μ ε) + B (P_red.orbit t)
  refine ⟨{
    orbit := orbS
    period := P_red.period
    period_pos := P_red.period_pos
    positive := fun t s => by
      dsimp only [orbS]
      have hnorm : |B (P_red.orbit t) s| ≤ ‖B‖ * (|ε| * (‖H.phi1C0‖ + ‖(w ε).1‖)) := by
        have h1 : |B (P_red.orbit t) s| ≤ ‖B (P_red.orbit t)‖ := norm_le_pi_norm _ s
        have h2 : ‖B (P_red.orbit t)‖ ≤ ‖B‖ * ‖P_red.orbit t‖ := B.le_opNorm _
        have h3 : ‖P_red.orbit t‖ ≤ |ε| * (‖H.phi1C0‖ + ‖(w ε).1‖) := by
          rw [hP_orb t, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖PeriodicC1.eval (H.phi1 + (w ε).1) (ω ε * t)‖
              ≤ ‖PeriodicC1.valCLM (H.phi1 + (w ε).1)‖ :=
                PeriodicC0.norm_eval_le _ _
            _ ≤ ‖H.phi1C0‖ + ‖PeriodicC1.valCLM (w ε).1‖ := by
                rw [map_add]; exact norm_add_le _ _
            _ ≤ ‖H.phi1C0‖ + ‖(w ε).1‖ := by
                have hle : ‖PeriodicC1.valCLM (w ε).1‖ ≤ ‖(w ε).1‖ := by
                  rw [PeriodicC1.norm_eq_max]; exact le_max_left _ _
                linarith
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (norm_nonneg B)))
      have hlt := hpos_bound s
      have hneg := neg_abs_le (B (P_red.orbit t) s)
      change 0 < x₀ (μ ε) s + B (P_red.orbit t) s
      linarith
    solution := fun t s => by
      have hB_deriv : HasDerivAt (fun τ => x₀ (μ ε) + B (P_red.orbit τ))
          (B (f_red (μ ε) (P_red.orbit t))) t := by
        have h1 := B.hasFDerivAt.comp_hasDerivAt t (P_red.solution t)
        simpa [Function.comp_def] using h1.const_add (x₀ (μ ε))
      rw [hchart (μ ε) (P_red.orbit t)] at hB_deriv
      simpa [Function.comp_def, orbS] using
        (ContinuousLinearMap.proj (R := ℝ) s).hasFDerivAt.comp_hasDerivAt t hB_deriv
    periodic := fun t => by
      dsimp only [orbS]
      rw [P_red.periodic t]
    nonconstant := by
      obtain ⟨t, ht⟩ := P_red.nonconstant
      refine ⟨t, fun heq => ht (hB_inj ?_)⟩
      exact add_left_cancel heq
  }, hP_per⟩

/-- Immediate corollary: any network satisfying `massAction_hopf_periodicOrbit_branch` has
**unconditional `OscillatoryCapacity`**! -/
theorem massAction_oscillatoryCapacity_of_hopf {S : Type} [DecidableEq S] [Fintype S] {m : ℕ}
    (N : Network S)
    (κ : ℝ → N.RateConstants)
    (x₀ : ℝ → Concentration S)
    (μ₀ ω₀ : ℝ)
    (hx₀_cont : ContinuousAt x₀ μ₀)
    (hx₀_pos : (x₀ μ₀).Positive)
    (B : (Fin m → ℝ) →L[ℝ] (S → ℝ))
    (hB_inj : Function.Injective B)
    (f_red : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (hchart : ∀ μ u, B (f_red μ u) = N.massActionVectorField (κ μ) (x₀ μ + B u))
    (A : ℝ → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (hAcont : Continuous (Function.uncurry A))
    (hf0 : ∀ μ, f_red μ 0 = 0)
    (hfderiv : ∀ μ u, HasFDerivAt (f_red μ) (A μ u) u)
    (DA : ℝ × (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (hDA : HasStrictFDerivAt (Function.uncurry A) DA (μ₀, (0 : Fin m → ℝ)))
    (H : HopfSpectralData (A μ₀ 0) ω₀)
    (htrans : H.crossingSpeed (DA (1, 0)) ≠ 0) :
    N.OscillatoryCapacity := by
  obtain ⟨ε₁, μ, _, hε₁_pos, _, _, hbranch⟩ :=
    massAction_hopf_periodicOrbit_branch N κ x₀ μ₀ ω₀ hx₀_cont hx₀_pos B hB_inj f_red hchart
      A hAcont hf0 hfderiv DA hDA H htrans
  have hhalf_pos : 0 < |ε₁ / 2| := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  have hhalf_lt : |ε₁ / 2| < ε₁ := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  obtain ⟨_, P, _⟩ := hbranch (ε₁ / 2) hhalf_pos hhalf_lt
  exact ⟨κ (μ (ε₁ / 2)), ⟨P⟩⟩

/-! ## 4. Concrete Mass-Action CRN Example 1: 2-Species Brusselator (`0 ⇄ X, X → Y, 2X + Y → 3X`) -/

namespace BrusselatorHopfExample

/-- Two species `X` (index `0`) and `Y` (index `1`). -/
abbrev Species := Fin 2

/-- The four Brusselator reactions: `0 → X`, `X → 0`, `X → Y`, `2X + Y → 3X`. -/
inductive Rxn | inflow | decay | convert | autocat deriving DecidableEq, Repr

instance : Fintype Rxn where
  elems := {Rxn.inflow, Rxn.decay, Rxn.convert, Rxn.autocat}
  complete := fun r => by cases r <;> simp

def c0 : Complex Species := fun _ => 0
def cX : Complex Species := fun s => if s = 0 then 1 else 0
def cY : Complex Species := fun s => if s = 1 then 1 else 0
def c2XY : Complex Species := fun s => if s = 0 then 2 else 1
def c3X : Complex Species := fun s => if s = 0 then 3 else 0

def reaction : Rxn → Reaction Species
  | .inflow => ⟨c0, cX⟩
  | .decay => ⟨cX, c0⟩
  | .convert => ⟨cX, cY⟩
  | .autocat => ⟨c2XY, c3X⟩

/-- The Brusselator chemical reaction network. -/
def N : Network Species where
  R := Rxn
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := reaction

/-- Parameter-dependent positive rate constants `κ(b)` with `a = 1` and bifurcation parameter
`b > 0`. -/
noncomputable def κ (b : ℝ) : N.RateConstants where
  k := fun r => match r with
    | .inflow => 1
    | .decay => 1
    | .convert => if 0 < b then b else 1
    | .autocat => 1
  positive := fun r => by
    cases r with
    | convert => dsimp; by_cases h : 0 < b <;> simp [h]
    | _ => norm_num

/-- Smooth equilibrium branch `x₀(b) = (1, b)` for `b > 0`. -/
def x₀ (b : ℝ) : Concentration Species := fun s => if s = 0 then 1 else b

/-- Shifted Brusselator ODE around `(1, b)`:
`u₀' = (b - 1) u₀ + u₁ + b u₀² + 2 u₀ u₁ + u₀² u₁`,
`u₁' = -b u₀ - u₁ - b u₀² - 2 u₀ u₁ - u₀² u₁`. -/
def f_red (b : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun s =>
  if s = 0 then
    (b - 1) * u 0 + u 1 + b * (u 0) ^ 2 + 2 * u 0 * u 1 + (u 0) ^ 2 * u 1
  else
    -(b * u 0 + u 1 + b * (u 0) ^ 2 + 2 * u 0 * u 1 + (u 0) ^ 2 * u 1)

theorem massAction_eq_f_red {b : ℝ} (hb : 0 < b) (u : Fin 2 → ℝ) :
    N.massActionVectorField (κ b) (x₀ b + u) = f_red b u := by
  ext s
  have hsum : ∑ r : Rxn, N.massActionRate (κ b) r (x₀ b + u) * N.reactionVector r s =
      N.massActionRate (κ b) Rxn.inflow (x₀ b + u) * N.reactionVector Rxn.inflow s +
      N.massActionRate (κ b) Rxn.decay (x₀ b + u) * N.reactionVector Rxn.decay s +
      N.massActionRate (κ b) Rxn.convert (x₀ b + u) * N.reactionVector Rxn.convert s +
      N.massActionRate (κ b) Rxn.autocat (x₀ b + u) * N.reactionVector Rxn.autocat s := by
    change ∑ r ∈ ({Rxn.inflow, Rxn.decay, Rxn.convert, Rxn.autocat} : Finset Rxn), _ = _
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    ring
  change ∑ r : Rxn, N.massActionRate (κ b) r (x₀ b + u) * N.reactionVector r s = f_red b u s
  rw [hsum]
  simp only [Network.massActionRate, Complex.massActionMonomial, Network.reactionVector,
    N, reaction, κ, f_red, Fin.prod_univ_two]
  fin_cases s <;>
    simp [c0, cX, cY, c2XY, c3X, x₀, hb] <;>
    ring

/-- Explicit linear map `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` from 4 matrix entries. -/
noncomputable def mat2CLM (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v s => if s = 0 then a₁₁ * v 0 + a₁₂ * v 1 else a₂₁ * v 0 + a₂₂ * v 1
      map_add' := fun v w => by ext s; fin_cases s <;> simp <;> ring
      map_smul' := fun c v => by ext s; fin_cases s <;> simp <;> ring }

/-- Exact Jacobian `A(b, u) = D_u f_red(b, u)`. -/
noncomputable def A (b : ℝ) (u : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  mat2CLM
    (b - 1 + 2 * b * u 0 + 2 * u 1 + 2 * u 0 * u 1)
    (1 + 2 * u 0 + (u 0) ^ 2)
    (-(b + 2 * b * u 0 + 2 * u 1 + 2 * u 0 * u 1))
    (-(1 + 2 * u 0 + (u 0) ^ 2))

theorem continuous_mat2CLM {α : Type*} [TopologicalSpace α]
    {a₁₁ a₁₂ a₂₁ a₂₂ : α → ℝ}
    (h11 : Continuous a₁₁) (h12 : Continuous a₁₂)
    (h21 : Continuous a₂₁) (h22 : Continuous a₂₂) :
    Continuous (fun x => mat2CLM (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x)) := by
  -- `mat2CLM` is a fixed linear combination of 4 constant CLMs!
  let E11 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 1 0 0 0
  let E12 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 1 0 0
  let E21 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 0 1 0
  let E22 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 0 0 1
  have heq : (fun x => mat2CLM (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x)) =
      fun x => a₁₁ x • E11 + a₁₂ x • E12 + a₂₁ x • E21 + a₂₂ x • E22 := by
    funext x; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [mat2CLM, E11, E12, E21, E22]
  rw [heq]
  exact (((h11.smul continuous_const).add (h12.smul continuous_const)).add
    (h21.smul continuous_const)).add (h22.smul continuous_const)

theorem continuous_A : Continuous (Function.uncurry A) := by
  refine continuous_mat2CLM ?_ ?_ ?_ ?_
  · have h1 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.1) := continuous_fst
    have h2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) := (continuous_apply 0).comp continuous_snd
    have h3 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) := (continuous_apply 1).comp continuous_snd
    fun_prop
  · have h2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) := (continuous_apply 0).comp continuous_snd
    fun_prop
  · have h1 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.1) := continuous_fst
    have h2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) := (continuous_apply 0).comp continuous_snd
    have h3 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) := (continuous_apply 1).comp continuous_snd
    fun_prop
  · have h2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) := (continuous_apply 0).comp continuous_snd
    fun_prop

theorem hasFDerivAt_f_red (b : ℝ) (u : Fin 2 → ℝ) : HasFDerivAt (f_red b) (A b u) u := by
  have hApi : A b u = ContinuousLinearMap.pi fun s =>
      (ContinuousLinearMap.proj (R := ℝ) s).comp (A b u) := by
    apply ContinuousLinearMap.ext; intro v; ext s; simp
  rw [hApi, hasFDerivAt_pi]
  intro s
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ => v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun v : Fin 2 → ℝ => (v 0) ^ 2)
      ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) 0) u := by
    have h := h0.mul h0
    convert h using 1
    · funext v; change (v 0) ^ 2 = v 0 * v 0; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have h01 : HasFDerivAt (fun v : Fin 2 → ℝ => v 0 * v 1)
      (u 1 • ContinuousLinearMap.proj (R := ℝ) 0 + u 0 • ContinuousLinearMap.proj (R := ℝ) 1) u := by
    have h := h0.mul h1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  have hsq1 : HasFDerivAt (fun v : Fin 2 → ℝ => (v 0) ^ 2 * v 1)
      ((2 * u 0 * u 1) • ContinuousLinearMap.proj (R := ℝ) 0 +
       ((u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) 1) u := by
    have h := hsq.mul h1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  fin_cases s
  · have hsum := ((((h0.const_mul (b - 1)).add h1).add (hsq.const_mul b)).add
        (h01.const_mul 2)).add hsq1
    convert hsum using 1
    · funext v; simp [f_red]; ring
    · apply ContinuousLinearMap.ext; intro v; simp [A, mat2CLM]; ring
  · have hsum := (((((h0.const_mul b).add h1).add (hsq.const_mul b)).add
        (h01.const_mul 2)).add hsq1).neg
    convert hsum using 1
    · funext v; simp [f_red]; ring
    · apply ContinuousLinearMap.ext; intro v; simp [A, mat2CLM]; ring

/-- Strict Fréchet derivative `DA` of `(b, u) ↦ A(b, u)` at `(2, 0)`. -/
noncomputable def DA : ℝ × (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        mat2CLM
          (p.1 + 4 * p.2 0 + 2 * p.2 1)
          (2 * p.2 0)
          (-(p.1 + 4 * p.2 0 + 2 * p.2 1))
          (-(2 * p.2 0))
      map_add' := fun p q => by
        apply ContinuousLinearMap.ext; intro v; ext s; fin_cases s <;> simp [mat2CLM] <;> ring
      map_smul' := fun c p => by
        apply ContinuousLinearMap.ext; intro v; ext s; fin_cases s <;> simp [mat2CLM] <;> ring }

theorem hasStrictFDerivAt_A :
    HasStrictFDerivAt (Function.uncurry A) DA (2, (0 : Fin 2 → ℝ)) := by
  let E11 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 1 0 0 0
  let E12 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 1 0 0
  let E21 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 0 1 0
  let E22 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mat2CLM 0 0 0 1
  let p0 : ℝ × (Fin 2 → ℝ) := (2, 0)
  let db : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)
  let du0 : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  let du1 : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) 1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hb : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => p.1) db p0 := db.hasStrictFDerivAt
  have hu0 : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) du0 p0 := du0.hasStrictFDerivAt
  have hu1 : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) du1 p0 := du1.hasStrictFDerivAt
  have hbu0 : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => p.1 * p.2 0) ((2 : ℝ) • du0) p0 := by
    have h := hb.mul hu0
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp [p0]
  have hu01 : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => p.2 0 * p.2 1)
      (0 : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ) p0 := by
    have h := hu0.mul hu1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp [p0]
  have hu0sq : HasStrictFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => (p.2 0) ^ 2)
      (0 : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ) p0 := by
    have h := hu0.mul hu0
    convert h using 1
    · funext p; change (p.2 0) ^ 2 = p.2 0 * p.2 0; ring
    · apply ContinuousLinearMap.ext; intro v; simp [p0]
  have ha11 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) => p.1 - 1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1)
      (db + (4 : ℝ) • du0 + (2 : ℝ) • du1) p0 := by
    have h := ((((hb.sub_const 1).add (hbu0.const_mul 2)).add (hu1.const_mul 2)).add
      (hu01.const_mul 2))
    convert h using 1
    · funext p; simp only [Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have ha12 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) => 1 + 2 * p.2 0 + (p.2 0) ^ 2)
      ((2 : ℝ) • du0) p0 := by
    have h := ((hu0.const_mul 2).const_add 1).add hu0sq
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have ha21 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) => -(p.1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1))
      (-(db + (4 : ℝ) • du0 + (2 : ℝ) • du1)) p0 := by
    have h := (((hb.add (hbu0.const_mul 2)).add (hu1.const_mul 2)).add (hu01.const_mul 2)).neg
    convert h using 1
    · funext p; simp only [Pi.neg_apply, Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have ha22 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) => -(1 + 2 * p.2 0 + (p.2 0) ^ 2))
      (-((2 : ℝ) • du0)) p0 := ha12.neg
  have hcomb := (((ha11.smul_const E11).add (ha12.smul_const E12)).add
    (ha21.smul_const E21)).add (ha22.smul_const E22)
  convert hcomb using 1
  · funext p; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [Function.uncurry, A, mat2CLM, E11, E12, E21, E22]
  · apply ContinuousLinearMap.ext; intro q; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [DA, mat2CLM, E11, E12, E21, E22, db, du0, du1]

/-- Exact Hopf spectral data for the Brusselator Jacobian `A(2, 0) = [[1, 1], [-2, -1]]` at `ω₀ = 1`. -/
noncomputable def spectralData : HopfSpectralData (A 2 0) 1 where
  ω₀_pos := by norm_num
  a := ![1, -1]
  b := ![0, 1]
  p := ![1, 0]
  q := ![1, 1]
  map_a := by ext s; fin_cases s <;> simp [A, mat2CLM] <;> norm_num
  map_b := by ext s; fin_cases s <;> simp [A, mat2CLM]
  dot_p_map := fun x => by simp [PeriodicC0.dot, A, mat2CLM, Fin.sum_univ_two]; ring
  dot_q_map := fun x => by simp [PeriodicC0.dot, A, mat2CLM, Fin.sum_univ_two]; ring
  dot_p_a := by simp [PeriodicC0.dot, Fin.sum_univ_two]
  dot_p_b := by simp [PeriodicC0.dot, Fin.sum_univ_two]
  dot_q_a := by simp [PeriodicC0.dot, Fin.sum_univ_two]
  dot_q_b := by simp [PeriodicC0.dot, Fin.sum_univ_two]
  nonresonant := fun x hp hq _ => by
    simp [PeriodicC0.dot, Fin.sum_univ_two] at hp hq
    ext s; fin_cases s <;> simp <;> linarith

theorem crossingSpeed_eq : spectralData.crossingSpeed (DA (1, 0)) = 1 / 2 := by
  simp [HopfSpectralData.crossingSpeed, spectralData, PeriodicC0.dot, DA, mat2CLM, Fin.sum_univ_two]

/-- **Unconditional Hopf periodic orbit branch** for the genuine mass-action Brusselator CRN! -/
theorem exists_positivePeriodicOrbit_branch :
    ∃ (ε₁ : ℝ) (b ω : ℝ → ℝ),
      0 < ε₁ ∧ b 0 = 2 ∧ ω 0 = 1 ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
        0 < ω ε ∧ ∃ P : N.PositivePeriodicOrbit (κ (b ε)), P.period = twoPi / ω ε := by
  -- Use `b > 0` near `b₀ = 2` directly via `hopf_bifurcation_branch`
  obtain ⟨ε₀, b, ω, w, hε₀_pos, hb_cont, hω_cont, hw_cont, hb0, hω0, hw0, hbranch⟩ :=
    hopf_bifurcation_branch f_red A continuous_A (fun _ => by ext s; fin_cases s <;> simp [f_red])
      hasFDerivAt_f_red 2 1 DA hasStrictFDerivAt_A spectralData (by rw [crossingSpeed_eq]; norm_num)
  -- Shrink `ε` so `0 < b ε` (so `massAction_eq_f_red` holds) and `x₀(b ε) + orb > 0`
  have hb_pos_nhds : {ε : ℝ | 0 < b ε} ∈ 𝓝 (0 : ℝ) :=
    hb_cont.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith [hb0]))
  have hpos_unif : ∀ s : Species,
      {ε : ℝ | |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) := by
    intro s
    have h1 : ContinuousAt (fun ε : ℝ => |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖)) 0 :=
      continuous_abs.continuousAt.mul
        (continuousAt_const.add
          (continuous_norm.continuousAt.comp (continuous_subtype_val.continuousAt.comp hw_cont)))
    have h2 : ContinuousAt (fun ε : ℝ => x₀ (b ε) s) 0 := by
      fin_cases s
      · exact continuousAt_const
      · exact hb_cont
    have hlt0 : |(0 : ℝ)| * (‖spectralData.phi1C0‖ + ‖(w 0).1‖) < x₀ (b 0) s := by
      rw [abs_zero, zero_mul, hb0]
      fin_cases s <;> norm_num [x₀]
    have hsub : ContinuousAt (fun ε : ℝ =>
        x₀ (b ε) s - |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖)) 0 := h2.sub h1
    exact Filter.mem_of_superset
      (hsub.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (sub_pos.mpr hlt0)))
      fun ε hε => Set.mem_ofPred.mpr (sub_pos.mp (Set.mem_Ioi.mp hε))
  have hall_s : {ε : ℝ | ∀ s : Species,
      |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset
      ((Filter.biInter_finset_mem (Finset.univ : Finset Species)).mpr fun s _ => hpos_unif s)
      fun ε hε s => Set.mem_iInter₂.mp hε s (Finset.mem_univ s)
  have hall : {ε : ℝ | 0 < b ε ∧ ∀ s : Species,
      |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hb_pos_nhds hall_s
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min ε₀ ε₂, b, ω, lt_min hε₀_pos hε₂_pos, hb0, hω0, fun ε hε_ne hε_lt => ?_⟩
  obtain ⟨hω_pos, P_red, hP_per, hP_orb⟩ :=
    hbranch ε hε_ne (lt_of_lt_of_le hε_lt (min_le_left _ _))
  obtain ⟨hb_pos, hpos_bound⟩ :=
    hε₂_ball (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using lt_of_lt_of_le hε_lt (min_le_right _ _))
  refine ⟨hω_pos, ⟨{
    orbit := fun t => x₀ (b ε) + P_red.orbit t
    period := P_red.period
    period_pos := P_red.period_pos
    positive := fun t s => by
      have h1 : |P_red.orbit t s| ≤ |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) := by
        have ha : |P_red.orbit t s| ≤ ‖P_red.orbit t‖ := norm_le_pi_norm _ s
        have hb' : ‖P_red.orbit t‖ ≤ |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) := by
          rw [hP_orb t, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖PeriodicC1.eval (spectralData.phi1 + (w ε).1) (ω ε * t)‖
              ≤ ‖PeriodicC1.valCLM (spectralData.phi1 + (w ε).1)‖ := PeriodicC0.norm_eval_le _ _
            _ ≤ ‖spectralData.phi1C0‖ + ‖PeriodicC1.valCLM (w ε).1‖ := by
                rw [map_add]; exact norm_add_le _ _
            _ ≤ ‖spectralData.phi1C0‖ + ‖(w ε).1‖ := by
                have hle : ‖PeriodicC1.valCLM (w ε).1‖ ≤ ‖(w ε).1‖ := by
                  rw [PeriodicC1.norm_eq_max]; exact le_max_left _ _
                linarith
        exact le_trans ha hb'
      have hlt := hpos_bound s
      have hneg := neg_abs_le (P_red.orbit t s)
      change 0 < x₀ (b ε) s + P_red.orbit t s
      linarith
    solution := fun t s => by
      have hd : HasDerivAt (fun τ => x₀ (b ε) + P_red.orbit τ)
          (f_red (b ε) (P_red.orbit t)) t := by
        simpa using (P_red.solution t).const_add (x₀ (b ε))
      rw [← massAction_eq_f_red hb_pos] at hd
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) s).hasFDerivAt.comp_hasDerivAt t hd
    periodic := fun t => by simp [P_red.periodic t]
    nonconstant := by
      obtain ⟨t, ht⟩ := P_red.nonconstant
      exact ⟨t, fun heq => ht (add_left_cancel heq)⟩
  }, hP_per⟩⟩

/-- **Unconditional `OscillatoryCapacity`** of the mass-action Brusselator network. -/
theorem oscillatoryCapacity : N.OscillatoryCapacity := by
  obtain ⟨ε₁, b, _, hε₁_pos, _, _, hbranch⟩ := exists_positivePeriodicOrbit_branch
  have h1 : 0 < |ε₁ / 2| := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  have h2 : |ε₁ / 2| < ε₁ := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  obtain ⟨_, P, _⟩ := hbranch (ε₁ / 2) h1 h2
  exact ⟨κ (b (ε₁ / 2)), ⟨P⟩⟩

end BrusselatorHopfExample

/-! ## 5. Concrete Mass-Action CRN Example 2: 3-Species Coupled Brusselator+Z (`E₁ ≠ {0}`) -/

namespace Brusselator3DHopfExample

/-- Three species: `X` (`0`), `Y` (`1`), `Z` (`2`). -/
abbrev Species := Fin 3

/-- Six reactions: Brusselator (`0 → X`, `X → 0`, `X → Y`, `2X + Y → 3X`) plus coupled third
species (`X → X + Z`, `Z → 0`). -/
inductive Rxn | inflow | decay | convert | autocat | prodZ | decayZ deriving DecidableEq, Repr

instance : Fintype Rxn where
  elems := {Rxn.inflow, Rxn.decay, Rxn.convert, Rxn.autocat, Rxn.prodZ, Rxn.decayZ}
  complete := fun r => by cases r <;> simp

def c0 : Complex Species := fun _ => 0
def cX : Complex Species := fun s => if s = 0 then 1 else 0
def cY : Complex Species := fun s => if s = 1 then 1 else 0
def cZ : Complex Species := fun s => if s = 2 then 1 else 0
def cXZ : Complex Species := fun s => if s = 0 ∨ s = 2 then 1 else 0
def c2XY : Complex Species := fun s => if s = 0 then 2 else if s = 1 then 1 else 0
def c3X : Complex Species := fun s => if s = 0 then 3 else 0

def reaction : Rxn → Reaction Species
  | .inflow => ⟨c0, cX⟩
  | .decay => ⟨cX, c0⟩
  | .convert => ⟨cX, cY⟩
  | .autocat => ⟨c2XY, c3X⟩
  | .prodZ => ⟨cX, cXZ⟩
  | .decayZ => ⟨cZ, c0⟩

/-- The 3-species coupled Brusselator+Z chemical reaction network. -/
def N : Network Species where
  R := Rxn
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := reaction

noncomputable def κ (b : ℝ) : N.RateConstants where
  k := fun r => match r with
    | .inflow => 1
    | .decay => 1
    | .convert => if 0 < b then b else 1
    | .autocat => 1
    | .prodZ => 1
    | .decayZ => 1
  positive := fun r => by
    cases r with
    | convert => dsimp; by_cases h : 0 < b <;> simp [h]
    | _ => norm_num

/-- Equilibrium branch `x₀(b) = (1, b, 1)`. -/
def x₀ (b : ℝ) : Concentration Species :=
  fun s => if s = 0 then 1 else if s = 1 then b else 1

/-- Shifted 3D ODE around `(1, b, 1)`. -/
def f_red (b : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := fun s =>
  if s = 0 then
    (b - 1) * u 0 + u 1 + b * (u 0) ^ 2 + 2 * u 0 * u 1 + (u 0) ^ 2 * u 1
  else if s = 1 then
    -(b * u 0 + u 1 + b * (u 0) ^ 2 + 2 * u 0 * u 1 + (u 0) ^ 2 * u 1)
  else
    u 0 - u 2

theorem massAction_eq_f_red {b : ℝ} (hb : 0 < b) (u : Fin 3 → ℝ) :
    N.massActionVectorField (κ b) (x₀ b + u) = f_red b u := by
  ext s
  have hsum : ∑ r : Rxn, N.massActionRate (κ b) r (x₀ b + u) * N.reactionVector r s =
      N.massActionRate (κ b) Rxn.inflow (x₀ b + u) * N.reactionVector Rxn.inflow s +
      N.massActionRate (κ b) Rxn.decay (x₀ b + u) * N.reactionVector Rxn.decay s +
      N.massActionRate (κ b) Rxn.convert (x₀ b + u) * N.reactionVector Rxn.convert s +
      N.massActionRate (κ b) Rxn.autocat (x₀ b + u) * N.reactionVector Rxn.autocat s +
      N.massActionRate (κ b) Rxn.prodZ (x₀ b + u) * N.reactionVector Rxn.prodZ s +
      N.massActionRate (κ b) Rxn.decayZ (x₀ b + u) * N.reactionVector Rxn.decayZ s := by
    change ∑ r ∈ ({Rxn.inflow, Rxn.decay, Rxn.convert, Rxn.autocat, Rxn.prodZ, Rxn.decayZ} : Finset Rxn), _ = _
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    ring
  change ∑ r : Rxn, N.massActionRate (κ b) r (x₀ b + u) * N.reactionVector r s = f_red b u s
  rw [hsum]
  simp only [Network.massActionRate, Complex.massActionMonomial, Network.reactionVector,
    N, reaction, κ, f_red, Fin.prod_univ_three]
  fin_cases s <;>
    simp [c0, cX, cY, cZ, cXZ, c2XY, c3X, x₀, hb] <;>
    ring

/-- Explicit 3×3 block-coupled CLM `[[a₁₁, a₁₂, 0], [a₂₁, a₂₂, 0], [c, 0, d]]`. -/
noncomputable def mat3CLM (a₁₁ a₁₂ a₂₁ a₂₂ c d : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v s =>
        if s = 0 then a₁₁ * v 0 + a₁₂ * v 1
        else if s = 1 then a₂₁ * v 0 + a₂₂ * v 1
        else c * v 0 + d * v 2
      map_add' := fun v w => by ext s; fin_cases s <;> simp <;> ring
      map_smul' := fun r v => by ext s; fin_cases s <;> simp <;> ring }

noncomputable def A (b : ℝ) (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  mat3CLM
    (b - 1 + 2 * b * u 0 + 2 * u 1 + 2 * u 0 * u 1)
    (1 + 2 * u 0 + (u 0) ^ 2)
    (-(b + 2 * b * u 0 + 2 * u 1 + 2 * u 0 * u 1))
    (-(1 + 2 * u 0 + (u 0) ^ 2))
    1 (-1)

theorem continuous_A : Continuous (Function.uncurry A) := by
  let E11 := mat3CLM 1 0 0 0 0 0
  let E12 := mat3CLM 0 1 0 0 0 0
  let E21 := mat3CLM 0 0 1 0 0 0
  let E22 := mat3CLM 0 0 0 1 0 0
  let E3 := mat3CLM 0 0 0 0 1 (-1)
  have heq : Function.uncurry A = fun p : ℝ × (Fin 3 → ℝ) =>
      (p.1 - 1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1) • E11 +
      (1 + 2 * p.2 0 + (p.2 0) ^ 2) • E12 +
      (-(p.1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1)) • E21 +
      (-(1 + 2 * p.2 0 + (p.2 0) ^ 2)) • E22 + E3 := by
    funext p; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [Function.uncurry, A, mat3CLM, E11, E12, E21, E22, E3]
  rw [heq]
  have h1 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => p.1) := continuous_fst
  have h2 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => p.2 0) := (continuous_apply 0).comp continuous_snd
  have h3 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => p.2 1) := (continuous_apply 1).comp continuous_snd
  fun_prop

theorem hasFDerivAt_f_red (b : ℝ) (u : Fin 3 → ℝ) : HasFDerivAt (f_red b) (A b u) u := by
  have hApi : A b u = ContinuousLinearMap.pi fun s =>
      (ContinuousLinearMap.proj (R := ℝ) s).comp (A b u) := by
    apply ContinuousLinearMap.ext; intro v; ext s; simp
  rw [hApi, hasFDerivAt_pi]
  intro s
  have h0 : HasFDerivAt (fun v : Fin 3 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun v : Fin 3 → ℝ => v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun v : Fin 3 → ℝ => v 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have hsq : HasFDerivAt (fun v : Fin 3 → ℝ => (v 0) ^ 2)
      ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) 0) u := by
    have h := h0.mul h0
    convert h using 1
    · funext v; change (v 0) ^ 2 = v 0 * v 0; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have h01 : HasFDerivAt (fun v : Fin 3 → ℝ => v 0 * v 1)
      (u 1 • ContinuousLinearMap.proj (R := ℝ) 0 + u 0 • ContinuousLinearMap.proj (R := ℝ) 1) u := by
    have h := h0.mul h1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  have hsq1 : HasFDerivAt (fun v : Fin 3 → ℝ => (v 0) ^ 2 * v 1)
      ((2 * u 0 * u 1) • ContinuousLinearMap.proj (R := ℝ) 0 +
       ((u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) 1) u := by
    have h := hsq.mul h1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  fin_cases s
  · have hsum := ((((h0.const_mul (b - 1)).add h1).add (hsq.const_mul b)).add
        (h01.const_mul 2)).add hsq1
    convert hsum using 1
    · funext v; simp [f_red]; ring
    · apply ContinuousLinearMap.ext; intro v; simp [A, mat3CLM]; ring
  · have hsum := (((((h0.const_mul b).add h1).add (hsq.const_mul b)).add
        (h01.const_mul 2)).add hsq1).neg
    convert hsum using 1
    · funext v; simp [f_red]; ring
    · apply ContinuousLinearMap.ext; intro v; simp [A, mat3CLM]; ring
  · have hsub := h0.sub h2
    convert hsub using 1
    · funext v; simp [f_red]
    · apply ContinuousLinearMap.ext; intro v; simp [A, mat3CLM]; ring

noncomputable def DA : ℝ × (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        mat3CLM
          (p.1 + 4 * p.2 0 + 2 * p.2 1)
          (2 * p.2 0)
          (-(p.1 + 4 * p.2 0 + 2 * p.2 1))
          (-(2 * p.2 0))
          0 0
      map_add' := fun p q => by
        apply ContinuousLinearMap.ext; intro v; ext s; fin_cases s <;> simp [mat3CLM] <;> ring
      map_smul' := fun c p => by
        apply ContinuousLinearMap.ext; intro v; ext s; fin_cases s <;> simp [mat3CLM] <;> ring }

theorem hasStrictFDerivAt_A :
    HasStrictFDerivAt (Function.uncurry A) DA (2, (0 : Fin 3 → ℝ)) := by
  let E11 := mat3CLM 1 0 0 0 0 0
  let E12 := mat3CLM 0 1 0 0 0 0
  let E21 := mat3CLM 0 0 1 0 0 0
  let E22 := mat3CLM 0 0 0 1 0 0
  let E3 := mat3CLM 0 0 0 0 1 (-1)
  let p0 : ℝ × (Fin 3 → ℝ) := (2, 0)
  let db : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
  let du0 : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  let du1 : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) 1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have hb : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.1) db p0 := db.hasStrictFDerivAt
  have hu0 : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.2 0) du0 p0 := du0.hasStrictFDerivAt
  have hu1 : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.2 1) du1 p0 := du1.hasStrictFDerivAt
  have hbu0 : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.1 * p.2 0) ((2 : ℝ) • du0) p0 := by
    have h := hb.mul hu0
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp [p0]
  have hu01 : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.2 0 * p.2 1)
      (0 : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ) p0 := by
    have h := hu0.mul hu1
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp [p0]
  have hu0sq : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => (p.2 0) ^ 2)
      (0 : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ) p0 := by
    have h := hu0.mul hu0
    convert h using 1
    · funext p; change (p.2 0) ^ 2 = p.2 0 * p.2 0; ring
    · apply ContinuousLinearMap.ext; intro v; simp [p0]
  have ha11 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 3 → ℝ) => p.1 - 1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1)
      (db + (4 : ℝ) • du0 + (2 : ℝ) • du1) p0 := by
    have h := ((((hb.sub_const 1).add (hbu0.const_mul 2)).add (hu1.const_mul 2)).add
      (hu01.const_mul 2))
    convert h using 1
    · funext p; simp only [Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have ha12 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 3 → ℝ) => 1 + 2 * p.2 0 + (p.2 0) ^ 2)
      ((2 : ℝ) • du0) p0 := by
    have h := ((hu0.const_mul 2).const_add 1).add hu0sq
    convert h using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have ha21 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 3 → ℝ) => -(p.1 + 2 * p.1 * p.2 0 + 2 * p.2 1 + 2 * p.2 0 * p.2 1))
      (-(db + (4 : ℝ) • du0 + (2 : ℝ) • du1)) p0 := by
    have h := (((hb.add (hbu0.const_mul 2)).add (hu1.const_mul 2)).add (hu01.const_mul 2)).neg
    convert h using 1
    · funext p; simp only [Pi.neg_apply, Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have ha22 : HasStrictFDerivAt
      (fun p : ℝ × (Fin 3 → ℝ) => -(1 + 2 * p.2 0 + (p.2 0) ^ 2))
      (-((2 : ℝ) • du0)) p0 := ha12.neg
  have hcomb := ((((ha11.smul_const E11).add (ha12.smul_const E12)).add
    (ha21.smul_const E21)).add (ha22.smul_const E22)).add (hasStrictFDerivAt_const E3 p0)
  convert hcomb using 1
  · funext p; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [Function.uncurry, A, mat3CLM, E11, E12, E21, E22, E3]
  · apply ContinuousLinearMap.ext; intro q; apply ContinuousLinearMap.ext; intro v; ext s
    fin_cases s <;> simp [DA, mat3CLM, E11, E12, E21, E22, db, du0, du1]

/-- On the nontrivial hyperbolic subspace `E₁ = span{e₂}`, `propagator (A 2 0) 1 s x = exp(-s) • x`! -/
theorem propagator_on_E1 (s : ℝ) (c : ℝ) :
    propagator (A 2 0) 1 s ![0, 0, c] = Real.exp (-s) • ![0, 0, c] := by
  let v : Fin 3 → ℝ := ![0, 0, c]
  have hAv : A 2 0 v = (-1 : ℝ) • v := by
    ext i; fin_cases i <;> simp [A, mat3CLM, v]
  -- Check `d/dτ [exp(τ) • M(τ) v] = 0`!
  let γ : ℝ → Fin 3 → ℝ := fun τ => Real.exp τ • propagator (A 2 0) 1 τ v
  have hderiv : ∀ τ : ℝ, HasDerivAt γ 0 τ := fun τ => by
    have hM := HopfSpectralData.hasDerivAt_propagator_apply (A₀ := A 2 0) (ω₀ := 1) v τ
    have hcomm := congrArg (fun T => T v)
      (HopfSpectralData.propagator_commute_gen (A₀ := A 2 0) (ω₀ := 1) τ)
    have hAM : (A 2 0) (propagator (A 2 0) 1 τ v) = -(propagator (A 2 0) 1 τ v) := by
      have h1 : propagator (A 2 0) 1 τ (A 2 0 v) = A 2 0 (propagator (A 2 0) 1 τ v) := by
        simpa using hcomm
      rw [← h1, hAv, map_smul, neg_one_smul]
    have hM' : HasDerivAt (fun t => propagator (A 2 0) 1 t v) (-(propagator (A 2 0) 1 τ v)) τ := by
      simpa [hAM] using hM
    have hprod := (Real.hasDerivAt_exp τ).smul hM'
    convert hprod using 1
    simp [smul_neg]
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv) s 0
  dsimp only [γ] at hconst
  rw [Real.exp_zero, one_smul, HopfSpectralData.propagator_zero] at hconst
  have hmul := congrArg (fun u => Real.exp (-s) • u) hconst
  have hleft : Real.exp (-s) • (Real.exp s • propagator (A 2 0) 1 s v) =
      propagator (A 2 0) 1 s v := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  rw [hleft] at hmul
  exact hmul

/-- Exact 3D Hopf spectral data for the coupled Brusselator+Z Jacobian at `b₀ = 2, ω₀ = 1`,
with nontrivial coupled right eigenvectors `a = (1, -1, 1/2), b = (0, 1, -1/2)` and nontrivial
hyperbolic subspace `E₁ = span{(0, 0, 1)}` where `1 - exp(-2π) > 0`! -/
noncomputable def spectralData : HopfSpectralData (A 2 0) 1 where
  ω₀_pos := by norm_num
  a := ![1, -1, 1 / 2]
  b := ![0, 1, -(1 / 2)]
  p := ![1, 0, 0]
  q := ![1, 1, 0]
  map_a := by ext s; fin_cases s <;> simp [A, mat3CLM] <;> norm_num
  map_b := by ext s; fin_cases s <;> simp [A, mat3CLM]
  dot_p_map := fun x => by simp [PeriodicC0.dot, A, mat3CLM, Fin.sum_univ_three]; ring
  dot_q_map := fun x => by simp [PeriodicC0.dot, A, mat3CLM, Fin.sum_univ_three]; ring
  dot_p_a := by simp [PeriodicC0.dot, Fin.sum_univ_three]
  dot_p_b := by simp [PeriodicC0.dot, Fin.sum_univ_three]
  dot_q_a := by simp [PeriodicC0.dot, Fin.sum_univ_three]
  dot_q_b := by simp [PeriodicC0.dot, Fin.sum_univ_three]
  nonresonant := fun x hp hq hfix => by
    simp [PeriodicC0.dot, Fin.sum_univ_three] at hp hq
    have hx0 : x 0 = 0 := hp
    have hx1 : x 1 = 0 := by linarith
    have hx_eq : x = ![0, 0, x 2] := by
      ext s; fin_cases s <;> simp [hx0, hx1]
    rw [hx_eq] at hfix
    change ![0, 0, x 2] - propagator (A 2 0) 1 twoPi ![0, 0, x 2] = 0 at hfix
    rw [propagator_on_E1 twoPi (x 2)] at hfix
    have h2 := congrFun hfix 2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have hfact : (1 - Real.exp (-twoPi)) * x 2 = 0 := by linarith
    have hne : 1 - Real.exp (-twoPi) ≠ 0 := by
      have hlt : Real.exp (-twoPi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr twoPi_pos)
      linarith
    have hx2 : x 2 = 0 := (mul_eq_zero.mp hfact).resolve_left hne
    rw [hx_eq, hx2]
    ext s; fin_cases s <;> simp

theorem crossingSpeed_eq : spectralData.crossingSpeed (DA (1, 0)) = 1 / 2 := by
  simp [HopfSpectralData.crossingSpeed, spectralData, PeriodicC0.dot, DA, mat3CLM, Fin.sum_univ_three]

/-- **Unconditional 3D Hopf periodic orbit branch** for the coupled 3-species Brusselator+Z CRN! -/
theorem exists_positivePeriodicOrbit_branch :
    ∃ (ε₁ : ℝ) (b ω : ℝ → ℝ),
      0 < ε₁ ∧ b 0 = 2 ∧ ω 0 = 1 ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
        0 < ω ε ∧ ∃ P : N.PositivePeriodicOrbit (κ (b ε)), P.period = twoPi / ω ε := by
  obtain ⟨ε₀, b, ω, w, hε₀_pos, hb_cont, hω_cont, hw_cont, hb0, hω0, hw0, hbranch⟩ :=
    hopf_bifurcation_branch f_red A continuous_A (fun _ => by ext s; fin_cases s <;> simp [f_red])
      hasFDerivAt_f_red 2 1 DA hasStrictFDerivAt_A spectralData (by rw [crossingSpeed_eq]; norm_num)
  have hb_pos_nhds : {ε : ℝ | 0 < b ε} ∈ 𝓝 (0 : ℝ) :=
    hb_cont.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith [hb0]))
  have hpos_unif : ∀ s : Species,
      {ε : ℝ | |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) := by
    intro s
    have h1 : ContinuousAt (fun ε : ℝ => |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖)) 0 :=
      continuous_abs.continuousAt.mul
        (continuousAt_const.add
          (continuous_norm.continuousAt.comp (continuous_subtype_val.continuousAt.comp hw_cont)))
    have h2 : ContinuousAt (fun ε : ℝ => x₀ (b ε) s) 0 := by
      fin_cases s
      · exact continuousAt_const
      · exact hb_cont
      · exact continuousAt_const
    have hlt0 : |(0 : ℝ)| * (‖spectralData.phi1C0‖ + ‖(w 0).1‖) < x₀ (b 0) s := by
      rw [abs_zero, zero_mul, hb0]
      fin_cases s <;> norm_num [x₀]
    have hsub : ContinuousAt (fun ε : ℝ =>
        x₀ (b ε) s - |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖)) 0 := h2.sub h1
    exact Filter.mem_of_superset
      (hsub.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (sub_pos.mpr hlt0)))
      fun ε hε => Set.mem_ofPred.mpr (sub_pos.mp (Set.mem_Ioi.mp hε))
  have hall_s : {ε : ℝ | ∀ s : Species,
      |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset
      ((Filter.biInter_finset_mem (Finset.univ : Finset Species)).mpr fun s _ => hpos_unif s)
      fun ε hε s => Set.mem_iInter₂.mp hε s (Finset.mem_univ s)
  have hall : {ε : ℝ | 0 < b ε ∧ ∀ s : Species,
      |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) < x₀ (b ε) s} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hb_pos_nhds hall_s
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min ε₀ ε₂, b, ω, lt_min hε₀_pos hε₂_pos, hb0, hω0, fun ε hε_ne hε_lt => ?_⟩
  obtain ⟨hω_pos, P_red, hP_per, hP_orb⟩ :=
    hbranch ε hε_ne (lt_of_lt_of_le hε_lt (min_le_left _ _))
  obtain ⟨hb_pos, hpos_bound⟩ :=
    hε₂_ball (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using lt_of_lt_of_le hε_lt (min_le_right _ _))
  refine ⟨hω_pos, ⟨{
    orbit := fun t => x₀ (b ε) + P_red.orbit t
    period := P_red.period
    period_pos := P_red.period_pos
    positive := fun t s => by
      have h1 : |P_red.orbit t s| ≤ |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) := by
        have ha : |P_red.orbit t s| ≤ ‖P_red.orbit t‖ := norm_le_pi_norm _ s
        have hb' : ‖P_red.orbit t‖ ≤ |ε| * (‖spectralData.phi1C0‖ + ‖(w ε).1‖) := by
          rw [hP_orb t, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖PeriodicC1.eval (spectralData.phi1 + (w ε).1) (ω ε * t)‖
              ≤ ‖PeriodicC1.valCLM (spectralData.phi1 + (w ε).1)‖ := PeriodicC0.norm_eval_le _ _
            _ ≤ ‖spectralData.phi1C0‖ + ‖PeriodicC1.valCLM (w ε).1‖ := by
                rw [map_add]; exact norm_add_le _ _
            _ ≤ ‖spectralData.phi1C0‖ + ‖(w ε).1‖ := by
                have hle : ‖PeriodicC1.valCLM (w ε).1‖ ≤ ‖(w ε).1‖ := by
                  rw [PeriodicC1.norm_eq_max]; exact le_max_left _ _
                linarith
        exact le_trans ha hb'
      have hlt := hpos_bound s
      have hneg := neg_abs_le (P_red.orbit t s)
      change 0 < x₀ (b ε) s + P_red.orbit t s
      linarith
    solution := fun t s => by
      have hd : HasDerivAt (fun τ => x₀ (b ε) + P_red.orbit τ)
          (f_red (b ε) (P_red.orbit t)) t := by
        simpa using (P_red.solution t).const_add (x₀ (b ε))
      rw [← massAction_eq_f_red hb_pos] at hd
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) s).hasFDerivAt.comp_hasDerivAt t hd
    periodic := fun t => by simp [P_red.periodic t]
    nonconstant := by
      obtain ⟨t, ht⟩ := P_red.nonconstant
      exact ⟨t, fun heq => ht (add_left_cancel heq)⟩
  }, hP_per⟩⟩

/-- **Unconditional `OscillatoryCapacity`** of the 3-species coupled Brusselator+Z network. -/
theorem oscillatoryCapacity : N.OscillatoryCapacity := by
  obtain ⟨ε₁, b, _, hε₁_pos, _, _, hbranch⟩ := exists_positivePeriodicOrbit_branch
  have h1 : 0 < |ε₁ / 2| := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  have h2 : |ε₁ / 2| < ε₁ := by rw [abs_of_pos (half_pos hε₁_pos)]; linarith
  obtain ⟨_, P, _⟩ := hbranch (ε₁ / 2) h1 h2
  exact ⟨κ (b (ε₁ / 2)), ⟨P⟩⟩

end Brusselator3DHopfExample

end CRNT.HopfBanach
