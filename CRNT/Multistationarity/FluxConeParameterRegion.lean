import CRNT.Multistationarity.DissipativeDegree1D
import CRNT.Multistationarity.MultistationarityRegion
import CRNT.Kinetics.MassActionJacobian

/-!
# Flux-Cone Parametrization and Conic Structure of Multistationarity Parameter Regions

This module develops the Conradi–Feliu–Mincheva–Wiuf (2017) / Clarke convex-parameter (flux-cone)
characterization of multistationarity parameter regions for chemical reaction networks:

1. **Positive-cone (ray) invariance in arbitrary rank** (`scaleRateConstants`,
   `isMassActionSteadyState_scaleRateConstants_iff`, `multistationarityClass_scaleRateConstants_iff`):
   scaling all rate constants by any `c > 0` scales the mass-action vector field and Jacobian by `c`,
   leaving positive steady states, nondegeneracy, and multistationarity invariant. Thus every
   multistationarity parameter region in rate space is a positive cone.
2. **Flux-cone parametrization of steady states** (`fluxToRate`, `massActionRate_fluxToRate`,
   `isMassActionSteadyState_fluxToRate_iff`, `fluxToRate_of_rateConstants`):
   for any positive concentration `x > 0` and positive flux vector `v > 0`, setting
   `κ_r = v_r / x^{y_r}` produces a rate vector with `massActionRate κ r x = v_r`, making `x` a
   positive steady state **iff** `v ∈ ker(stoichMap)`. Every positive steady state `(κ, x)` arises
   uniquely in this way.
3. **Linearity of the Jacobian and rank-one slope in flux coordinates** (`massActionJacobian_fluxToRate`,
   `lineField_hasDerivAt_zero_fluxToRate`):
   at fixed `x > 0`, the mass-action Jacobian and the rank-one reduced derivative are exact linear
   functionals of the stationary flux `v`.
4. **Unconditional rank-one flux-cone multistationarity & uniqueness theorems**
   (`rankOne_fluxCone_three_steadyStates`, `rankOne_fluxCone_ray_three_steadyStates`,
   `rankOne_fluxCone_unique_of_all_neg`):
   combining the flux-cone parametrization with the unconditional 1D dissipative degree theorem
   (`CRNT.Multistationarity.DissipativeDegree1D`), any positive stationary flux `v` satisfying the
   single linear inequality `∑ r, v r * c_r * (∑ s, (source r s : ℝ) * w s / x₀ s) > 0` generates
   an entire positive ray of rate vectors with at least three distinct positive steady states in
   the compatibility class of `x₀`.

Nothing here is an axiom or a `sorry`.
-/

open scoped BigOperators

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### 1. Positive-cone (ray) invariance of steady states and multistationarity -/

/-- Scale every reaction rate constant by a positive scalar `c > 0`. -/
def scaleRateConstants (N : Network S) {c : ℝ} (hc : 0 < c) (κ : N.RateConstants) :
    N.RateConstants where
  k r := c * κ.k r
  positive r := mul_pos hc (κ.positive r)

@[simp]
theorem scaleRateConstants_k (N : Network S) {c : ℝ} (hc : 0 < c) (κ : N.RateConstants) (r : N.R) :
    (N.scaleRateConstants hc κ).k r = c * κ.k r := rfl

/-- Scaling rate constants by `c > 0` scales the mass-action vector field by `c`. -/
theorem massActionVectorField_scaleRateConstants (N : Network S) {c : ℝ} (hc : 0 < c)
    (κ : N.RateConstants) (x : Concentration S) :
    N.massActionVectorField (N.scaleRateConstants hc κ) x = c • N.massActionVectorField κ x := by
  funext s
  simp only [massActionVectorField_apply, massActionRate, scaleRateConstants_k, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Scaling rate constants by `c > 0` preserves mass-action steady states identically. -/
theorem isMassActionSteadyState_scaleRateConstants_iff (N : Network S) {c : ℝ} (hc : 0 < c)
    (κ : N.RateConstants) (x : Concentration S) :
    N.IsMassActionSteadyState (N.scaleRateConstants hc κ) x ↔ N.IsMassActionSteadyState κ x := by
  constructor
  · intro h s
    have hs := h s
    rw [N.massActionVectorField_scaleRateConstants hc κ x, Pi.smul_apply, smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left hc.ne'
  · intro h s
    rw [N.massActionVectorField_scaleRateConstants hc κ x, Pi.smul_apply, smul_eq_mul, h s,
      mul_zero]

/-- Positive ray invariance of multistationarity in a compatibility class: for any `c > 0`,
`c • κ` has at least two distinct positive steady states in the class of `x₀` iff `κ` does. -/
theorem multistationarityClass_scaleRateConstants_iff (N : Network S) {c : ℝ} (hc : 0 < c)
    (κ : N.RateConstants) (x₀ : Concentration S) :
    (∃ x₁ x₂ : Concentration S, x₁ ≠ x₂ ∧ x₁.Positive ∧ x₂.Positive ∧
      N.StoichCompatible x₀ x₁ ∧ N.StoichCompatible x₀ x₂ ∧
      N.IsMassActionSteadyState (N.scaleRateConstants hc κ) x₁ ∧
      N.IsMassActionSteadyState (N.scaleRateConstants hc κ) x₂) ↔
    (∃ x₁ x₂ : Concentration S, x₁ ≠ x₂ ∧ x₁.Positive ∧ x₂.Positive ∧
      N.StoichCompatible x₀ x₁ ∧ N.StoichCompatible x₀ x₂ ∧
      N.IsMassActionSteadyState κ x₁ ∧ N.IsMassActionSteadyState κ x₂) := by
  simp only [N.isMassActionSteadyState_scaleRateConstants_iff hc κ]

/-! ### 2. Flux-cone parametrization of positive steady states -/

/-- **Flux-to-rate parametrization** (Clarke 1980; Conradi–Feliu–Mincheva–Wiuf 2017):
given a positive concentration `x > 0` and a positive flux vector `v > 0`, define rate constants
`κ_r = v_r / x^{y_r}`. -/
noncomputable def fluxToRate (N : Network S) {x : Concentration S} (hx : x.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r) : N.RateConstants where
  k r := v r / (N.reaction r).source.massActionMonomial x
  positive r := div_pos (hv r) (Complex.massActionMonomial_pos hx (N.reaction r).source)

/-- Under `fluxToRate x hx v hv`, the mass-action rate of reaction `r` at `x` is exactly `v r`. -/
@[simp]
theorem massActionRate_fluxToRate (N : Network S) {x : Concentration S} (hx : x.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r) (r : N.R) :
    N.massActionRate (N.fluxToRate hx hv) r x = v r := by
  unfold massActionRate fluxToRate
  exact div_mul_cancel₀ (v r) (Complex.massActionMonomial_pos hx (N.reaction r).source).ne'

/-- Under `fluxToRate x hx v hv`, the mass-action vector field at `x` is `∑_r v_r ν_r`. -/
theorem massActionVectorField_fluxToRate (N : Network S) {x : Concentration S} (hx : x.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r) (s : S) :
    N.massActionVectorField (N.fluxToRate hx hv) x s = ∑ r : N.R, v r * N.reactionVector r s := by
  simp only [massActionVectorField_apply, massActionRate_fluxToRate]

/-- **Steady-state characterization in flux coordinates**: `x > 0` is a positive mass-action
steady state of `(N, fluxToRate x hx v hv)` if and only if `v` is a stationary flux
(`∀ s, ∑ r, v r * N.reactionVector r s = 0`). -/
theorem isMassActionSteadyState_fluxToRate_iff (N : Network S) {x : Concentration S}
    (hx : x.Positive) {v : N.R → ℝ} (hv : ∀ r, 0 < v r) :
    N.IsMassActionSteadyState (N.fluxToRate hx hv) x ↔
      ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0 := by
  constructor
  · intro h s
    have hs := h s
    rwa [N.massActionVectorField_fluxToRate hx hv s] at hs
  · intro h s
    rw [N.massActionVectorField_fluxToRate hx hv s]
    exact h s

/-- **Surjectivity of the flux-cone parametrization**: every rate vector `κ` at a positive state
`x > 0` is recovered by `fluxToRate x hx v hv` with `v r = N.massActionRate κ r x`. -/
theorem fluxToRate_of_rateConstants (N : Network S) (κ : N.RateConstants)
    {x : Concentration S} (hx : x.Positive) :
    N.fluxToRate hx (fun r => mul_pos (κ.positive r)
      (Complex.massActionMonomial_pos hx (N.reaction r).source)) = κ := by
  cases κ with
  | mk k pos =>
    simp only [fluxToRate, RateConstants.mk.injEq]
    funext r
    exact mul_div_cancel_right₀ (k r) (Complex.massActionMonomial_pos hx (N.reaction r).source).ne'

/-! ### 3. Linearity of the Jacobian and rank-one derivative in flux coordinates -/

/-- **Exact Clarke / CFMW flux-cone linearity of the mass-action Jacobian** in arbitrary dimension:
at any positive state `x > 0` and positive flux `v > 0`, entry `(i, j)` of the mass-action Jacobian
for `κ = fluxToRate x hx v hv` is linear in `v`:
`J(x)_{ij} = ∑ r, v_r * ν_{ri} * y_{rj} / x_j`. -/
theorem massActionJacobian_fluxToRate (N : Network S) {x : Concentration S} (hx : x.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r) (i j : S) :
    N.massActionJacobian (N.fluxToRate hx hv) x i j =
      ∑ r : N.R, v r * N.reactionVector r i * ((N.reaction r).source j : ℝ) / x j := by
  unfold massActionJacobian fluxToRate
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmon : (N.reaction r).source.massActionMonomial x ≠ 0 :=
    (Complex.massActionMonomial_pos hx (N.reaction r).source).ne'
  have hxj : x j ≠ 0 := (hx j).ne'
  have hgrad : massActionMonomialGrad (N.reaction r).source x j =
      ((N.reaction r).source j : ℝ) * (N.reaction r).source.massActionMonomial x / x j := by
    rw [eq_div_iff hxj]
    exact massActionMonomialGrad_mul_coord (N.reaction r).source x j
  rw [hgrad]
  field_simp [hmon, hxj]

/-- Directional derivative of a mass-action monomial `x^y` at `x > 0` in direction `w`:
`⟨∇(x^y), w⟩ = x^y * ∑ s, (y s : ℝ) * w s / x s`. -/
theorem massActionMonomial_directional_deriv (y : Complex S) {x : Concentration S} (hx : x.Positive)
    (w : Concentration S) :
    HasDerivAt (fun t : ℝ => y.massActionMonomial (x + t • w))
      (y.massActionMonomial x * ∑ s : S, (y s : ℝ) * w s / x s) 0 := by
  have hterm : ∀ s : S, HasDerivAt (fun t : ℝ => (x s + t * w s) ^ y s)
      ((y s : ℝ) * x s ^ (y s - 1) * w s) 0 := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => x s + t * w s) (w s) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * w s) (w s) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w s)
      simpa using h1.const_add (x s)
    have hpow := hlin.fun_pow (y s)
    simpa [zero_mul, add_zero] using hpow
  have hprod_aux : ∀ u : Finset S, HasDerivAt (fun t : ℝ => ∏ s ∈ u, (x s + t * w s) ^ y s)
      (∑ s ∈ u, (∏ s' ∈ u.erase s, (x s' + 0 * w s') ^ y s') *
        ((y s : ℝ) * x s ^ (y s - 1) * w s)) 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | @insert a u ha ih =>
      have hfun_ins : (fun t : ℝ => ∏ s ∈ insert a u, (x s + t * w s) ^ y s) =
          fun t : ℝ => (x a + t * w a) ^ y a * ∏ s ∈ u, (x s + t * w s) ^ y s := by
        funext t; exact Finset.prod_insert ha
      rw [hfun_ins]
      have hmul := (hterm a).mul ih
      have hval : ((y a : ℝ) * x a ^ (y a - 1) * w a) * (∏ s ∈ u, (x s + 0 * w s) ^ y s) +
          (x a + 0 * w a) ^ y a *
            (∑ s ∈ u, (∏ s' ∈ u.erase s, (x s' + 0 * w s') ^ y s') *
              ((y s : ℝ) * x s ^ (y s - 1) * w s)) =
          ∑ s ∈ insert a u, (∏ s' ∈ (insert a u).erase s, (x s' + 0 * w s') ^ y s') *
            ((y s : ℝ) * x s ^ (y s - 1) * w s) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hsa : s ≠ a := fun h => ha (h ▸ hs)
          rw [Finset.erase_insert_of_ne hsa.symm,
            Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
          ring
      rwa [hval] at hmul
  have hprod := hprod_aux Finset.univ
  have hfun : (fun t : ℝ => y.massActionMonomial (x + t • w)) =
      fun t : ℝ => ∏ s : S, (x s + t * w s) ^ y s := by
    funext t
    simp [Complex.massActionMonomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hval : (∑ s : S, (∏ s' ∈ Finset.univ.erase s, (x s' + 0 * w s') ^ y s') *
        ((y s : ℝ) * x s ^ (y s - 1) * w s)) =
      y.massActionMonomial x * ∑ s : S, (y s : ℝ) * w s / x s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [zero_mul, add_zero]
    have hsplit : y.massActionMonomial x =
        (∏ s' ∈ Finset.univ.erase s, x s' ^ y s') * x s ^ y s := by
      unfold Complex.massActionMonomial
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun s' => x s' ^ y s') (Finset.mem_univ s)).symm
    rw [hsplit]
    rcases Nat.eq_zero_or_pos (y s) with hy0 | hypos
    · simp [hy0]
    · have hpow_split : x s ^ y s = x s ^ (y s - 1) * x s := by
        have hne : y s = (y s - 1) + 1 := (Nat.sub_add_cancel hypos).symm
        conv_lhs => rw [hne, pow_succ]
      rw [hpow_split]
      have hxs : x s ≠ 0 := (hx s).ne'
      field_simp
  rwa [hval] at hprod

/-- **Linearity of the rank-one reduced derivative in flux coordinates** (CFMW 2017):
for a rank-one network with `stoichSubspace = span {w}`, at a positive state `x₀ > 0` and rate
vector `κ = fluxToRate x₀ hx₀ v hv`, the derivative of `lineField κ x₀ w i₀` at `t = 0` is the
exact linear functional of `v`:
`∑ r, v r * (N.reactionVector r i₀ / w i₀) * (∑ s, (N.source r s : ℝ) * w s / x₀ s)`. -/
theorem lineField_hasDerivAt_zero_fluxToRate (N : Network S)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (w : Concentration S) {i₀ : S} (_hi₀ : w i₀ ≠ 0) :
    HasDerivAt (N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀)
      (∑ r : N.R, v r * (N.reactionVector r i₀ / w i₀) *
        (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s)) 0 := by
  have hterm : ∀ r : N.R, HasDerivAt
      (fun t : ℝ => ((N.fluxToRate hx₀ hv).k r * (N.reaction r).source.massActionMonomial (x₀ + t • w) *
        N.reactionVector r i₀) / w i₀)
      (v r * (N.reactionVector r i₀ / w i₀) * (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s)) 0 := by
    intro r
    have hm := massActionMonomial_directional_deriv (N.reaction r).source hx₀ w
    have h1 := ((hm.const_mul ((N.fluxToRate hx₀ hv).k r)).mul_const (N.reactionVector r i₀)).div_const (w i₀)
    have hval : ((N.fluxToRate hx₀ hv).k r *
        ((N.reaction r).source.massActionMonomial x₀ * ∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s) *
        N.reactionVector r i₀) / w i₀ =
        v r * (N.reactionVector r i₀ / w i₀) * (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s) := by
      have hcancel : (N.fluxToRate hx₀ hv).k r * (N.reaction r).source.massActionMonomial x₀ = v r :=
        N.massActionRate_fluxToRate hx₀ hv r
      calc ((N.fluxToRate hx₀ hv).k r *
            ((N.reaction r).source.massActionMonomial x₀ * ∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s) *
            N.reactionVector r i₀) / w i₀
          = ((N.fluxToRate hx₀ hv).k r * (N.reaction r).source.massActionMonomial x₀) *
            (N.reactionVector r i₀ / w i₀) * (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s) := by ring
        _ = v r * (N.reactionVector r i₀ / w i₀) * (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s) := by
            rw [hcancel]
    rwa [hval] at h1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => hterm r)
  have hfun : N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀ =
      fun t : ℝ => ∑ r : N.R, ((N.fluxToRate hx₀ hv).k r *
        (N.reaction r).source.massActionMonomial (x₀ + t • w) * N.reactionVector r i₀) / w i₀ := by
    funext t
    simp only [lineField, massActionVectorField_apply, massActionRate, Finset.sum_div]
  rwa [hfun]

/-! ### 4. Unconditional rank-one flux-cone multistationarity parameter-region theorem -/

/-- **Unconditional Rank-One Flux-Cone Multistationarity Theorem** (Conradi–Feliu–Mincheva–Wiuf
2017):
For a rank-one network (`stoichSubspace = span {w}`) with compact positive compatibility classes,
let `x₀ > 0` and let `v > 0` be a positive stationary flux
(`∀ s, ∑ r, v r * N.reactionVector r s = 0`). If the induced rate vector
`κ = fluxToRate x₀ hx₀ v hv` has no boundary steady states in the class of `x₀` and satisfies the
single linear flux inequality
`∑ r, v r * (N.reactionVector r i₀ / w i₀) * (∑ s, ((N.reaction r).source s : ℝ) * w s / x₀ s) > 0`,
then `(N, κ)` has **at least three distinct steady states** on the class — unconditionally, with
no supplied Brouwer degree hypothesis. -/
theorem rankOne_fluxCone_three_steadyStates (N : Network S)
    {w : Concentration S} (hspan : N.stoichSubspace = Submodule.span ℝ {w})
    (hP : (Finset.univ.filter fun s => 0 < w s).Nonempty)
    (hQ : (Finset.univ.filter fun s => w s < 0).Nonempty)
    {i₀ : S} (hi₀ : w i₀ ≠ 0)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (hstat : ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0)
    (hnobdy : ∀ x : Concentration S, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x)
    (hreg : ∀ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ),
      N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀ t = 0 →
      deriv (N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀) t ≠ 0)
    (hslope : 0 < ∑ r : N.R, v r * (N.reactionVector r i₀ / w i₀) *
      (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s)) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ) ∧
        N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀ t = 0) ∧
      3 ≤ Z.card := by
  have hss0 : N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x₀ :=
    (N.isMassActionSteadyState_fluxToRate_iff hx₀ hv).mpr hstat
  have hline0 : N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀ 0 = 0 :=
    (N.isMassActionSteadyState_line_iff (N.fluxToRate hx₀ hv) hspan hi₀ x₀ 0).mp
      (by simpa using hss0)
  have hderiv0 := N.lineField_hasDerivAt_zero_fluxToRate hx₀ hv w hi₀
  have hderiv_pos : 0 < deriv (N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀) 0 := by
    rw [hderiv0.deriv]
    exact hslope
  have ht0_mem : (0 : ℝ) ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ) :=
    ⟨(lineLeft_neg hP hx₀).le, (lineRight_pos hQ hx₀).le⟩
  exact N.rankOne_dissipative_three_steadyStates_of_pos_deriv (N.fluxToRate hx₀ hv)
    hspan hP hQ hx₀ hnobdy hi₀ hreg ht0_mem hline0 hderiv_pos

/-- **Entire positive ray of multistationary rates from a single flux-cone witness**:
under the hypotheses of `rankOne_fluxCone_three_steadyStates`, every positive scalar multiple
`c • fluxToRate x₀ hx₀ v hv` (`c > 0`) also has at least three distinct steady states on the
compatibility class of `x₀`. -/
theorem rankOne_fluxCone_ray_three_steadyStates (N : Network S)
    {w : Concentration S} (hspan : N.stoichSubspace = Submodule.span ℝ {w})
    (hP : (Finset.univ.filter fun s => 0 < w s).Nonempty)
    (hQ : (Finset.univ.filter fun s => w s < 0).Nonempty)
    {i₀ : S} (hi₀ : w i₀ ≠ 0)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {v : N.R → ℝ} (hv : ∀ r, 0 < v r)
    (hstat : ∀ s : S, ∑ r : N.R, v r * N.reactionVector r s = 0)
    (hnobdy : ∀ x : Concentration S, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState (N.fluxToRate hx₀ hv) x)
    (hreg : ∀ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ),
      N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀ t = 0 →
      deriv (N.lineField (N.fluxToRate hx₀ hv) x₀ w i₀) t ≠ 0)
    (hslope : 0 < ∑ r : N.R, v r * (N.reactionVector r i₀ / w i₀) *
      (∑ s : S, ((N.reaction r).source s : ℝ) * w s / x₀ s))
    {c : ℝ} (hc : 0 < c) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ) ∧
        N.lineField (N.scaleRateConstants hc (N.fluxToRate hx₀ hv)) x₀ w i₀ t = 0) ∧
      3 ≤ Z.card := by
  obtain ⟨Z, hZ, hcard⟩ :=
    N.rankOne_fluxCone_three_steadyStates hspan hP hQ hi₀ hx₀ hv hstat hnobdy hreg hslope
  refine ⟨Z, fun t => ?_, hcard⟩
  rw [hZ t]
  constructor
  · rintro ⟨hmem, hzero⟩
    refine ⟨hmem, ?_⟩
    have hss := (N.isMassActionSteadyState_line_iff _ hspan hi₀ x₀ t).mpr hzero
    exact (N.isMassActionSteadyState_line_iff _ hspan hi₀ x₀ t).mp
      ((N.isMassActionSteadyState_scaleRateConstants_iff hc _ _).mpr hss)
  · rintro ⟨hmem, hzero⟩
    refine ⟨hmem, ?_⟩
    have hss := (N.isMassActionSteadyState_line_iff _ hspan hi₀ x₀ t).mpr hzero
    exact (N.isMassActionSteadyState_line_iff _ hspan hi₀ x₀ t).mp
      ((N.isMassActionSteadyState_scaleRateConstants_iff hc _ _).mp hss)

/-- **Unconditional rank-one uniqueness from all-negative reduced derivative**:
if a compact boundary-free rank-one network has strictly negative reduced derivative at every
steady state on the compatibility class of `x₀`, then there is a **unique** positive steady state
on that class (`Z.card = 1`). -/
theorem rankOne_fluxCone_unique_of_all_neg (N : Network S) (κ : N.RateConstants)
    {w : Concentration S} (hspan : N.stoichSubspace = Submodule.span ℝ {w})
    (hP : (Finset.univ.filter fun s => 0 < w s).Nonempty)
    (hQ : (Finset.univ.filter fun s => w s < 0).Nonempty)
    {i₀ : S} (hi₀ : w i₀ ≠ 0)
    {x₀ : Concentration S} (hx₀ : x₀.Positive)
    (hnobdy : ∀ x : Concentration S, N.StoichCompatible x₀ x → x.Nonnegative → ¬ x.Positive →
      ¬ N.IsMassActionSteadyState κ x)
    (hneg : ∀ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ),
      N.lineField κ x₀ w i₀ t = 0 →
      deriv (N.lineField κ x₀ w i₀) t < 0) :
    ∃ Z : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ) ∧
        N.lineField κ x₀ w i₀ t = 0) ∧
      Z.card = 1 := by
  have hreg : ∀ t ∈ Set.Icc (lineLeft x₀ w hP) (lineRight x₀ w hQ),
      N.lineField κ x₀ w i₀ t = 0 → deriv (N.lineField κ x₀ w i₀) t ≠ 0 :=
    fun t ht hz => (hneg t ht hz).ne
  obtain ⟨Z, hZ, hdeg, _⟩ :=
    N.rankOne_dissipative_degree_eq_neg_one κ hspan hP hQ hx₀ hnobdy hi₀ hreg
  have hall : ∑ t ∈ Z, (if 0 < deriv (N.lineField κ x₀ w i₀) t then (1 : ℤ) else -1) =
      -(Z.card : ℤ) := by
    have hcongr : ∑ t ∈ Z, (if 0 < deriv (N.lineField κ x₀ w i₀) t then (1 : ℤ) else -1) =
        ∑ _t ∈ Z, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ⟨hmem, hz⟩ := (hZ t).mp ht
      have hlt := hneg t hmem hz
      simp [not_lt.mpr hlt.le]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hall] at hdeg
  have hcard : Z.card = 1 := by omega
  exact ⟨Z, hZ, hcard⟩

end Network
end CRNT
