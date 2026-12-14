import CRNT.Multistationarity.OneReactionReversible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Card

/-!
# Feliu–Helmer Conjecture 4.1: at most three positive steady states for fully open `a ⇌ b`

This module proves **Feliu–Helmer Conjecture 4.1** (E. Feliu and M. Helmer,
*Multistationarity and bistability for fewnomial chemical reaction networks*, arXiv:1807.02991,
2018): for any finite species set `S`, any complexes `a, b : Complex S` (no restriction on
`n = |S|` or on the stoichiometric exponents), and any positive mass-action rate constants, the
fully open network `(revPair a b).fullyOpen` with one reversible non-flow reaction `a ⇌ b` and
all inflow/outflow reactions `0 ⇌ X_s` has **at most three** positive steady states.

## Proof outline

1. **1D flux reduction.** Every positive steady state `x` has net flux `w = l₁ x^a - l₂ x^b`
   lying in the open interval `I = {w | ∀ s, 0 < kin s + d s * w}` (where `d s = b s - a s`),
   with `x s = (kin s + d s * w) / c s`, and `G(w) = A(w) - B(w) - w = 0`, where
   `A(w) = l₁ ∏ x_s(w)^{a_s}` and `B(w) = l₂ ∏ x_s(w)^{b_s}`. The map `x ↦ w` is injective.
2. **Sign localization.** For `a ≠ b`, the ratio `R(w) = B(w) / A(w)` is strictly increasing on
   `I`. Hence:
   * if `R(0) = 1`, then `w = 0` is the unique zero of `G` in `I`;
   * if `R(0) < 1`, then every zero of `G` in `I` lies in the open subinterval
     `J = {w ∈ I | 0 < w ∧ R(w) < 1}`;
   * if `R(0) > 1`, swapping `(a, l₁) ↔ (b, l₂)` and `w ↦ -w` reduces to `R(0) < 1`.
3. **Strict concavity of `H(w) = w (log ((A(w) - B(w)) / w))'`.** On `J`, `G(w) = 0` iff
   `Φ(w) = log A(w) + log (1 - R(w)) - log w = 0`, with `Φ'(w) = H(w) / w` and
   ```text
   H(w) = ∑_s (a_s d_s w) / (kin_s + d_s w) - 1 - w R'(w) / (1 - R(w)).
   ```
   * Each summand `(a_s d_s w) / (kin_s + d_s w)` has second derivative
     `-2 a_s d_s² kin_s / (kin_s + d_s w)³ ≤ 0` regardless of the sign of `d_s`.
   * Because each factor of `R(w)` is either `(x_s(w))^{b_s - a_s}` (with `b_s - a_s ∈ ℕ≥1` and
     `x_s' > 0`) or `(x_s(w))^{-(a_s - b_s)}` (with `a_s - b_s ∈ ℕ≥1` and `x_s' < 0`), every factor
     is positive with nonnegative 1st, 2nd, and 3rd derivatives; by the Leibniz rule, `R > 0`,
     `R' > 0`, `R'' ≥ 0`, `R''' ≥ 0` on `J`.
   * Consequently `L(w) = R'(w) / (1 - R(w))` satisfies `L'(w) > 0` and `L''(w) > 0` on `J`, so
     `(-w L(w))'' = -(2 L'(w) + w L''(w)) < 0` strictly on `J`.
   Thus `H''(w) < 0` strictly on `J`.
4. **Rolle's theorem.** Strictly negative `H''` implies `H'` has at most 1 zero on `J`, `H` (and
   hence `Φ' = H / id`) has at most 2 zeros on `J`, and `Φ` (hence `G`) has at most 3 zeros on `J`.

Nothing here is an axiom or a `sorry`.
-/

open Finset Set

namespace CRNT
namespace Network
namespace FeliuHelmer

/-! ## Section 1: Rolle's theorem chain -/

private theorem no_two_zeros_of_deriv_neg {f f' : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hd : ∀ w ∈ J, HasDerivAt f (f' w) w) (hneg : ∀ w ∈ J, f' w < 0)
    {w₁ w₂ : ℝ} (h₁ : w₁ ∈ J) (h₂ : w₂ ∈ J) (hz₁ : f w₁ = 0) (hz₂ : f w₂ = 0)
    (hlt : w₁ < w₂) : False := by
  have hsub : Icc w₁ w₂ ⊆ J := hJ.out h₁ h₂
  have hcont : ContinuousOn f (Icc w₁ w₂) := fun w hw =>
    (hd w (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_zero hlt hcont (hz₁.trans hz₂.symm)
    (fun w hw => hd w (hsub (Ioo_subset_Icc_self hw)))
  exact (hneg c (hsub (Ioo_subset_Icc_self hc))).ne hfc

private theorem no_three_zeros_of_second_deriv_neg {H H' H'' : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hd1 : ∀ w ∈ J, HasDerivAt H (H' w) w)
    (hd2 : ∀ w ∈ J, HasDerivAt H' (H'' w) w)
    (hneg : ∀ w ∈ J, H'' w < 0)
    {w₁ w₂ w₃ : ℝ} (h₁ : w₁ ∈ J) (h₂ : w₂ ∈ J) (h₃ : w₃ ∈ J)
    (hz₁ : H w₁ = 0) (hz₂ : H w₂ = 0) (hz₃ : H w₃ = 0)
    (hlt₁ : w₁ < w₂) (hlt₂ : w₂ < w₃) : False := by
  have hsub₁ : Icc w₁ w₂ ⊆ J := hJ.out h₁ h₂
  have hsub₂ : Icc w₂ w₃ ⊆ J := hJ.out h₂ h₃
  have hcont₁ : ContinuousOn H (Icc w₁ w₂) := fun w hw =>
    (hd1 w (hsub₁ hw)).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn H (Icc w₂ w₃) := fun w hw =>
    (hd1 w (hsub₂ hw)).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hHc₁⟩ := exists_hasDerivAt_eq_zero hlt₁ hcont₁ (hz₁.trans hz₂.symm)
    (fun w hw => hd1 w (hsub₁ (Ioo_subset_Icc_self hw)))
  obtain ⟨c₂, hc₂, hHc₂⟩ := exists_hasDerivAt_eq_zero hlt₂ hcont₂ (hz₂.trans hz₃.symm)
    (fun w hw => hd1 w (hsub₂ (Ioo_subset_Icc_self hw)))
  exact no_two_zeros_of_deriv_neg hJ hd2 hneg
    (hsub₁ (Ioo_subset_Icc_self hc₁)) (hsub₂ (Ioo_subset_Icc_self hc₂))
    hHc₁ hHc₂ (hc₁.2.trans hc₂.1)

private theorem no_four_zeros_of_scaled_deriv_concave {Φ H H' H'' : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hpos : ∀ w ∈ J, 0 < w)
    (hdΦ : ∀ w ∈ J, HasDerivAt Φ (H w / w) w)
    (hd1 : ∀ w ∈ J, HasDerivAt H (H' w) w)
    (hd2 : ∀ w ∈ J, HasDerivAt H' (H'' w) w)
    (hneg : ∀ w ∈ J, H'' w < 0)
    {w₁ w₂ w₃ w₄ : ℝ} (h₁ : w₁ ∈ J) (h₂ : w₂ ∈ J) (h₃ : w₃ ∈ J) (h₄ : w₄ ∈ J)
    (hz₁ : Φ w₁ = 0) (hz₂ : Φ w₂ = 0) (hz₃ : Φ w₃ = 0) (hz₄ : Φ w₄ = 0)
    (hlt₁ : w₁ < w₂) (hlt₂ : w₂ < w₃) (hlt₃ : w₃ < w₄) : False := by
  have step : ∀ {a b : ℝ}, a ∈ J → b ∈ J → Φ a = 0 → Φ b = 0 → a < b →
      ∃ c ∈ Ioo a b, c ∈ J ∧ H c = 0 := by
    intro a b ha hb hza hzb hab
    have hsub : Icc a b ⊆ J := hJ.out ha hb
    have hcont : ContinuousOn Φ (Icc a b) := fun w hw =>
      (hdΦ w (hsub hw)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hΦc⟩ := exists_hasDerivAt_eq_zero hab hcont (hza.trans hzb.symm)
      (fun w hw => hdΦ w (hsub (Ioo_subset_Icc_self hw)))
    have hcJ : c ∈ J := hsub (Ioo_subset_Icc_self hc)
    have hHc : H c = 0 := (div_eq_zero_iff.mp hΦc).resolve_right (hpos c hcJ).ne'
    exact ⟨c, hc, hcJ, hHc⟩
  obtain ⟨c₁, hc₁, hc₁J, hHc₁⟩ := step h₁ h₂ hz₁ hz₂ hlt₁
  obtain ⟨c₂, hc₂, hc₂J, hHc₂⟩ := step h₂ h₃ hz₂ hz₃ hlt₂
  obtain ⟨c₃, hc₃, hc₃J, hHc₃⟩ := step h₃ h₄ hz₃ hz₄ hlt₃
  exact no_three_zeros_of_second_deriv_neg hJ hd1 hd2 hneg hc₁J hc₂J hc₃J hHc₁ hHc₂ hHc₃
    (hc₁.2.trans hc₂.1) (hc₂.2.trans hc₃.1)

/-! ## Section 2: Positive functions with nonnegative 1st, 2nd, and 3rd derivatives -/

/-- A positive `C³` function on `J` whose 1st, 2nd, and 3rd derivatives are all nonnegative. -/
private def PosDeriv3 (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f1 f2 f3 : ℝ → ℝ,
    (∀ w ∈ J, HasDerivAt f (f1 w) w) ∧
    (∀ w ∈ J, HasDerivAt f1 (f2 w) w) ∧
    (∀ w ∈ J, HasDerivAt f2 (f3 w) w) ∧
    (∀ w ∈ J, 0 < f w) ∧
    (∀ w ∈ J, 0 ≤ f1 w) ∧
    (∀ w ∈ J, 0 ≤ f2 w) ∧
    (∀ w ∈ J, 0 ≤ f3 w)

/-- Same as `PosDeriv3`, with strictly positive first derivative on `J`. -/
private def PosDeriv3Strict (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f1 f2 f3 : ℝ → ℝ,
    (∀ w ∈ J, HasDerivAt f (f1 w) w) ∧
    (∀ w ∈ J, HasDerivAt f1 (f2 w) w) ∧
    (∀ w ∈ J, HasDerivAt f2 (f3 w) w) ∧
    (∀ w ∈ J, 0 < f w) ∧
    (∀ w ∈ J, 0 < f1 w) ∧
    (∀ w ∈ J, 0 ≤ f2 w) ∧
    (∀ w ∈ J, 0 ≤ f3 w)

namespace PosDeriv3

private theorem of_strict {J : Set ℝ} {f : ℝ → ℝ} (h : PosDeriv3Strict J f) : PosDeriv3 J f := by
  obtain ⟨f1, f2, f3, hd1, hd2, hd3, h0, h1, h2, h3⟩ := h
  exact ⟨f1, f2, f3, hd1, hd2, hd3, h0, fun w hw => (h1 w hw).le, h2, h3⟩

private theorem const {J : Set ℝ} (c : ℝ) (hc : 0 < c) : PosDeriv3 J (fun _ => c) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0,
    fun w _ => hasDerivAt_const w c,
    fun w _ => hasDerivAt_const w (0 : ℝ),
    fun w _ => hasDerivAt_const w (0 : ℝ),
    fun _ _ => hc, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

private theorem mul {J : Set ℝ} {f g : ℝ → ℝ} (hf : PosDeriv3 J f) (hg : PosDeriv3 J g) :
    PosDeriv3 J (fun w => f w * g w) := by
  obtain ⟨f1, f2, f3, hfd1, hfd2, hfd3, hf0, hf1, hf2, hf3⟩ := hf
  obtain ⟨g1, g2, g3, hgd1, hgd2, hgd3, hg0, hg1, hg2, hg3⟩ := hg
  refine ⟨fun w => f1 w * g w + f w * g1 w,
    fun w => f2 w * g w + 2 * f1 w * g1 w + f w * g2 w,
    fun w => f3 w * g w + 3 * f2 w * g1 w + 3 * f1 w * g2 w + f w * g3 w,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact (hfd1 w hw).fun_mul (hgd1 w hw)
  · intro w hw
    have h := ((hfd2 w hw).fun_mul (hgd1 w hw)).fun_add ((hfd1 w hw).fun_mul (hgd2 w hw))
    convert h using 1; ring
  · intro w hw
    have h1 := (hfd3 w hw).fun_mul (hgd1 w hw)
    have hmid := ((hfd2 w hw).const_mul (2 : ℝ)).fun_mul (hgd2 w hw)
    have h3 := (hfd1 w hw).fun_mul (hgd3 w hw)
    have hsum := (h1.fun_add hmid).fun_add h3
    convert hsum using 1; ring
  · intro w hw; exact mul_pos (hf0 w hw) (hg0 w hw)
  · intro w hw
    exact add_nonneg (mul_nonneg (hf1 w hw) (hg0 w hw).le) (mul_nonneg (hf0 w hw).le (hg1 w hw))
  · intro w hw
    have := hf0 w hw; have := hg0 w hw; have := hf1 w hw; have := hg1 w hw
    have := hf2 w hw; have := hg2 w hw; positivity
  · intro w hw
    have := hf0 w hw; have := hg0 w hw; have := hf1 w hw; have := hg1 w hw
    have := hf2 w hw; have := hg2 w hw; have := hf3 w hw; have := hg3 w hw; positivity

private theorem mul_strict_left {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : PosDeriv3Strict J f) (hg : PosDeriv3 J g) :
    PosDeriv3Strict J (fun w => f w * g w) := by
  obtain ⟨f1, f2, f3, hfd1, hfd2, hfd3, hf0, hf1, hf2, hf3⟩ := hf
  obtain ⟨g1, g2, g3, hgd1, hgd2, hgd3, hg0, hg1, hg2, hg3⟩ := hg
  refine ⟨fun w => f1 w * g w + f w * g1 w,
    fun w => f2 w * g w + 2 * f1 w * g1 w + f w * g2 w,
    fun w => f3 w * g w + 3 * f2 w * g1 w + 3 * f1 w * g2 w + f w * g3 w,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact (hfd1 w hw).fun_mul (hgd1 w hw)
  · intro w hw
    have h := ((hfd2 w hw).fun_mul (hgd1 w hw)).fun_add ((hfd1 w hw).fun_mul (hgd2 w hw))
    convert h using 1; ring
  · intro w hw
    have h1 := (hfd3 w hw).fun_mul (hgd1 w hw)
    have hmid := ((hfd2 w hw).const_mul (2 : ℝ)).fun_mul (hgd2 w hw)
    have h3 := (hfd1 w hw).fun_mul (hgd3 w hw)
    convert (h1.fun_add hmid).fun_add h3 using 1; ring
  · intro w hw; exact mul_pos (hf0 w hw) (hg0 w hw)
  · intro w hw
    have h1 : 0 < f1 w * g w := mul_pos (hf1 w hw) (hg0 w hw)
    have h2 : 0 ≤ f w * g1 w := mul_nonneg (hf0 w hw).le (hg1 w hw)
    linarith
  · intro w hw
    have := hf0 w hw; have := hg0 w hw; have := (hf1 w hw).le; have := hg1 w hw
    have := hf2 w hw; have := hg2 w hw; positivity
  · intro w hw
    have := hf0 w hw; have := hg0 w hw; have := (hf1 w hw).le; have := hg1 w hw
    have := hf2 w hw; have := hg2 w hw; have := hf3 w hw; have := hg3 w hw; positivity

private theorem mul_strict_right {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : PosDeriv3 J f) (hg : PosDeriv3Strict J g) :
    PosDeriv3Strict J (fun w => f w * g w) := by
  have h := mul_strict_left hg hf
  convert h using 1
  funext w; ring

private theorem pow {J : Set ℝ} {f : ℝ → ℝ} (hf : PosDeriv3 J f) :
    ∀ m : ℕ, PosDeriv3 J (fun w => f w ^ m)
  | 0 => by simpa using const (J := J) 1 one_pos
  | m + 1 => by
      have h := mul (pow hf m) hf
      convert h using 1; funext w; exact pow_succ (f w) m

private theorem pow_strict {J : Set ℝ} {f : ℝ → ℝ} (hf : PosDeriv3Strict J f) :
    ∀ {m : ℕ}, 0 < m → PosDeriv3Strict J (fun w => f w ^ m)
  | 0, hm => absurd hm (lt_irrefl 0)
  | m + 1, _ => by
      have h := mul_strict_right (pow (of_strict hf) m) hf
      convert h using 1; funext w; exact pow_succ (f w) m

private theorem linearPos {J : Set ℝ} (α β : ℝ) (hα : 0 < α) (hpos : ∀ w ∈ J, 0 < β + α * w) :
    PosDeriv3Strict J (fun w => β + α * w) := by
  refine ⟨fun _ => α, fun _ => 0, fun _ => 0, ?_, fun w _ => hasDerivAt_const w α,
    fun w _ => hasDerivAt_const w (0 : ℝ), hpos, fun _ _ => hα, fun _ _ => le_rfl,
    fun _ _ => le_rfl⟩
  intro w _
  have h := (hasDerivAt_const w β).fun_add ((hasDerivAt_id' w).const_mul α)
  convert h using 1; ring

private theorem invLinearNeg {J : Set ℝ} (α β : ℝ) (hα : 0 < α) (hpos : ∀ w ∈ J, 0 < β - α * w) :
    PosDeriv3Strict J (fun w => (β - α * w)⁻¹) := by
  have hlin : ∀ w, HasDerivAt (fun t => β - α * t) (-α) w := fun w => by
    have h := (hasDerivAt_const w β).fun_sub ((hasDerivAt_id' w).const_mul α)
    convert h using 1; ring
  have hinv : ∀ w ∈ J, HasDerivAt (fun t => (β - α * t)⁻¹) (α * (β - α * w)⁻¹ ^ 2) w := by
    intro w hw
    have hne : β - α * w ≠ 0 := (hpos w hw).ne'
    convert (hlin w).inv hne using 1
    field_simp
  refine ⟨fun w => α * (β - α * w)⁻¹ ^ 2,
    fun w => 2 * α ^ 2 * (β - α * w)⁻¹ ^ 3,
    fun w => 6 * α ^ 3 * (β - α * w)⁻¹ ^ 4,
    hinv, ?_, ?_, fun w hw => inv_pos.mpr (hpos w hw),
    fun w hw => by have := hpos w hw; positivity,
    fun w hw => by have := hpos w hw; positivity,
    fun w hw => by have := hpos w hw; positivity⟩
  · intro w hw
    have hpow := ((hinv w hw).pow 2).const_mul α
    convert hpow using 1; ring
  · intro w hw
    have hpow := ((hinv w hw).pow 3).const_mul (2 * α ^ 2)
    convert hpow using 1; ring

private theorem finsetProd {ι : Type*} [DecidableEq ι] {J : Set ℝ}
    (s : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, PosDeriv3 J (F i)) :
    PosDeriv3 J (fun w => ∏ i ∈ s, F i w) := by
  induction s using Finset.induction_on with
  | empty =>
    convert const (J := J) 1 one_pos using 1
    funext w; exact Finset.prod_empty
  | @insert a t ha ih =>
    have hm := mul (hF a (mem_insert_self a t)) (ih fun i hi => hF i (mem_insert_of_mem hi))
    convert hm using 1
    funext w; exact prod_insert (f := fun i => F i w) ha

private theorem finsetProd_strict {ι : Type*} [DecidableEq ι] {J : Set ℝ}
    (s : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, PosDeriv3 J (F i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hstrict : PosDeriv3Strict J (F i₀)) :
    PosDeriv3Strict J (fun w => ∏ i ∈ s, F i w) := by
  have hrest : PosDeriv3 J (fun w => ∏ i ∈ s.erase i₀, F i w) :=
    finsetProd (s.erase i₀) F fun i hi => hF i (mem_of_mem_erase hi)
  have hm := mul_strict_left hstrict hrest
  convert hm using 1
  funext w; exact (mul_prod_erase s (fun i => F i w) hi₀).symm

end PosDeriv3

/-! ## Section 3: Strict concavity of `-w R'(w) / (1 - R(w))` and of `∑ a_s d_s w / (κ_s + d_s w)` -/

private theorem neg_w_log_one_sub_derivs {J : Set ℝ} {R R1 R2 R3 : ℝ → ℝ}
    (hd1 : ∀ w ∈ J, HasDerivAt R (R1 w) w)
    (hd2 : ∀ w ∈ J, HasDerivAt R1 (R2 w) w)
    (hd3 : ∀ w ∈ J, HasDerivAt R2 (R3 w) w)
    (hRlt : ∀ w ∈ J, R w < 1)
    (hR1pos : ∀ w ∈ J, 0 < R1 w)
    (hR2nn : ∀ w ∈ J, 0 ≤ R2 w)
    (hR3nn : ∀ w ∈ J, 0 ≤ R3 w)
    (hwpos : ∀ w ∈ J, 0 < w) :
    ∃ (T3' T3'' : ℝ → ℝ),
      (∀ w ∈ J, HasDerivAt (fun t => -(t * (R1 t / (1 - R t)))) (T3' w) w) ∧
      (∀ w ∈ J, HasDerivAt T3' (T3'' w) w) ∧
      (∀ w ∈ J, T3'' w < 0) := by
  let L : ℝ → ℝ := fun w => R1 w / (1 - R w)
  let L1 : ℝ → ℝ := fun w => (R2 w * (1 - R w) + R1 w ^ 2) / (1 - R w) ^ 2
  let L2 : ℝ → ℝ := fun w =>
    (R3 w * (1 - R w) ^ 2 + 3 * R1 w * R2 w * (1 - R w) + 2 * R1 w ^ 3) / (1 - R w) ^ 3
  have h1mR : ∀ w ∈ J, 0 < 1 - R w := fun w hw => sub_pos.mpr (hRlt w hw)
  have hd_1mR : ∀ w ∈ J, HasDerivAt (fun t => 1 - R t) (-R1 w) w := fun w hw => by
    have h := (hasDerivAt_const w (1 : ℝ)).fun_sub (hd1 w hw)
    convert h using 1; ring
  have hdL : ∀ w ∈ J, HasDerivAt L (L1 w) w := by
    intro w hw
    have hne : 1 - R w ≠ 0 := (h1mR w hw).ne'
    convert (hd2 w hw).fun_div (hd_1mR w hw) hne using 1
    simp only [L1]; ring
  have hdL1 : ∀ w ∈ J, HasDerivAt L1 (L2 w) w := by
    intro w hw
    have hnum : HasDerivAt (fun t => R2 t * (1 - R t) + R1 t ^ 2)
        (R3 w * (1 - R w) + R2 w * (-R1 w) + 2 * R1 w * R2 w) w := by
      have h1 := (hd3 w hw).fun_mul (hd_1mR w hw)
      have h2 := (hd2 w hw).pow 2
      convert h1.fun_add h2 using 1; ring
    have hden2 : HasDerivAt (fun t => (1 - R t) ^ 2) (2 * (1 - R w) * (-R1 w)) w := by
      convert (hd_1mR w hw).pow 2 using 1; ring
    have hne : (1 - R w) ^ 2 ≠ 0 := pow_ne_zero 2 (h1mR w hw).ne'
    have hdiv := hnum.fun_div hden2 hne
    convert hdiv using 1
    have hne1 : 1 - R w ≠ 0 := (h1mR w hw).ne'
    simp only [L2]
    field_simp
    ring
  refine ⟨fun w => -(L w + w * L1 w), fun w => -(2 * L1 w + w * L2 w), ?_, ?_, ?_⟩
  · intro w hw
    have h := ((hasDerivAt_id' w).fun_mul (hdL w hw)).fun_neg
    convert h using 1; ring
  · intro w hw
    have h := ((hdL w hw).fun_add ((hasDerivAt_id' w).fun_mul (hdL1 w hw))).fun_neg
    convert h using 1; ring
  · intro w hw
    have h1 := h1mR w hw
    have h2 := hR1pos w hw
    have h3 := hR2nn w hw
    have h4 := hR3nn w hw
    have h5 := hwpos w hw
    have hL1_pos : 0 < L1 w := by
      simp only [L1]
      exact div_pos (by nlinarith) (pow_pos h1 2)
    have hL2_pos : 0 < L2 w := by
      simp only [L2]
      have hnum : 0 < R3 w * (1 - R w) ^ 2 + 3 * R1 w * R2 w * (1 - R w) + 2 * R1 w ^ 3 := by
        have ht1 : 0 ≤ R3 w * (1 - R w) ^ 2 := mul_nonneg h4 (sq_nonneg _)
        have ht2 : 0 ≤ 3 * R1 w * R2 w * (1 - R w) := by positivity
        have ht3 : 0 < 2 * R1 w ^ 3 := by positivity
        linarith
      exact div_pos hnum (pow_pos h1 3)
    linarith [mul_pos h5 hL2_pos]

private theorem linear_frac_concave {J : Set ℝ} (a : ℕ) (d κ : ℝ) (hκ : 0 < κ)
    (hpos : ∀ w ∈ J, 0 < κ + d * w) :
    (∀ w ∈ J, HasDerivAt (fun t => (a : ℝ) * d * t / (κ + d * t))
      ((a : ℝ) * d * κ / (κ + d * w) ^ 2) w) ∧
    (∀ w ∈ J, HasDerivAt (fun t => (a : ℝ) * d * κ / (κ + d * t) ^ 2)
      (-2 * (a : ℝ) * d ^ 2 * κ / (κ + d * w) ^ 3) w) ∧
    (∀ w ∈ J, -2 * (a : ℝ) * d ^ 2 * κ / (κ + d * w) ^ 3 ≤ 0) := by
  have hden : ∀ w, HasDerivAt (fun t => κ + d * t) d w := fun w => by
    have h := (hasDerivAt_const w κ).fun_add ((hasDerivAt_id' w).const_mul d)
    convert h using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hnum : HasDerivAt (fun t => (a : ℝ) * d * t) ((a : ℝ) * d) w := by
      have h := (hasDerivAt_id' w).const_mul ((a : ℝ) * d)
      convert h using 1; ring
    have hne : κ + d * w ≠ 0 := (hpos w hw).ne'
    convert hnum.fun_div (hden w) hne using 1; ring
  · intro w hw
    have hden2 : HasDerivAt (fun t => (κ + d * t) ^ 2) (2 * (κ + d * w) * d) w := by
      convert (hden w).pow 2 using 1; ring
    have hne : (κ + d * w) ^ 2 ≠ 0 := pow_ne_zero 2 (hpos w hw).ne'
    have h := (hasDerivAt_const w ((a : ℝ) * d * κ)).fun_div hden2 hne
    convert h using 1
    have hne1 : κ + d * w ≠ 0 := (hpos w hw).ne'
    field_simp; ring
  · intro w hw
    have hden3 : 0 < (κ + d * w) ^ 3 := pow_pos (hpos w hw) 3
    have hnum : -2 * (a : ℝ) * d ^ 2 * κ ≤ 0 := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      nlinarith [mul_nonneg ha hd2]
    exact div_nonpos_of_nonpos_of_nonneg hnum hden3.le

/-! ## Section 4: Core 1D bound for Feliu–Helmer system (31) -/

section Core

variable {S : Type*} [DecidableEq S] [Fintype S]

private theorem pow_div_pow_of_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (h : a ≤ b) :
    x ^ b / x ^ a = x ^ (b - a) := by
  rw [div_eq_iff (pow_ne_zero a hx.ne'), ← pow_add, Nat.sub_add_cancel h]

private theorem pow_div_pow_of_gt {x : ℝ} (hx : 0 < x) {a b : ℕ} (h : b ≤ a) :
    x ^ b / x ^ a = (x⁻¹) ^ (a - b) := by
  rw [inv_pow, div_eq_iff (pow_ne_zero a hx.ne'), inv_mul_eq_div,
    eq_div_iff (pow_ne_zero (a - b) hx.ne'), ← pow_add, Nat.add_sub_cancel' h]

/-- On `J = {w ∈ I | 0 < w ∧ B w < A w}`, when `a ≠ b`, the 1D flux equation
`l₁ ∏ x_s(w)^{a_s} - l₂ ∏ x_s(w)^{b_s} - w = 0` has at most 3 roots. -/
private theorem flux_at_most_three_on_pos_branch
    (a b : S → ℕ) (hab : a ≠ b)
    (l₁ l₂ : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (c κ : S → ℝ) (hc : ∀ s, 0 < c s) (hκ : ∀ s, 0 < κ s) :
    let d : S → ℝ := fun s => (b s : ℝ) - (a s : ℝ)
    let x : ℝ → S → ℝ := fun w s => (κ s + d s * w) / c s
    let A : ℝ → ℝ := fun w => l₁ * ∏ s, x w s ^ a s
    let B : ℝ → ℝ := fun w => l₂ * ∏ s, x w s ^ b s
    let G : ℝ → ℝ := fun w => A w - B w - w
    let I : Set ℝ := {w | ∀ s, 0 < κ s + d s * w}
    let J : Set ℝ := {w ∈ I | 0 < w ∧ B w < A w}
    ∀ w₁ w₂ w₃ w₄, w₁ ∈ J → w₂ ∈ J → w₃ ∈ J → w₄ ∈ J →
      G w₁ = 0 → G w₂ = 0 → G w₃ = 0 → G w₄ = 0 →
      w₁ < w₂ → w₂ < w₃ → w₃ < w₄ → False := by
  intro d x A B G I J w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ hz₁ hz₂ hz₃ hz₄ hlt₁ hlt₂ hlt₃
  have hxpos : ∀ w ∈ I, ∀ s, 0 < x w s := fun w hw s => div_pos (hw s) (hc s)
  have hApos : ∀ w ∈ I, 0 < A w := fun w hw =>
    mul_pos hl₁ (prod_pos fun s _ => pow_pos (hxpos w hw s) (a s))
  -- Define `R(w) = B(w) / A(w)` explicitly as a product of positive- and negative-power factors
  let factor : S → ℝ → ℝ := fun s w =>
    if a s < b s then x w s ^ (b s - a s)
    else if b s < a s then (x w s)⁻¹ ^ (a s - b s)
    else 1
  let R : ℝ → ℝ := fun w => (l₂ / l₁) * ∏ s, factor s w
  have hR_eq : ∀ w ∈ I, R w = B w / A w := by
    intro w hw
    simp only [R, B, A]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    refine prod_congr rfl fun s _ => ?_
    have hxs : 0 < x w s := hxpos w hw s
    simp only [factor]
    split_ifs with hlt hgt
    · exact (pow_div_pow_of_lt hxs hlt.le).symm
    · exact (pow_div_pow_of_gt hxs hgt.le).symm
    · have heq : a s = b s := by omega
      rw [heq, div_self (pow_ne_zero _ hxs.ne')]
  -- Each factor satisfies `PosDeriv3 I` (and `PosDeriv3Strict I` whenever `a s ≠ b s`)
  have hfac_strict : ∀ s, a s ≠ b s → PosDeriv3Strict I (factor s) := by
    intro s hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hds : 0 < d s := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      have hα : 0 < d s / c s := div_pos hds (hc s)
      have hlin := PosDeriv3.linearPos (J := I) (d s / c s) (κ s / c s) hα fun w hw => by
        have : κ s / c s + d s / c s * w = (κ s + d s * w) / c s := by ring
        rw [this]; exact div_pos (hw s) (hc s)
      have hpow := PosDeriv3.pow_strict hlin (Nat.sub_pos_of_lt hlt)
      convert hpow using 1
      funext w; simp only [factor, hlt, ite_true, x]; congr 1; ring
    · have hds : 0 < -d s := by
        simp only [d]; linarith [show (b s : ℝ) < a s from Nat.cast_lt.mpr hgt]
      have hα : 0 < (-d s) / c s := div_pos hds (hc s)
      have hinv := PosDeriv3.invLinearNeg (J := I) ((-d s) / c s) (κ s / c s) hα fun w hw => by
        have : κ s / c s - -d s / c s * w = (κ s + d s * w) / c s := by ring
        rw [this]; exact div_pos (hw s) (hc s)
      have hpow := PosDeriv3.pow_strict hinv (Nat.sub_pos_of_lt hgt)
      have hnotlt : ¬ a s < b s := not_lt.mpr hgt.le
      convert hpow using 1
      funext w; simp only [factor, hnotlt, ite_false, hgt, ite_true, x]; congr 2; ring
  have hfac : ∀ s ∈ (univ : Finset S), PosDeriv3 I (factor s) := by
    intro s _
    by_cases hne : a s = b s
    · have hfeq : factor s = fun _ => 1 := by
        funext w; simp [factor, hne]
      rw [hfeq]; exact PosDeriv3.const 1 one_pos
    · exact PosDeriv3.of_strict (hfac_strict s hne)
  have hs₀_ex : ∃ s₀ : S, a s₀ ≠ b s₀ := by
    by_contra h; push Not at h; exact hab (funext h)
  obtain ⟨s₀, hs₀⟩ := hs₀_ex
  have hProd_strict : PosDeriv3Strict I (fun w => ∏ s, factor s w) :=
    PosDeriv3.finsetProd_strict univ factor hfac (mem_univ s₀) (hfac_strict s₀ hs₀)
  have hR_strict : PosDeriv3Strict I R :=
    PosDeriv3.mul_strict_right (PosDeriv3.const (l₂ / l₁) (div_pos hl₂ hl₁)) hProd_strict
  obtain ⟨R1, R2, R3, hRd1, hRd2, hRd3, hR0, hR1pos, hR2nn, hR3nn⟩ := hR_strict
  -- `I` is `OrdConnected`
  have hI_ord : I.OrdConnected := by
    refine ⟨fun u hu v hv w hw s => ?_⟩
    rcases le_total 0 (d s) with hds | hds
    · nlinarith [hu s, hw.1]
    · nlinarith [hv s, hw.2]
  -- `R` is strictly increasing on `I`
  have hR_strictMono : StrictMonoOn R I := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ I := hI_ord.out hu hv
    have hcont : ContinuousOn R (Icc u v) := fun w hw =>
      (hRd1 w (hsub hw)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope R R1 huv hcont
      (fun w hw => hRd1 w (hsub (Ioo_subset_Icc_self hw)))
    have hpos_d : 0 < R1 ξ := hR1pos ξ (hsub (Ioo_subset_Icc_self hξ))
    have hden : 0 < v - u := sub_pos.mpr huv
    rw [hslope] at hpos_d
    exact sub_pos.mp ((div_pos_iff_of_pos_right hden).mp hpos_d)
  -- `J` is `OrdConnected`
  have hJ_sub_I : J ⊆ I := fun _ hw => hw.1
  have hJ_ord : J.OrdConnected := by
    refine ⟨fun u hu v hv w hw => ?_⟩
    have hwI : w ∈ I := hI_ord.out hu.1 hv.1 hw
    have hw_pos : 0 < w := lt_of_lt_of_le hu.2.1 hw.1
    have hRv : R v < 1 := by
      rw [hR_eq v hv.1, div_lt_one (hApos v hv.1)]; exact hv.2.2
    have hRw : R w < 1 := by
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · exact hRv
      · exact (hR_strictMono hwI hv.1 hlt).trans hRv
    refine ⟨hwI, hw_pos, ?_⟩
    exact (div_lt_one (hApos w hwI)).mp (by rwa [← hR_eq w hwI])
  have hRlt_J : ∀ w ∈ J, R w < 1 := fun w hw => by
    rw [hR_eq w hw.1, div_lt_one (hApos w hw.1)]; exact hw.2.2
  have hwpos_J : ∀ w ∈ J, 0 < w := fun _ hw => hw.2.1
  -- Strict concavity of `T3(w) = -w * (R1 w / (1 - R w))`
  obtain ⟨T3', T3'', hdT3, hdT3', hT3''_neg⟩ :=
    neg_w_log_one_sub_derivs
      (fun w hw => hRd1 w (hJ_sub_I hw))
      (fun w hw => hRd2 w (hJ_sub_I hw))
      (fun w hw => hRd3 w (hJ_sub_I hw))
      hRlt_J
      (fun w hw => hR1pos w (hJ_sub_I hw))
      (fun w hw => hR2nn w (hJ_sub_I hw))
      (fun w hw => hR3nn w (hJ_sub_I hw))
      hwpos_J
  -- Define `Φ(w) = log (A w) + log (1 - R w) - log w` and `H(w)` on `J`
  let Φ : ℝ → ℝ := fun w => Real.log (A w) + Real.log (1 - R w) - Real.log w
  let T12 : ℝ → ℝ := fun w => (∑ s : S, (a s : ℝ) * d s * w / (κ s + d s * w)) - 1
  let T12' : ℝ → ℝ := fun w => ∑ s : S, (a s : ℝ) * d s * κ s / (κ s + d s * w) ^ 2
  let T12'' : ℝ → ℝ := fun w => ∑ s : S, -2 * (a s : ℝ) * d s ^ 2 * κ s / (κ s + d s * w) ^ 3
  let H : ℝ → ℝ := fun w => T12 w + -(w * (R1 w / (1 - R w)))
  let H' : ℝ → ℝ := fun w => T12' w + T3' w
  let H'' : ℝ → ℝ := fun w => T12'' w + T3'' w
  -- Derivative of `Φ` on `J` is `H w / w`
  have hdΦ : ∀ w ∈ J, HasDerivAt Φ (H w / w) w := by
    intro w hw
    have hwI : w ∈ I := hw.1
    have hd_logA : HasDerivAt (fun t => Real.log (A t))
        (∑ s : S, (a s : ℝ) * d s / (κ s + d s * w)) w := by
      have hterm : ∀ s : S, HasDerivAt (fun t => (a s : ℝ) * Real.log (x t s))
          ((a s : ℝ) * d s / (κ s + d s * w)) w := by
        intro s
        have hlin : HasDerivAt (fun t => x t s) (d s / c s) w := by
          have h := ((hasDerivAt_const w (κ s)).fun_add
            ((hasDerivAt_id' w).const_mul (d s))).div_const (c s)
          convert h using 1; ring
        have hlog := (hlin.log (hxpos w hwI s).ne').const_mul (a s : ℝ)
        convert hlog using 1
        have hcs : c s ≠ 0 := (hc s).ne'
        have hks : κ s + d s * w ≠ 0 := (hwI s).ne'
        simp only [x]; field_simp
      have hsum := (hasDerivAt_const w (Real.log l₁)).fun_add
        (HasDerivAt.fun_sum (u := (univ : Finset S)) fun s _ => hterm s)
      have hI_open : IsOpen I := by
        have : I = ⋂ s : S, {t : ℝ | 0 < κ s + d s * t} := by ext t; simp [I]
        rw [this]
        exact isOpen_iInter_of_finite fun s =>
          isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
      have hev : (fun t => Real.log (A t)) =ᶠ[nhds w]
          fun t => Real.log l₁ + ∑ s : S, (a s : ℝ) * Real.log (x t s) := by
        filter_upwards [hI_open.mem_nhds hwI] with t ht
        simp only [A]
        rw [Real.log_mul hl₁.ne' (prod_pos fun s _ => pow_pos (hxpos t ht s) (a s)).ne',
          Real.log_prod fun s _ => (pow_pos (hxpos t ht s) (a s)).ne']
        congr 1
        refine sum_congr rfl fun s _ => Real.log_pow _ _
      simpa using hsum.congr_of_eventuallyEq hev
    have hd_log1mR : HasDerivAt (fun t => Real.log (1 - R t)) (-(R1 w / (1 - R w))) w := by
      have hden : HasDerivAt (fun t => 1 - R t) (-R1 w) w := by
        have h := (hasDerivAt_const w (1 : ℝ)).fun_sub (hRd1 w hwI)
        convert h using 1; ring
      convert hden.log (sub_pos.mpr (hRlt_J w hw)).ne' using 1; ring
    have hd_logw : HasDerivAt Real.log w⁻¹ w := Real.hasDerivAt_log (hwpos_J w hw).ne'
    have hcomb := (hd_logA.fun_add hd_log1mR).fun_sub hd_logw
    convert hcomb using 1
    have hwne : w ≠ 0 := (hwpos_J w hw).ne'
    simp only [H, T12]
    rw [add_div, sub_div, Finset.sum_div]
    have hsum_eq : (∑ s : S, (a s : ℝ) * d s * w / (κ s + d s * w) / w) =
        ∑ s : S, (a s : ℝ) * d s / (κ s + d s * w) := by
      refine sum_congr rfl fun s _ => ?_
      have hks : κ s + d s * w ≠ 0 := (hwI s).ne'
      field_simp
    rw [hsum_eq]
    field_simp
    ring
  -- Derivatives of `T12` and `H`
  have hdT12 : ∀ w ∈ J, HasDerivAt T12 (T12' w) w := by
    intro w hw
    have hsum := HasDerivAt.fun_sum (u := (univ : Finset S)) fun s _ =>
      (linear_frac_concave (J := J) (a s) (d s) (κ s) (hκ s) (fun t ht => ht.1 s)).1 w hw
    have h := hsum.fun_sub (hasDerivAt_const w (1 : ℝ))
    simpa [T12, T12'] using h
  have hdT12' : ∀ w ∈ J, HasDerivAt T12' (T12'' w) w := by
    intro w hw
    exact HasDerivAt.fun_sum (u := (univ : Finset S)) fun s _ =>
      (linear_frac_concave (J := J) (a s) (d s) (κ s) (hκ s) (fun t ht => ht.1 s)).2.1 w hw
  have hT12''_le : ∀ w ∈ J, T12'' w ≤ 0 := fun w hw =>
    sum_nonpos fun s _ =>
      (linear_frac_concave (J := J) (a s) (d s) (κ s) (hκ s) (fun t ht => ht.1 s)).2.2 w hw
  have hdH : ∀ w ∈ J, HasDerivAt H (H' w) w := fun w hw => (hdT12 w hw).fun_add (hdT3 w hw)
  have hdH' : ∀ w ∈ J, HasDerivAt H' (H'' w) w := fun w hw => (hdT12' w hw).fun_add (hdT3' w hw)
  have hH''_neg : ∀ w ∈ J, H'' w < 0 := fun w hw =>
    add_lt_of_le_of_neg (hT12''_le w hw) (hT3''_neg w hw)
  -- Convert `G w = 0` to `Φ w = 0` for `w ∈ J`
  have hΦ_zero : ∀ w ∈ J, G w = 0 → Φ w = 0 := by
    intro w hw hGw
    have hAw : 0 < A w := hApos w hw.1
    have h1mR : 0 < 1 - R w := sub_pos.mpr (hRlt_J w hw)
    have hprod : A w * (1 - R w) = w := by
      rw [hR_eq w hw.1]
      have hAB : A w - B w = w := by simp only [G] at hGw; linarith
      field_simp [hAw.ne']; linarith
    simp only [Φ]
    rw [← Real.log_mul hAw.ne' h1mR.ne', hprod, sub_self]
  exact no_four_zeros_of_scaled_deriv_concave hJ_ord hwpos_J hdΦ hdH hdH' hH''_neg
    h₁ h₂ h₃ h₄ (hΦ_zero w₁ h₁ hz₁) (hΦ_zero w₂ h₂ hz₂) (hΦ_zero w₃ h₃ hz₃) (hΦ_zero w₄ h₄ hz₄)
    hlt₁ hlt₂ hlt₃

/-- **Feliu–Helmer Conjecture 4.1 (1D flux form):** for all `a, b : S → ℕ` and positive
`l₁, l₂, c, κ`, the 1D flux equation `G(w) = 0` has at most 3 roots in the admissible interval
`I = {w | ∀ s, 0 < κ s + (b s - a s) * w}`. -/
theorem flux_at_most_three_zeros
    (a b : S → ℕ) (l₁ l₂ : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (c κ : S → ℝ) (hc : ∀ s, 0 < c s) (hκ : ∀ s, 0 < κ s) :
    let d : S → ℝ := fun s => (b s : ℝ) - (a s : ℝ)
    let x : ℝ → S → ℝ := fun w s => (κ s + d s * w) / c s
    let G : ℝ → ℝ := fun w => l₁ * (∏ s, x w s ^ a s) - l₂ * (∏ s, x w s ^ b s) - w
    let I : Set ℝ := {w | ∀ s, 0 < κ s + d s * w}
    ∀ w₁ w₂ w₃ w₄, w₁ ∈ I → w₂ ∈ I → w₃ ∈ I → w₄ ∈ I →
      G w₁ = 0 → G w₂ = 0 → G w₃ = 0 → G w₄ = 0 →
      w₁ < w₂ → w₂ < w₃ → w₃ < w₄ → False := by
  intro d x G I w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ hz₁ hz₂ hz₃ hz₄ hlt₁ hlt₂ hlt₃
  by_cases hab : a = b
  · subst hab
    have hd0 : ∀ s, d s = 0 := fun s => sub_self _
    have hx_eq : ∀ w s, x w s = κ s / c s := fun w s => by simp [x, hd0 s]
    have hG1 : G w₁ = l₁ * (∏ s, (κ s / c s) ^ a s) - l₂ * (∏ s, (κ s / c s) ^ a s) - w₁ := by
      simp [G, hx_eq]
    have hG2 : G w₂ = l₁ * (∏ s, (κ s / c s) ^ a s) - l₂ * (∏ s, (κ s / c s) ^ a s) - w₂ := by
      simp [G, hx_eq]
    linarith
  · let A : ℝ → ℝ := fun w => l₁ * ∏ s, x w s ^ a s
    let B : ℝ → ℝ := fun w => l₂ * ∏ s, x w s ^ b s
    have h0I : (0 : ℝ) ∈ I := fun s => by simp [hκ s]
    have hxpos : ∀ w ∈ I, ∀ s, 0 < x w s := fun w hw s => div_pos (hw s) (hc s)
    have hApos : ∀ w ∈ I, 0 < A w := fun w hw =>
      mul_pos hl₁ (prod_pos fun s _ => pow_pos (hxpos w hw s) (a s))
    have hBA_strictMono : ∀ {u v : ℝ}, u ∈ I → v ∈ I → u < v → B u / A u < B v / A v := by
      intro u v hu hv huv
      simp only [A, B]
      rw [mul_div_mul_comm, mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
      refine mul_lt_mul_of_pos_left ?_ (div_pos hl₂ hl₁)
      have hs₀_ex : ∃ s₀ : S, a s₀ ≠ b s₀ := by
        by_contra h; push Not at h; exact hab (funext h)
      obtain ⟨s₀, hs₀⟩ := hs₀_ex
      have hterm_le : ∀ s : S, x u s ^ b s / x u s ^ a s ≤ x v s ^ b s / x v s ^ a s := by
        intro s
        have hxu := hxpos u hu s; have hxv := hxpos v hv s
        rcases lt_trichotomy (a s) (b s) with hlt | heq | hgt
        · rw [pow_div_pow_of_lt hxu hlt.le, pow_div_pow_of_lt hxv hlt.le]
          have hds : 0 < d s := sub_pos.mpr (Nat.cast_lt.mpr hlt)
          have hxlt : x u s < x v s := div_lt_div_of_pos_right (by nlinarith) (hc s)
          exact (pow_lt_pow_left₀ hxlt hxu.le (Nat.sub_pos_of_lt hlt).ne').le
        · rw [heq, div_self (pow_ne_zero _ hxu.ne'), div_self (pow_ne_zero _ hxv.ne')]
        · have hds : d s < 0 := sub_neg.mpr (Nat.cast_lt.mpr hgt)
          have hxlt : x v s < x u s := div_lt_div_of_pos_right (by nlinarith) (hc s)
          rw [pow_div_pow_of_gt hxu hgt.le, pow_div_pow_of_gt hxv hgt.le, inv_pow, inv_pow]
          exact ((inv_lt_inv₀ (pow_pos hxu _) (pow_pos hxv _)).mpr
            (pow_lt_pow_left₀ hxlt hxv.le (Nat.sub_pos_of_lt hgt).ne')).le
      have hterm_lt : x u s₀ ^ b s₀ / x u s₀ ^ a s₀ < x v s₀ ^ b s₀ / x v s₀ ^ a s₀ := by
        have hxu := hxpos u hu s₀; have hxv := hxpos v hv s₀
        rcases lt_or_gt_of_ne hs₀ with hlt | hgt
        · rw [pow_div_pow_of_lt hxu hlt.le, pow_div_pow_of_lt hxv hlt.le]
          have hds : 0 < d s₀ := sub_pos.mpr (Nat.cast_lt.mpr hlt)
          have hxlt : x u s₀ < x v s₀ := div_lt_div_of_pos_right (by nlinarith) (hc s₀)
          exact pow_lt_pow_left₀ hxlt hxu.le (Nat.sub_pos_of_lt hlt).ne'
        · have hds : d s₀ < 0 := sub_neg.mpr (Nat.cast_lt.mpr hgt)
          have hxlt : x v s₀ < x u s₀ := div_lt_div_of_pos_right (by nlinarith) (hc s₀)
          rw [pow_div_pow_of_gt hxu hgt.le, pow_div_pow_of_gt hxv hgt.le, inv_pow, inv_pow]
          exact (inv_lt_inv₀ (pow_pos hxu _) (pow_pos hxv _)).mpr
            (pow_lt_pow_left₀ hxlt hxv.le (Nat.sub_pos_of_lt hgt).ne')
      -- Split off `s₀` to avoid `Finset.prod_lt_prod_of_nonempty` signature issues
      rw [← mul_prod_erase univ (fun s => x u s ^ b s / x u s ^ a s) (mem_univ s₀),
        ← mul_prod_erase univ (fun s => x v s ^ b s / x v s ^ a s) (mem_univ s₀)]
      have hrest_pos : 0 < ∏ s ∈ univ.erase s₀, (x u s ^ b s / x u s ^ a s) :=
        prod_pos fun s _ => div_pos (pow_pos (hxpos u hu s) _) (pow_pos (hxpos u hu s) _)
      have hrest_le : ∏ s ∈ univ.erase s₀, (x u s ^ b s / x u s ^ a s) ≤
          ∏ s ∈ univ.erase s₀, (x v s ^ b s / x v s ^ a s) := by
        induction (univ.erase s₀) using Finset.induction_on with
        | empty => simp
        | @insert s t hs ih =>
          rw [prod_insert hs, prod_insert hs]
          have h1 : 0 ≤ x u s ^ b s / x u s ^ a s :=
            (div_pos (pow_pos (hxpos u hu s) _) (pow_pos (hxpos u hu s) _)).le
          have h2 : 0 ≤ ∏ j ∈ t, (x u j ^ b j / x u j ^ a j) :=
            prod_nonneg fun j _ => (div_pos (pow_pos (hxpos u hu j) _) (pow_pos (hxpos u hu j) _)).le
          exact mul_le_mul (hterm_le s) ih h2 (h1.trans (hterm_le s))
      have hv_pos : 0 < x v s₀ ^ b s₀ / x v s₀ ^ a s₀ :=
        div_pos (pow_pos (hxpos v hv s₀) _) (pow_pos (hxpos v hv s₀) _)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hterm_lt hrest_pos)
        (mul_le_mul_of_nonneg_left hrest_le hv_pos.le)
    -- Case split on `B 0` vs `A 0`
    rcases lt_trichotomy (B 0) (A 0) with hBA0 | hBA0 | hBA0
    · have hmemJ : ∀ w ∈ I, G w = 0 → w ∈ {w ∈ I | 0 < w ∧ B w < A w} := by
        intro w hw hGw
        have hABw : A w - B w = w := by simp only [G] at hGw; linarith
        have hw_pos : 0 < w := by
          by_contra hle; push Not at hle
          have hlt1 : B w / A w < 1 := by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact (div_lt_one (hApos 0 h0I)).mpr hBA0
            · exact (hBA_strictMono hw h0I hlt).trans ((div_lt_one (hApos 0 h0I)).mpr hBA0)
          have hBwlt : B w < A w := (div_lt_one (hApos w hw)).mp hlt1
          linarith
        exact ⟨hw, hw_pos, by linarith⟩
      exact flux_at_most_three_on_pos_branch a b hab l₁ l₂ hl₁ hl₂ c κ hc hκ
        w₁ w₂ w₃ w₄ (hmemJ w₁ h₁ hz₁) (hmemJ w₂ h₂ hz₂) (hmemJ w₃ h₃ hz₃) (hmemJ w₄ h₄ hz₄)
        hz₁ hz₂ hz₃ hz₄ hlt₁ hlt₂ hlt₃
    · have huniq : ∀ w ∈ I, G w = 0 → w = 0 := by
        intro w hw hGw
        have hABw : A w - B w = w := by simp only [G] at hGw; linarith
        rcases lt_trichotomy w 0 with hlt | rfl | hgt
        · have h1 : B w / A w < 1 := by
            have := hBA_strictMono hw h0I hlt
            rwa [hBA0, div_self (hApos 0 h0I).ne'] at this
          have hBwlt : B w < A w := (div_lt_one (hApos w hw)).mp h1
          linarith
        · rfl
        · have h1 : 1 < B w / A w := by
            have := hBA_strictMono h0I hw hgt
            rwa [hBA0, div_self (hApos 0 h0I).ne'] at this
          have hAwlt : A w < B w := (one_lt_div (hApos w hw)).mp h1
          linarith
      have h10 := huniq w₁ h₁ hz₁
      have h20 := huniq w₂ h₂ hz₂
      linarith
    · have hswap_mem : ∀ w ∈ I, G w = 0 →
          -w ∈ {u | (∀ s, 0 < κ s + ((a s : ℝ) - b s) * u) ∧
            0 < u ∧ l₁ * (∏ s, ((κ s + ((a s : ℝ) - b s) * u) / c s) ^ a s) <
              l₂ * (∏ s, ((κ s + ((a s : ℝ) - b s) * u) / c s) ^ b s)} := by
        intro w hw hGw
        have hABw : A w - B w = w := by simp only [G] at hGw; linarith
        have hw_neg : w < 0 := by
          by_contra hge; push Not at hge
          have hgt1 : 1 < B w / A w := by
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact (one_lt_div (hApos 0 h0I)).mpr hBA0
            · exact ((one_lt_div (hApos 0 h0I)).mpr hBA0).trans (hBA_strictMono h0I hw hgt)
          have hAwlt : A w < B w := (one_lt_div (hApos w hw)).mp hgt1
          linarith
        have hlin_eq : ∀ s, κ s + ((a s : ℝ) - b s) * (-w) = κ s + d s * w := fun s => by
          simp only [d]; ring
        refine ⟨fun s => by rw [hlin_eq s]; exact hw s, neg_pos.mpr hw_neg, ?_⟩
        have hAeq : l₁ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ a s) = A w := by
          simp only [A, x]; congr 1; exact prod_congr rfl fun s _ => by rw [hlin_eq s]
        have hBeq : l₂ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ b s) = B w := by
          simp only [B, x]; congr 1; exact prod_congr rfl fun s _ => by rw [hlin_eq s]
        rw [hAeq, hBeq]; linarith
      have hswap_z : ∀ w, G w = 0 →
          l₂ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ b s) -
            l₁ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ a s) - (-w) = 0 := by
        intro w hGw
        have hlin_eq : ∀ s, κ s + ((a s : ℝ) - b s) * (-w) = κ s + d s * w := fun s => by
          simp only [d]; ring
        have hAeq : l₁ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ a s) =
            l₁ * (∏ s, x w s ^ a s) := by
          congr 1; exact prod_congr rfl fun s _ => by simp only [x, hlin_eq s]
        have hBeq : l₂ * (∏ s, ((κ s + ((a s : ℝ) - b s) * (-w)) / c s) ^ b s) =
            l₂ * (∏ s, x w s ^ b s) := by
          congr 1; exact prod_congr rfl fun s _ => by simp only [x, hlin_eq s]
        rw [hAeq, hBeq]
        simp only [G] at hGw; linarith
      exact flux_at_most_three_on_pos_branch b a (Ne.symm hab) l₂ l₁ hl₂ hl₁ c κ hc hκ
        (-w₄) (-w₃) (-w₂) (-w₁)
        (hswap_mem w₄ h₄ hz₄) (hswap_mem w₃ h₃ hz₃) (hswap_mem w₂ h₂ hz₂) (hswap_mem w₁ h₁ hz₁)
        (hswap_z w₄ hz₄) (hswap_z w₃ hz₃) (hswap_z w₂ hz₂) (hswap_z w₁ hz₁)
        (neg_lt_neg hlt₃) (neg_lt_neg hlt₂) (neg_lt_neg hlt₁)

end Core

/-! ## Section 5: Main theorems (Feliu–Helmer system (31) and CRNT `revPair.fullyOpen`) -/

section Main

variable {S : Type*} [DecidableEq S] [Fintype S]

/-- **Feliu–Helmer Conjecture 4.1 (equations form):** the steady-state equations (31) of
Feliu–Helmer (arXiv:1807.02991) have no four pairwise distinct positive solutions. -/
theorem feliuHelmer_no_four_positive_solutions
    (a b : S → ℕ) (l₁ l₂ : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (c κ : S → ℝ) (hc : ∀ s, 0 < c s) (hκ : ∀ s, 0 < κ s)
    (X : Fin 4 → S → ℝ)
    (hpos : ∀ i s, 0 < X i s)
    (hinj : Function.Injective X)
    (hsol : ∀ i s,
      ((b s : ℝ) - a s) * l₁ * (∏ j, X i j ^ a j) -
        ((b s : ℝ) - a s) * l₂ * (∏ j, X i j ^ b j) - c s * X i s + κ s = 0) :
    False := by
  let d : S → ℝ := fun s => (b s : ℝ) - a s
  let w : Fin 4 → ℝ := fun i => l₁ * (∏ j, X i j ^ a j) - l₂ * (∏ j, X i j ^ b j)
  have hX_eq : ∀ i s, X i s = (κ s + d s * w i) / c s := by
    intro i s
    have hs := hsol i s
    have hcs : c s ≠ 0 := (hc s).ne'
    have hmul : c s * X i s = κ s + d s * w i := by
      simp only [d, w]; linarith
    exact (eq_div_iff hcs).mpr (by linarith)
  have hw_inj : Function.Injective w := by
    intro i j hij
    apply hinj
    funext s
    rw [hX_eq i s, hX_eq j s, hij]
  have hwI : ∀ i s, 0 < κ s + d s * w i := by
    intro i s
    have := mul_pos (hc s) (hpos i s)
    have hX := hX_eq i s
    have hcs : c s ≠ 0 := (hc s).ne'
    have hmul : c s * X i s = κ s + d s * w i := by rw [hX]; field_simp
    linarith
  have hwG : ∀ i,
      l₁ * (∏ s, ((κ s + d s * w i) / c s) ^ a s) -
        l₂ * (∏ s, ((κ s + d s * w i) / c s) ^ b s) - w i = 0 := by
    intro i
    simp only [w]
    have h1 : (∏ s, ((κ s + d s * w i) / c s) ^ a s) = ∏ s, X i s ^ a s :=
      prod_congr rfl fun s _ => by rw [← hX_eq i s]
    have h2 : (∏ s, ((κ s + d s * w i) / c s) ^ b s) = ∏ s, X i s ^ b s :=
      prod_congr rfl fun s _ => by rw [← hX_eq i s]
    rw [h1, h2]; ring
  let vals : Finset ℝ := Finset.image w Finset.univ
  have hcard : vals.card = 4 := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin 4 ≃o vals := vals.orderIsoOfFin hcard
  have hmem : ∀ k : Fin 4, (e k : ℝ) ∈ vals := fun k => (e k).2
  have hlt01 : (e 0 : ℝ) < (e 1 : ℝ) := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hlt12 : (e 1 : ℝ) < (e 2 : ℝ) := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hlt23 : (e 2 : ℝ) < (e 3 : ℝ) := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hfrom : ∀ k : Fin 4, (∀ s, 0 < κ s + d s * (e k : ℝ)) ∧
      l₁ * (∏ s, ((κ s + d s * (e k : ℝ)) / c s) ^ a s) -
        l₂ * (∏ s, ((κ s + d s * (e k : ℝ)) / c s) ^ b s) - (e k : ℝ) = 0 := by
    intro k
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem k)
    rw [← hi]
    exact ⟨hwI i, hwG i⟩
  exact flux_at_most_three_zeros a b l₁ l₂ hl₁ hl₂ c κ hc hκ
    (e 0) (e 1) (e 2) (e 3)
    (hfrom 0).1 (hfrom 1).1 (hfrom 2).1 (hfrom 3).1
    (hfrom 0).2 (hfrom 1).2 (hfrom 2).2 (hfrom 3).2
    hlt01 hlt12 hlt23

/-- **Feliu–Helmer Conjecture 4.1 (CRNT network form):** for any finite species type `S`,
any complexes `a, b : Complex S`, and any positive rate constants `κ`, the fully open network
`(revPair a b).fullyOpen` has no four pairwise distinct positive steady states. -/
theorem revPair_fullyOpen_no_four_positiveSteadyStates
    {S : Type} [DecidableEq S] [Fintype S]
    (a b : Complex S) (κ : (revPair a b).fullyOpen.RateConstants)
    (X : Fin 4 → Concentration S)
    (hpos : ∀ i, (X i).Positive)
    (hinj : Function.Injective X)
    (hss : ∀ i, (revPair a b).fullyOpen.IsMassActionSteadyState κ (X i)) :
    False := by
  refine feliuHelmer_no_four_positive_solutions a b
    (κ.k (Sum.inl 0)) (κ.k (Sum.inl 1)) (κ.positive (Sum.inl 0)) (κ.positive (Sum.inl 1))
    (fun s => κ.k (Sum.inr (Sum.inr s))) (fun s => κ.k (Sum.inr (Sum.inl s)))
    (fun s => κ.positive (Sum.inr (Sum.inr s))) (fun s => κ.positive (Sum.inr (Sum.inl s)))
    X hpos hinj fun i s => ?_
  have hf := hss i s
  rw [revPair_fullyOpen_field] at hf
  simp only [Complex.massActionMonomial] at hf
  linarith

/-- **Feliu–Helmer Conjecture 4.1 (cardinality form):** the set of positive steady states of
`(revPair a b).fullyOpen` is finite of cardinality at most `3`. -/
theorem revPair_fullyOpen_positiveSteadyStates_ncard_le_three
    {S : Type} [DecidableEq S] [Fintype S]
    (a b : Complex S) (κ : (revPair a b).fullyOpen.RateConstants) :
    let P := {x : Concentration S | x.Positive ∧ (revPair a b).fullyOpen.IsMassActionSteadyState κ x}
    P.Finite ∧ P.ncard ≤ 3 := by
  intro P
  by_contra h
  have hnot : ¬ (P.Finite ∧ P.ncard ≤ 3) := h
  have hex : ∃ f : Fin 4 → Concentration S, Function.Injective f ∧ ∀ i, f i ∈ P := by
    by_cases hfin : P.Finite
    · have hgt : 3 < P.ncard := by
        by_contra hle; exact hnot ⟨hfin, not_lt.mp hle⟩
      have hcard : 4 ≤ hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card P hfin]; omega
      obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
      let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
      refine ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij), fun i => ?_⟩
      exact (hfin.mem_toFinset).mp (hs (e i).2)
    · have hinf : P.Infinite := hfin
      obtain ⟨s, hs, hscard⟩ := hinf.exists_subset_card_eq 4
      let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
      refine ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij), fun i => ?_⟩
      exact hs (e i).2
  obtain ⟨X, hinj, hmem⟩ := hex
  exact revPair_fullyOpen_no_four_positiveSteadyStates a b κ X
    (fun i => (hmem i).1) hinj (fun i => (hmem i).2)

end Main

end FeliuHelmer
end Network
end CRNT
