import CRNT.Oscillation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Unconditional planar annular Poincaré–Bendixson, minimal-set classification, and gradient exclusion

This module advances leaf **D18** (periodic orbits and planar minimal-set classification) with
completely unconditional theorems that do not require `PoincareBendixsonKernelBundle`:

1. **Unconditional fixed point & monotone orbit convergence on compact intervals**
   (`exists_fixedPoint_of_continuousOn_Icc`, `monotone_Icc_orbit_converges_to_fixedPoint`):
   any continuous self-map `P` of `[a, b]` has a fixed point; if `P` is monotone on `[a, b]` (as
   forced by uniqueness of planar ODE solutions on a transversal section), every iterate sequence
   `n ↦ P^[n] r₀` converges to a fixed point `r* ∈ [a, b]`.
2. **Unconditional minimal-set classification for monotone interval return maps**
   (`minimal_invariant_eq_singleton_of_monotone_Icc`): every nonempty closed `P`-invariant
   **minimal** subset `M ⊆ [a, b]` of a continuous monotone self-map `P : [a, b] → [a, b]` is a
   singleton fixed point `{r*}` (corresponding to a single periodic orbit of the planar flow).
3. **Unconditional annular Poincaré–Bendixson periodic-orbit existence and convergence**
   (`AnnularReturnFlow.exists_periodicTrajectory`,
   `AnnularReturnFlow.monotone_section_orbit_converges_to_periodic`): any flow semigroup with a
   continuous return map `P : [a, b] → [a, b]` on an equilibrium-free transversal section admits a
   genuine nonconstant `CRNT.PeriodicTrajectory`; when `P` is monotone, every section orbit
   converges to a periodic orbit.
4. **Unconditional Lyapunov and gradient non-oscillation criteria**
   (`lyapunov_deriv_eq_zero_along_periodic`, `no_periodicTrajectory_of_strictLyapunov`,
   `no_periodicTrajectory_of_gradient`): no vector field admitting a strict Lyapunov descent along
   non-equilibrium orbits — and in particular no gradient vector field `f = -∇V` on an inner
   product space — can admit a nonconstant `PeriodicTrajectory`.
5. **Concrete non-vacuous annular trapping region & monotone return-map example**
   (`AnnularLimitCycleExample`): the planar nonlinear oscillator
   `x' = (1 - (x² + y²)) x - y`, `y' = x + (1 - (x² + y²)) y` on the annulus `1/2 ≤ r ≤ 2`,
   with its explicit closed-form continuous monotone return map and unique limit cycle at `r = 1`.
-/

open Filter Set Topology

namespace CRNT.Oscillation

/-! ## Part 1: Fixed points, monotone convergence, and minimal sets on compact intervals -/

/-- **1D Brouwer / IVT fixed-point theorem on a compact interval `[a, b]`.**
Every continuous map `P : ℝ → ℝ` mapping `[a, b]` (`a ≤ b`) into `[a, b]` has a fixed point
`r* ∈ [a, b]`. -/
theorem exists_fixedPoint_of_continuousOn_Icc {P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn P (Set.Icc a b)) (hmaps : Set.MapsTo P (Set.Icc a b) (Set.Icc a b)) :
    ∃ r ∈ Set.Icc a b, P r = r := by
  let g : ℝ → ℝ := fun r => P r - r
  have hg_cont : ContinuousOn g (Set.Icc a b) := hcont.sub continuousOn_id
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hga : 0 ≤ g a := by
    have := (hmaps ha_mem).1
    dsimp [g]; linarith
  have hgb : g b ≤ 0 := by
    have := (hmaps hb_mem).2
    dsimp [g]; linarith
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hab hg_cont ⟨hgb, hga⟩
  exact ⟨r, hr, by dsimp [g] at hgr; linarith⟩

/-- Iterates of a self-map of `[a, b]` remain in `[a, b]`. -/
private theorem iterate_mem_Icc {P : ℝ → ℝ} {a b : ℝ}
    (hmaps : Set.MapsTo P (Set.Icc a b) (Set.Icc a b)) {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc a b) :
    ∀ n : ℕ, P^[n] r₀ ∈ Set.Icc a b
  | 0 => hr₀
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hmaps (iterate_mem_Icc hmaps hr₀ n)

/-- **Unconditional monotone orbit convergence on `[a, b]`.**
If `P : ℝ → ℝ` is continuous and monotone on `[a, b]` and maps `[a, b]` into `[a, b]`, then for
every `r₀ ∈ [a, b]` the iterate sequence `n ↦ P^[n] r₀` converges to a fixed point `r* ∈ [a, b]`
of `P`. -/
theorem monotone_Icc_orbit_converges_to_fixedPoint {P : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn P (Set.Icc a b))
    (hmono : MonotoneOn P (Set.Icc a b))
    (hmaps : Set.MapsTo P (Set.Icc a b) (Set.Icc a b))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc a b) :
    ∃ r ∈ Set.Icc a b, P r = r ∧ Tendsto (fun n : ℕ => P^[n] r₀) atTop (𝓝 r) := by
  have hmem : ∀ n : ℕ, P^[n] r₀ ∈ Set.Icc a b := iterate_mem_Icc hmaps hr₀
  rcases le_total r₀ (P r₀) with hinc | hdec
  · -- Nondecreasing orbit bounded above by `b`
    have hstep : ∀ n : ℕ, P^[n] r₀ ≤ P^[n + 1] r₀ := by
      intro n
      induction n with
      | zero => simpa using hinc
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hmono (hmem k) (hmem (k + 1)) ih
    have hmono_seq : Monotone (fun n : ℕ => P^[n] r₀) := monotone_nat_of_le_succ hstep
    have hbdd : BddAbove (Set.range fun n : ℕ => P^[n] r₀) :=
      ⟨b, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
    let r : ℝ := ⨆ n : ℕ, P^[n] r₀
    have hlim : Tendsto (fun n : ℕ => P^[n] r₀) atTop (𝓝 r) :=
      tendsto_atTop_ciSup hmono_seq hbdd
    have hr_mem : r ∈ Set.Icc a b :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hmem)
    have hlim_succ : Tendsto (fun n : ℕ => P (P^[n] r₀)) atTop (𝓝 (P r)) := by
      have hwithin : Tendsto (fun n : ℕ => P^[n] r₀) atTop (𝓝[Set.Icc a b] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hmem)
      exact (hcont r hr_mem).tendsto.comp hwithin
    have hlim_shift : Tendsto (fun n : ℕ => P (P^[n] r₀)) atTop (𝓝 r) := by
      have h1 : Tendsto (fun n : ℕ => P^[n + 1] r₀) atTop (𝓝 r) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.iterate_succ_apply'] using h1
    exact ⟨r, hr_mem, tendsto_nhds_unique hlim_succ hlim_shift, hlim⟩
  · -- Nonincreasing orbit bounded below by `a`
    have hstep : ∀ n : ℕ, P^[n + 1] r₀ ≤ P^[n] r₀ := by
      intro n
      induction n with
      | zero => simpa using hdec
      | succ k ih =>
        calc P^[k + 2] r₀ = P (P^[k + 1] r₀) := Function.iterate_succ_apply' P (k + 1) r₀
          _ ≤ P (P^[k] r₀) := hmono (hmem (k + 1)) (hmem k) ih
          _ = P^[k + 1] r₀ := (Function.iterate_succ_apply' P k r₀).symm
    have hanti_seq : Antitone (fun n : ℕ => P^[n] r₀) := antitone_nat_of_succ_le hstep
    have hbdd : BddBelow (Set.range fun n : ℕ => P^[n] r₀) :=
      ⟨a, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
    let r : ℝ := ⨅ n : ℕ, P^[n] r₀
    have hlim : Tendsto (fun n : ℕ => P^[n] r₀) atTop (𝓝 r) :=
      tendsto_atTop_ciInf hanti_seq hbdd
    have hr_mem : r ∈ Set.Icc a b :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hmem)
    have hlim_succ : Tendsto (fun n : ℕ => P (P^[n] r₀)) atTop (𝓝 (P r)) := by
      have hwithin : Tendsto (fun n : ℕ => P^[n] r₀) atTop (𝓝[Set.Icc a b] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hmem)
      exact (hcont r hr_mem).tendsto.comp hwithin
    have hlim_shift : Tendsto (fun n : ℕ => P (P^[n] r₀)) atTop (𝓝 r) := by
      have h1 : Tendsto (fun n : ℕ => P^[n + 1] r₀) atTop (𝓝 r) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.iterate_succ_apply'] using h1
    exact ⟨r, hr_mem, tendsto_nhds_unique hlim_succ hlim_shift, hlim⟩

/-- **Unconditional minimal-set classification for monotone interval return maps.**
For any continuous monotone self-map `P : [a, b] → [a, b]`, every nonempty closed `P`-invariant
minimal subset `M ⊆ [a, b]` is a **singleton fixed point** `{r*}` with `P r* = r*` (no
non-periodic minimal invariant set can exist). -/
theorem minimal_invariant_eq_singleton_of_monotone_Icc {P : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn P (Set.Icc a b))
    (hmono : MonotoneOn P (Set.Icc a b))
    (hmaps : Set.MapsTo P (Set.Icc a b) (Set.Icc a b))
    {M : Set ℝ} (hM_sub : M ⊆ Set.Icc a b)
    (hM_min : Minimal (fun C : Set ℝ => C.Nonempty ∧ IsClosed C ∧ Set.MapsTo P C C) M) :
    ∃ r ∈ Set.Icc a b, P r = r ∧ M = {r} := by
  obtain ⟨r₀, hr₀M⟩ := hM_min.1.1
  obtain ⟨r, hrIcc, hPr, hlim⟩ :=
    monotone_Icc_orbit_converges_to_fixedPoint hcont hmono hmaps (hM_sub hr₀M)
  have horb_M : ∀ n : ℕ, P^[n] r₀ ∈ M := by
    intro n
    induction n with
    | zero => exact hr₀M
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hM_min.1.2.2 ih
  have hrM : r ∈ M := hM_min.1.2.1.mem_of_tendsto hlim (Eventually.of_forall horb_M)
  have hsing_prop : ({r} : Set ℝ).Nonempty ∧ IsClosed ({r} : Set ℝ) ∧
      Set.MapsTo P ({r} : Set ℝ) ({r} : Set ℝ) :=
    ⟨Set.singleton_nonempty r, isClosed_singleton, fun x hx => by
      rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hPr]⟩
  have hsub_sing : M ⊆ {r} := hM_min.2 hsing_prop (Set.singleton_subset_iff.mpr hrM)
  exact ⟨r, hrIcc, hPr, Set.Subset.antisymm hsub_sing (Set.singleton_subset_iff.mpr hrM)⟩

/-! ## Part 2: Unconditional annular Poincaré–Bendixson periodic-orbit existence -/

/-- A flow semigroup on a Banach space `E` equipped with a continuous Poincaré first-return map
`P : [a, b] → [a, b]` on an equilibrium-free transversal section `r ↦ sectionPt r`. -/
structure AnnularReturnFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : E → E
  flow : E → ℝ → E
  a : ℝ
  b : ℝ
  hab : a ≤ b
  sectionPt : ℝ → E
  returnMap : ℝ → ℝ
  returnTime : ℝ → ℝ
  returnMap_cont : ContinuousOn returnMap (Set.Icc a b)
  returnMap_mapsTo : Set.MapsTo returnMap (Set.Icc a b) (Set.Icc a b)
  returnTime_pos : ∀ r ∈ Set.Icc a b, 0 < returnTime r
  flow_zero : ∀ x : E, flow x 0 = x
  flow_solution : ∀ x : E, ∀ t : ℝ, HasDerivAt (flow x) (field (flow x t)) t
  flow_semigroup : ∀ x : E, ∀ s t : ℝ, flow x (s + t) = flow (flow x s) t
  realizes : ∀ r ∈ Set.Icc a b, flow (sectionPt r) (returnTime r) = sectionPt (returnMap r)
  field_ne_zero : ∀ r ∈ Set.Icc a b, field (sectionPt r) ≠ 0

namespace AnnularReturnFlow

/-- Turn a fixed point `r ∈ [a, b]` of `F.returnMap` into a genuine nonconstant
`PeriodicTrajectory` of `F.field`. -/
noncomputable def periodicTrajectoryOfFixedPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AnnularReturnFlow E) {r : ℝ} (hr : r ∈ Set.Icc F.a F.b)
    (hfix : F.returnMap r = r) : PeriodicTrajectory F.field where
  orbit := F.flow (F.sectionPt r)
  period := F.returnTime r
  period_pos := F.returnTime_pos r hr
  solution := F.flow_solution (F.sectionPt r)
  periodic := fun t => by
    have hclose : F.flow (F.sectionPt r) (F.returnTime r) = F.sectionPt r := by
      rw [F.realizes r hr, hfix]
    calc F.flow (F.sectionPt r) (t + F.returnTime r)
        = F.flow (F.sectionPt r) (F.returnTime r + t) := by rw [add_comm]
      _ = F.flow (F.flow (F.sectionPt r) (F.returnTime r)) t := F.flow_semigroup _ _ _
      _ = F.flow (F.sectionPt r) t := by rw [hclose]
  nonconstant := by
    by_contra hcon
    push Not at hcon
    have hconst : F.flow (F.sectionPt r) = fun _ => F.flow (F.sectionPt r) 0 := funext hcon
    have hd1 := F.flow_solution (F.sectionPt r) 0
    have hd0 : HasDerivAt (F.flow (F.sectionPt r)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have h0 : F.field (F.flow (F.sectionPt r) 0) = 0 := hd1.unique hd0
    rw [F.flow_zero] at h0
    exact F.field_ne_zero r hr h0

/-- **Unconditional annular Poincaré–Bendixson periodic-orbit existence.**
Any flow with a continuous return map `P : [a, b] → [a, b]` on an equilibrium-free transversal
section admits a genuine nonconstant `PeriodicTrajectory`, without `PoincareBendixsonKernelBundle`. -/
theorem exists_periodicTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AnnularReturnFlow E) :
    Nonempty (PeriodicTrajectory F.field) := by
  obtain ⟨r, hr, hfix⟩ :=
    exists_fixedPoint_of_continuousOn_Icc F.hab F.returnMap_cont F.returnMap_mapsTo
  exact ⟨F.periodicTrajectoryOfFixedPoint hr hfix⟩

/-- **Unconditional monotone-section convergence to a periodic orbit.**
When `F.returnMap` is monotone on `[a, b]`, every section seed `r₀ ∈ [a, b]` converges under
iterated returns to a fixed point `r* ∈ [a, b]` generating a genuine nonconstant
`PeriodicTrajectory`. -/
theorem monotone_section_orbit_converges_to_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AnnularReturnFlow E)
    (hmono : MonotoneOn F.returnMap (Set.Icc F.a F.b))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc F.a F.b) :
    ∃ (r : ℝ) (_ : PeriodicTrajectory F.field),
      r ∈ Set.Icc F.a F.b ∧ F.returnMap r = r ∧
      Tendsto (fun n : ℕ => F.returnMap^[n] r₀) atTop (𝓝 r) := by
  obtain ⟨r, hr, hfix, hlim⟩ :=
    monotone_Icc_orbit_converges_to_fixedPoint F.returnMap_cont hmono F.returnMap_mapsTo hr₀
  exact ⟨r, F.periodicTrajectoryOfFixedPoint hr hfix, hr, hfix, hlim⟩

end AnnularReturnFlow

/-! ## Part 3: Unconditional Lyapunov and gradient non-oscillation theorems -/

/-- Along any periodic trajectory, a nonincreasing Lyapunov function must be constant and have
zero time derivative everywhere. -/
theorem lyapunov_deriv_eq_zero_along_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {field : E → E} (P : PeriodicTrajectory field)
    {V : E → ℝ} {d : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s => V (P.orbit s)) (d t) t)
    (hnonpos : ∀ t : ℝ, d t ≤ 0) :
    ∀ t : ℝ, d t = 0 := by
  have hanti : Antitone (fun s => V (P.orbit s)) :=
    antitone_of_deriv_nonpos (fun s => (hderiv s).differentiableAt)
      (fun s => by rw [(hderiv s).deriv]; exact hnonpos s)
  have hconst_on : ∀ t : ℝ, V (P.orbit t) = V (P.orbit 0) := by
    intro t
    have hper : V (P.orbit (t + P.period)) = V (P.orbit t) := by rw [P.periodic t]
    -- Show `V (P.orbit s) = V (P.orbit t)` for all `s ∈ [t, t + P.period]`
    have hconst_seg : ∀ u v : ℝ, u ≤ v → v ≤ u + P.period → V (P.orbit v) = V (P.orbit u) := by
      intro u v huv hv
      have h1 : V (P.orbit v) ≤ V (P.orbit u) := hanti huv
      have h2 : V (P.orbit (u + P.period)) ≤ V (P.orbit v) := hanti hv
      rw [P.periodic u] at h2
      linarith
    -- Use periodicity to shift `t` into `[0, P.period]` or use `Antitone` + periodicity directly
    have hT : 0 < P.period := P.period_pos
    rcases le_total 0 t with ht0 | ht0
    · obtain ⟨k, hk⟩ := exists_nat_gt (t / P.period)
      have htk : t ≤ (k : ℝ) * P.period := by
        have := (div_lt_iff₀ hT).mp hk
        linarith
      have hper_k : ∀ m : ℕ, V (P.orbit ((m : ℝ) * P.period)) = V (P.orbit 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hrew : ((m + 1 : ℕ) : ℝ) * P.period = (m : ℝ) * P.period + P.period := by
            push_cast; ring
          rw [hrew, P.periodic, ih]
      have h1 : V (P.orbit t) ≤ V (P.orbit 0) := hanti ht0
      have h2 : V (P.orbit ((k : ℝ) * P.period)) ≤ V (P.orbit t) := hanti htk
      rw [hper_k k] at h2
      linarith
    · obtain ⟨k, hk⟩ := exists_nat_gt ((-t) / P.period)
      have htk : -((k : ℝ) * P.period) ≤ t := by
        have := (div_lt_iff₀ hT).mp hk
        linarith
      have hper_neg : ∀ m : ℕ, V (P.orbit (-((m : ℝ) * P.period))) = V (P.orbit 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hrew : -((m : ℝ) * P.period) = -(((m + 1 : ℕ) : ℝ) * P.period) + P.period := by
            push_cast; ring
          have hp := P.periodic (-(((m + 1 : ℕ) : ℝ) * P.period))
          rw [← hrew] at hp
          rw [← hp, ih]
      have h1 : V (P.orbit 0) ≤ V (P.orbit t) := hanti ht0
      have h2 : V (P.orbit t) ≤ V (P.orbit (-((k : ℝ) * P.period))) := hanti htk
      rw [hper_neg k] at h2
      linarith
  intro t
  have hd0 : HasDerivAt (fun s => V (P.orbit s)) 0 t := by
    have hfun : (fun s => V (P.orbit s)) = fun _ => V (P.orbit 0) := funext hconst_on
    rw [hfun]
    exact hasDerivAt_const t _
  exact (hderiv t).unique hd0

/-- **Unconditional strict-Lyapunov non-oscillation theorem.**
If `V` is nonincreasing along `P` and strictly decreasing at some time `t₀`, no such
`PeriodicTrajectory` can exist. -/
theorem no_periodicTrajectory_of_strictLyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {field : E → E} (P : PeriodicTrajectory field)
    {V : E → ℝ} {d : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s => V (P.orbit s)) (d t) t)
    (hnonpos : ∀ t : ℝ, d t ≤ 0) (t₀ : ℝ) (hstrict : d t₀ < 0) : False := by
  have h0 := lyapunov_deriv_eq_zero_along_periodic P hderiv hnonpos t₀
  linarith

/-- **Unconditional gradient-system non-oscillation theorem.**
On any real inner product space `E`, a negative gradient vector field `field x = -gradV x`
(where `V` has Fréchet derivative `v ↦ ⟪gradV x, v⟫` at every `x`) admits **no** nonconstant
`PeriodicTrajectory`. -/
theorem no_periodicTrajectory_of_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : E → ℝ} {gradV : E → E}
    (hgrad : ∀ x : E, HasFDerivAt V (innerSL ℝ (gradV x)) x) :
    IsEmpty (PeriodicTrajectory (fun x => -gradV x)) := by
  refine ⟨fun P => ?_⟩
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => V (P.orbit s)) (-‖gradV (P.orbit t)‖ ^ 2) t := by
    intro t
    have hcomp := (hgrad (P.orbit t)).comp_hasDerivAt t (P.solution t)
    have hval : innerSL ℝ (gradV (P.orbit t)) (-gradV (P.orbit t)) = -‖gradV (P.orbit t)‖ ^ 2 := by
      simp [innerSL_apply_apply, inner_neg_right]
    rwa [hval] at hcomp
  have hzero : ∀ t : ℝ, gradV (P.orbit t) = 0 := by
    intro t
    have hsq0 := lyapunov_deriv_eq_zero_along_periodic P hderiv
      (fun s => neg_nonpos.mpr (sq_nonneg _)) t
    have hn0 : ‖gradV (P.orbit t)‖ = 0 := by nlinarith [norm_nonneg (gradV (P.orbit t))]
    exact norm_eq_zero.mp hn0
  have hconst : ∀ t : ℝ, P.orbit t = P.orbit 0 := by
    intro t
    have hderiv0 : ∀ s : ℝ, HasDerivAt P.orbit 0 s := fun s => by
      have hs := P.solution s
      rw [hzero s, neg_zero] at hs
      exact hs
    exact is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
      (fun s => (hderiv0 s).deriv) t 0
  obtain ⟨t, ht⟩ := P.nonconstant
  exact ht (hconst t)

/-! ## Part 4: Concrete non-vacuous annular trapping region & monotone return-map example -/

namespace AnnularLimitCycleExample

/-- The Stuart–Landau planar limit-cycle vector field on `ℝ × ℝ`:
`x' = (1 - (x² + y²)) x - y`, `y' = x + (1 - (x² + y²)) y`. -/
def field (p : ℝ × ℝ) : ℝ × ℝ :=
  let s := p.1 ^ 2 + p.2 ^ 2
  ((1 - s) * p.1 - p.2, p.1 + (1 - s) * p.2)

/-- Exact closed-form Poincaré first-return map on the positive x-axis `[1/2, 2]` after time `2π`:
`P(r) = r / √(r² + (1 - r²) e^{-4π})`. -/
noncomputable def returnMap (r : ℝ) : ℝ :=
  r / Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi))

private theorem denom_pos {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) :
    0 < r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) := by
  have he_pos : 0 < Real.exp (-4 * Real.pi) := Real.exp_pos _
  have he_lt1 : Real.exp (-4 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr2_pos : 0 < r ^ 2 := by nlinarith [hr.1]
  have hrew : r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) =
      r ^ 2 * (1 - Real.exp (-4 * Real.pi)) + Real.exp (-4 * Real.pi) := by ring
  rw [hrew]
  have h1 : 0 < r ^ 2 * (1 - Real.exp (-4 * Real.pi)) := mul_pos hr2_pos (by linarith)
  linarith

/-- The return map is continuous on `[1/2, 2]`. -/
theorem returnMap_continuousOn : ContinuousOn returnMap (Set.Icc (1 / 2 : ℝ) 2) := by
  refine continuousOn_id.div ?_ (fun r hr => (Real.sqrt_pos.mpr (denom_pos hr)).ne')
  exact ContinuousOn.sqrt ((continuousOn_pow 2).add
    ((continuousOn_const.sub (continuousOn_pow 2)).mul continuousOn_const))

/-- The return map maps `[1/2, 2]` into `[1/2, 2]` (annular trapping property). -/
theorem returnMap_mapsTo : Set.MapsTo returnMap (Set.Icc (1 / 2 : ℝ) 2) (Set.Icc (1 / 2 : ℝ) 2) := by
  intro r hr
  have hd_pos : 0 < r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) := denom_pos hr
  have hs_pos : 0 < Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) :=
    Real.sqrt_pos.mpr hd_pos
  have he_pos : 0 < Real.exp (-4 * Real.pi) := Real.exp_pos _
  have he_lt1 : Real.exp (-4 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  constructor
  · -- `1/2 ≤ r / √(r² + (1 - r²) e^{-4π})` ↔ `√(...) ≤ 2 r` ↔ `r² + (1 - r²) e^{-4π} ≤ 4 r²`
    rw [returnMap, le_div_iff₀ hs_pos]
    have hsq : r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) ≤ (2 * r) ^ 2 := by
      have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
      have h1 : (1 - r ^ 2) * Real.exp (-4 * Real.pi) ≤ max 0 (1 - r ^ 2) := by
        rcases le_total r 1 with hr1 | hr1
        · have hnonneg : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1]
          rw [max_eq_right hnonneg]
          nlinarith
        · have hneg : 1 - r ^ 2 ≤ 0 := by nlinarith
          rw [max_eq_left hneg]
          exact mul_nonpos_of_nonpos_of_nonneg hneg he_pos.le
      rcases le_total r 1 with hr1 | hr1
      · have hnonneg : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1]
        rw [max_eq_right hnonneg] at h1
        have h3 : (1 / 2 : ℝ) ≤ r := hr.1
        nlinarith [hr2, h1, h3]
      · have hneg : 1 - r ^ 2 ≤ 0 := by nlinarith
        rw [max_eq_left hneg] at h1
        nlinarith [hr2, h1]
    have hsqrt_le : Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) ≤ 2 * r :=
      (Real.sqrt_le_iff).mpr ⟨by linarith [hr.1], hsq⟩
    linarith
  · -- `r / √(r² + (1 - r²) e^{-4π}) ≤ 2` ↔ `r ≤ 2 √(...)` ↔ `r² ≤ 4 (r² + (1 - r²) e^{-4π})`
    rw [returnMap, div_le_iff₀ hs_pos]
    have hsq : (r / 2) ^ 2 ≤ r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) := by
      have he_small : Real.exp (-4 * Real.pi) < 1 / 2 := by
        have h1 : (-4 * Real.pi : ℝ) < -1 := by linarith [Real.two_le_pi]
        have h2 : Real.exp (-4 * Real.pi) < Real.exp (-1) := Real.exp_lt_exp.mpr h1
        have h3 : Real.exp 1 > 2 := by
          have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
          linarith
        have h4 : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        linarith
      have hrew : r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) - (r / 2) ^ 2 =
          (3 / 4 - Real.exp (-4 * Real.pi)) * r ^ 2 + Real.exp (-4 * Real.pi) := by ring
      have h1 : 0 ≤ (3 / 4 - Real.exp (-4 * Real.pi)) * r ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg r)
      linarith
    have hle_sqrt : r / 2 ≤ Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) :=
      (Real.le_sqrt (by linarith [hr.1]) hd_pos.le).mpr hsq
    linarith

/-- The return map is monotone on `[1/2, 2]`. -/
theorem returnMap_monotoneOn : MonotoneOn returnMap (Set.Icc (1 / 2 : ℝ) 2) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hd₁ : 0 < r₁ ^ 2 + (1 - r₁ ^ 2) * Real.exp (-4 * Real.pi) := denom_pos hr₁
  have hd₂ : 0 < r₂ ^ 2 + (1 - r₂ ^ 2) * Real.exp (-4 * Real.pi) := denom_pos hr₂
  have hs₁ : 0 < Real.sqrt (r₁ ^ 2 + (1 - r₁ ^ 2) * Real.exp (-4 * Real.pi)) :=
    Real.sqrt_pos.mpr hd₁
  have hs₂ : 0 < Real.sqrt (r₂ ^ 2 + (1 - r₂ ^ 2) * Real.exp (-4 * Real.pi)) :=
    Real.sqrt_pos.mpr hd₂
  rw [returnMap, returnMap, div_le_div_iff₀ hs₁ hs₂]
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
  have hsq_le : (r₁ * Real.sqrt (r₂ ^ 2 + (1 - r₂ ^ 2) * Real.exp (-4 * Real.pi))) ^ 2 ≤
      (r₂ * Real.sqrt (r₁ ^ 2 + (1 - r₁ ^ 2) * Real.exp (-4 * Real.pi))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd₂.le, Real.sq_sqrt hd₁.le]
    have hdiff : r₂ ^ 2 * (r₁ ^ 2 + (1 - r₁ ^ 2) * Real.exp (-4 * Real.pi)) -
        r₁ ^ 2 * (r₂ ^ 2 + (1 - r₂ ^ 2) * Real.exp (-4 * Real.pi)) =
        (r₂ ^ 2 - r₁ ^ 2) * Real.exp (-4 * Real.pi) := by ring
    have hr2_ge : 0 ≤ r₂ ^ 2 - r₁ ^ 2 := by nlinarith
    have hmul : 0 ≤ (r₂ ^ 2 - r₁ ^ 2) * Real.exp (-4 * Real.pi) :=
      mul_nonneg hr2_ge (Real.exp_pos _).le
    linarith
  nlinarith [mul_pos hr₁_pos hs₂, mul_pos hr₂_pos hs₁]

/-- Every orbit of `returnMap` on `[1/2, 2]` converges to the unique fixed point `r* = 1`. -/
theorem orbit_converges_to_one {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc (1 / 2 : ℝ) 2) :
    Tendsto (fun n : ℕ => returnMap^[n] r₀) atTop (𝓝 1) := by
  obtain ⟨r, hr, hfix, hlim⟩ := monotone_Icc_orbit_converges_to_fixedPoint
    returnMap_continuousOn returnMap_monotoneOn returnMap_mapsTo hr₀
  have hr_eq_one : r = 1 := by
    have hd : 0 < r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) := denom_pos hr
    have hs : 0 < Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) := Real.sqrt_pos.mpr hd
    have hr_pos : 0 < r := by linarith [hr.1]
    have h1 : r = r * Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) := by
      have := (div_eq_iff hs.ne').mp hfix
      linarith
    have hs1 : Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) = 1 := by
      have : r * (Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi)) - 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hr_pos.ne'
      linarith
    have hd1 : r ^ 2 + (1 - r ^ 2) * Real.exp (-4 * Real.pi) = 1 := by
      have hsq := congrArg (fun x => x ^ 2) hs1
      rw [Real.sq_sqrt hd.le, one_pow] at hsq
      exact hsq
    have he_lt1 : Real.exp (-4 * Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hfac : (r ^ 2 - 1) * (1 - Real.exp (-4 * Real.pi)) = 0 := by linarith
    have hr2 : r ^ 2 = 1 := by
      have := (mul_eq_zero.mp hfac).resolve_right (by linarith)
      linarith
    nlinarith
  rwa [hr_eq_one] at hlim

end AnnularLimitCycleExample

end CRNT.Oscillation
