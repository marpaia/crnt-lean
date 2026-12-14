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

/-- Shift lemma for derivatives of `E`-valued curves: if `f` has derivative `f'` at `t - c`,
then `s ↦ f (s - c)` has derivative `f'` at `t`. -/
private theorem hasDerivAt_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (hf : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun s => f (s - c)) f' t := by
  have hd := hf.scomp t ((hasDerivAt_id t).sub_const c)
  simpa only [Function.comp_def, id_eq, one_smul] using hd

/-- Extend a forward-time closed orbit (`flow x₀ 0 = x₀`, `flow x₀ T = x₀`, `T > 0`, solving the
autonomous ODE on `[0, ∞)`) to a global-in-`ℝ` smooth `PeriodicTrajectory`. -/
private noncomputable def periodicTrajectoryOfClosedForwardOrbit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {field : E → E} {flow : E → ℝ → E} {x₀ : E} {T : ℝ}
    (hT : 0 < T) (h0 : flow x₀ 0 = x₀) (hclose : flow x₀ T = x₀)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt (flow x₀) (field (flow x₀ t)) t)
    (hne : field x₀ ≠ 0) : PeriodicTrajectory field := by
  let γ : ℝ → E := fun t => flow x₀ (t - (⌊t / T⌋ : ℝ) * T)
  have hγ_per : Function.Periodic γ T := by
    intro t
    dsimp [γ]
    have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring_nf
  have hγ_zero : γ 0 = x₀ := by
    dsimp [γ]
    simp [h0]
  have hγ_sol : ∀ t : ℝ, HasDerivAt γ (field (γ t)) t := by
    intro t
    set k : ℤ := ⌊t / T⌋
    have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    rcases eq_or_lt_of_le hk_le with hkt | hkt
    · -- Case `t = k * T`: combine left derivative (`Iic t`) and right derivative (`Ici t`)
      have hγt : γ t = x₀ := by
        dsimp [γ]
        have hsub : t - (k : ℝ) * T = 0 := by linarith
        rw [hsub, h0]
      have hright : HasDerivWithinAt γ (field x₀) (Set.Ici t) t := by
        have hbase : HasDerivAt (fun s => flow x₀ (s - (k : ℝ) * T)) (field x₀) t := by
          have hsub : t - (k : ℝ) * T = 0 := by linarith
          have hf : HasDerivAt (flow x₀) (field x₀) (t - (k : ℝ) * T) := by
            rw [hsub]; simpa [h0] using hsol 0 le_rfl
          exact hasDerivAt_shift hf
        have hev : γ =ᶠ[𝓝[Set.Ici t] t] fun s => flow x₀ (s - (k : ℝ) * T) := by
          have hmem : Set.Ico t (t + T) ∈ 𝓝[Set.Ici t] t := Ico_mem_nhdsGE (by linarith)
          filter_upwards [hmem] with s hs
          dsimp [γ]
          have hfl : ⌊s / T⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]),
              (div_lt_iff₀ hT).mpr (by linarith [hs.2])⟩
          rw [hfl]
        exact hbase.hasDerivWithinAt.congr_of_eventuallyEq hev (by
          have hsub : t - (k : ℝ) * T = 0 := by linarith
          rw [hγt, hsub, h0])
      have hleft : HasDerivWithinAt γ (field x₀) (Set.Iic t) t := by
        have hbase : HasDerivAt (fun s => flow x₀ (s - ((k : ℝ) - 1) * T)) (field x₀) t := by
          have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
          have hf : HasDerivAt (flow x₀) (field x₀) (t - ((k : ℝ) - 1) * T) := by
            rw [hsub]; simpa [hclose] using hsol T hT.le
          exact hasDerivAt_shift hf
        have hev : γ =ᶠ[𝓝[Set.Iic t] t] fun s => flow x₀ (s - ((k : ℝ) - 1) * T) := by
          have hmem : Set.Ioc (t - T) t ∈ 𝓝[Set.Iic t] t := Ioc_mem_nhdsLE (by linarith)
          filter_upwards [hmem] with s hs
          rcases eq_or_lt_of_le hs.2 with heq | hslt
          · rw [heq]
            have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
            rw [hγt, hsub, hclose]
          · dsimp [γ]
            have hfl : ⌊s / T⌋ = k - 1 := by
              rw [Int.floor_eq_iff]
              exact ⟨(le_div_iff₀ hT).mpr (by push_cast; linarith [hs.1]),
                (div_lt_iff₀ hT).mpr (by push_cast; linarith)⟩
            rw [hfl]
            push_cast
            rfl
        exact hbase.hasDerivWithinAt.congr_of_eventuallyEq hev (by
          have hsub : t - ((k : ℝ) - 1) * T = T := by linarith
          rw [hγt, hsub, hclose])
      rw [hγt]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · -- Case `(k : ℝ) * T < t < ((k : ℝ) + 1) * T`: `⌊s / T⌋` is locally constant
      have hbase : HasDerivAt (fun s => flow x₀ (s - (k : ℝ) * T))
          (field (flow x₀ (t - (k : ℝ) * T))) t :=
        hasDerivAt_shift (hsol (t - (k : ℝ) * T) (by linarith))
      have hev : γ =ᶠ[𝓝 t] fun s => flow x₀ (s - (k : ℝ) * T) := by
        have hmem : Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ 𝓝 t := Ioo_mem_nhds hkt hk_lt
        filter_upwards [hmem] with s hs
        dsimp [γ]
        have hfl : ⌊s / T⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]),
            (div_lt_iff₀ hT).mpr (by linarith [hs.2])⟩
        rw [hfl]
      exact hbase.congr_of_eventuallyEq hev
  have hγ_nonconst : ∃ t : ℝ, γ t ≠ γ 0 := by
    by_contra hcon
    push Not at hcon
    have hconst : γ = fun _ => γ 0 := funext hcon
    have hd1 := hγ_sol 0
    have hd0 : HasDerivAt γ 0 0 := by rw [hconst]; exact hasDerivAt_const 0 _
    have h0' : field (γ 0) = 0 := hd1.unique hd0
    rw [hγ_zero] at h0'
    exact hne h0'
  exact {
    orbit := γ
    period := T
    period_pos := hT
    solution := hγ_sol
    periodic := hγ_per
    nonconstant := hγ_nonconst
  }

/-- A forward-time flow semiflow on a Banach space `E` equipped with a continuous Poincaré
first-return map `P : [a, b] → [a, b]` on an equilibrium-free transversal section `r ↦ sectionPt r`.
Only forward-time existence (`0 ≤ t`) is required, so nonlinear polynomial ODEs (such as
Stuart–Landau and mass-action kinetics, which may blow up in finite backward time) instantiate this
structure directly. -/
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
  flow_solution : ∀ x : E, ∀ t : ℝ, 0 ≤ t → HasDerivAt (flow x) (field (flow x t)) t
  flow_semigroup : ∀ x : E, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → flow x (s + t) = flow (flow x s) t
  realizes : ∀ r ∈ Set.Icc a b, flow (sectionPt r) (returnTime r) = sectionPt (returnMap r)
  field_ne_zero : ∀ r ∈ Set.Icc a b, field (sectionPt r) ≠ 0

namespace AnnularReturnFlow

/-- Turn a fixed point `r ∈ [a, b]` of `F.returnMap` into a genuine nonconstant
`PeriodicTrajectory` of `F.field`. -/
noncomputable def periodicTrajectoryOfFixedPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AnnularReturnFlow E) {r : ℝ} (hr : r ∈ Set.Icc F.a F.b)
    (hfix : F.returnMap r = r) : PeriodicTrajectory F.field :=
  periodicTrajectoryOfClosedForwardOrbit
    (F.returnTime_pos r hr)
    (F.flow_zero (F.sectionPt r))
    (by rw [F.realizes r hr, hfix])
    (F.flow_solution (F.sectionPt r))
    (F.field_ne_zero r hr)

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

/-- Exact closed-form forward-time semiflow (`t ≥ 0`) of the Stuart–Landau vector field `field`. -/
noncomputable def flow (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  let s := p.1 ^ 2 + p.2 ^ 2
  let q := Real.sqrt (s + (1 - s) * Real.exp (-2 * t))
  ((p.1 * Real.cos t - p.2 * Real.sin t) / q,
   (p.1 * Real.sin t + p.2 * Real.cos t) / q)

private theorem flow_denom_pos (p : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < (p.1 ^ 2 + p.2 ^ 2) + (1 - (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-2 * t) := by
  have hs : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  have he_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have he_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrew : (p.1 ^ 2 + p.2 ^ 2) + (1 - (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-2 * t) =
      (p.1 ^ 2 + p.2 ^ 2) * (1 - Real.exp (-2 * t)) + Real.exp (-2 * t) := by ring
  rw [hrew]
  have h1 : 0 ≤ (p.1 ^ 2 + p.2 ^ 2) * (1 - Real.exp (-2 * t)) := mul_nonneg hs (by linarith)
  linarith

theorem flow_zero (p : ℝ × ℝ) : flow p 0 = p := by
  simp [flow]

theorem flow_solution (p : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (flow p) (field (flow p t)) t := by
  set s : ℝ := p.1 ^ 2 + p.2 ^ 2
  set D : ℝ → ℝ := fun τ => s + (1 - s) * Real.exp (-2 * τ)
  have hD_pos : 0 < D t := flow_denom_pos p ht
  have hq_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hD_pos
  have hq_ne : Real.sqrt (D t) ≠ 0 := hq_pos.ne'
  have hD_deriv : HasDerivAt D (-2 * (1 - s) * Real.exp (-2 * t)) t := by
    have h1 : HasDerivAt (fun τ => -2 * τ) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun τ => Real.exp (-2 * τ)) (Real.exp (-2 * t) * (-2)) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t h1
    have h3 := (h2.const_mul (1 - s)).const_add s
    convert h3 using 1
    ring
  have hq_deriv : HasDerivAt (fun τ => Real.sqrt (D τ))
      (-(1 - s) * Real.exp (-2 * t) / Real.sqrt (D t)) t := by
    have hsq := hD_deriv.sqrt hD_pos.ne'
    convert hsq using 1
    field_simp [hq_ne]
  have hu_deriv : HasDerivAt (fun τ => p.1 * Real.cos τ - p.2 * Real.sin τ)
      (-(p.1 * Real.sin t + p.2 * Real.cos t)) t := by
    have h1 := (Real.hasDerivAt_cos t).const_mul p.1
    have h2 := (Real.hasDerivAt_sin t).const_mul p.2
    convert h1.sub h2 using 1
    ring
  have hv_deriv : HasDerivAt (fun τ => p.1 * Real.sin τ + p.2 * Real.cos τ)
      (p.1 * Real.cos t - p.2 * Real.sin t) t := by
    have h1 := (Real.hasDerivAt_sin t).const_mul p.1
    have h2 := (Real.hasDerivAt_cos t).const_mul p.2
    convert h1.add h2 using 1
    ring
  have h1_deriv := hu_deriv.div hq_deriv hq_ne
  have h2_deriv := hv_deriv.div hq_deriv hq_ne
  have hpair := h1_deriv.prodMk h2_deriv
  -- Identify the derivative with `field (flow p t)`
  have hnorm_sq : ((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t)) ^ 2 +
      ((p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t)) ^ 2 = s / D t := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hD_pos.le]
    have hrot : (p.1 * Real.cos t - p.2 * Real.sin t) ^ 2 +
        (p.1 * Real.sin t + p.2 * Real.cos t) ^ 2 = s := by
      have hsc := Real.cos_sq_add_sin_sq t
      dsimp [s]
      nlinarith
    rw [hrot]
  have h1sub : 1 - s / D t = (1 - s) * Real.exp (-2 * t) / D t := by
    have hD_ne : D t ≠ 0 := hD_pos.ne'
    rw [eq_div_iff hD_ne, sub_mul, one_mul, div_mul_cancel₀ _ hD_ne]
    dsimp [D]
    ring
  have hD_sq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hD_pos.le
  have hvf_eq : field (flow p t) =
      ((-(p.1 * Real.sin t + p.2 * Real.cos t) * Real.sqrt (D t) -
          (p.1 * Real.cos t - p.2 * Real.sin t) * (-(1 - s) * Real.exp (-2 * t) / Real.sqrt (D t))) /
        Real.sqrt (D t) ^ 2,
       ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.sqrt (D t) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * (-(1 - s) * Real.exp (-2 * t) / Real.sqrt (D t))) /
        Real.sqrt (D t) ^ 2) := by
    have hD_ne : D t ≠ 0 := hD_pos.ne'
    ext
    · dsimp [field, flow]
      change (1 - (((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t)) ^ 2 +
          ((p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t)) ^ 2)) *
          ((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t)) -
          (p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t) = _
      rw [hnorm_sq, h1sub, hD_sq]
      rw [eq_div_iff hD_ne]
      have h1 : ((1 - s) * Real.exp (-2 * t) / D t * ((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t)) -
          (p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t)) * D t =
          ((1 - s) * Real.exp (-2 * t) * (p.1 * Real.cos t - p.2 * Real.sin t) -
            (p.1 * Real.sin t + p.2 * Real.cos t) * D t) / Real.sqrt (D t) := by
        field_simp [hq_ne, hD_ne]
      rw [h1, div_eq_iff hq_ne]
      have h2 : (-(p.1 * Real.sin t + p.2 * Real.cos t) * Real.sqrt (D t) -
          (p.1 * Real.cos t - p.2 * Real.sin t) * (-(1 - s) * Real.exp (-2 * t) / Real.sqrt (D t))) *
          Real.sqrt (D t) =
          -(p.1 * Real.sin t + p.2 * Real.cos t) * Real.sqrt (D t) ^ 2 +
            (p.1 * Real.cos t - p.2 * Real.sin t) * ((1 - s) * Real.exp (-2 * t)) := by
        field_simp [hq_ne]; ring
      rw [h2, hD_sq]; ring
    · dsimp [field, flow]
      change (p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t) +
          (1 - (((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t)) ^ 2 +
          ((p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t)) ^ 2)) *
          ((p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t)) = _
      rw [hnorm_sq, h1sub, hD_sq]
      rw [eq_div_iff hD_ne]
      have h1 : ((p.1 * Real.cos t - p.2 * Real.sin t) / Real.sqrt (D t) +
          (1 - s) * Real.exp (-2 * t) / D t * ((p.1 * Real.sin t + p.2 * Real.cos t) / Real.sqrt (D t))) * D t =
          ((p.1 * Real.cos t - p.2 * Real.sin t) * D t +
            (1 - s) * Real.exp (-2 * t) * (p.1 * Real.sin t + p.2 * Real.cos t)) / Real.sqrt (D t) := by
        field_simp [hq_ne, hD_ne]
      rw [h1, div_eq_iff hq_ne]
      have h2 : ((p.1 * Real.cos t - p.2 * Real.sin t) * Real.sqrt (D t) -
          (p.1 * Real.sin t + p.2 * Real.cos t) * (-(1 - s) * Real.exp (-2 * t) / Real.sqrt (D t))) *
          Real.sqrt (D t) =
          (p.1 * Real.cos t - p.2 * Real.sin t) * Real.sqrt (D t) ^ 2 +
            (p.1 * Real.sin t + p.2 * Real.cos t) * ((1 - s) * Real.exp (-2 * t)) := by
        field_simp [hq_ne]; ring
      rw [h2, hD_sq]; ring
  rw [hvf_eq]
  exact hpair

theorem flow_semigroup (p : ℝ × ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    flow p (t₁ + t₂) = flow (flow p t₁) t₂ := by
  set s : ℝ := p.1 ^ 2 + p.2 ^ 2
  have hD1 : 0 < s + (1 - s) * Real.exp (-2 * t₁) := flow_denom_pos p ht₁
  have hD12 : 0 < s + (1 - s) * Real.exp (-2 * (t₁ + t₂)) := flow_denom_pos p (add_nonneg ht₁ ht₂)
  have hq1 : 0 < Real.sqrt (s + (1 - s) * Real.exp (-2 * t₁)) := Real.sqrt_pos.mpr hD1
  have hq12 : 0 < Real.sqrt (s + (1 - s) * Real.exp (-2 * (t₁ + t₂))) := Real.sqrt_pos.mpr hD12
  have hs1 : (flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2 = s / (s + (1 - s) * Real.exp (-2 * t₁)) := by
    dsimp [flow]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hD1.le]
    congr 1
    have hsc := Real.cos_sq_add_sin_sq t₁
    dsimp [s]
    nlinarith
  have hD2_eq : ((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2) +
      (1 - ((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2)) * Real.exp (-2 * t₂) =
      (s + (1 - s) * Real.exp (-2 * (t₁ + t₂))) / (s + (1 - s) * Real.exp (-2 * t₁)) := by
    rw [hs1]
    have hexp : Real.exp (-2 * (t₁ + t₂)) = Real.exp (-2 * t₁) * Real.exp (-2 * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    set d1 : ℝ := s + (1 - s) * Real.exp (-2 * t₁)
    have hd1 : d1 ≠ 0 := hD1.ne'
    have hcalc : s / d1 + (1 - s / d1) * Real.exp (-2 * t₂) =
        (s + (1 - s) * (Real.exp (-2 * t₁) * Real.exp (-2 * t₂))) / d1 := by
      rw [eq_div_iff hd1, add_mul, mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ hd1]
      dsimp [d1]
      ring
    exact hcalc
  have hsqrt_prod : Real.sqrt (s + (1 - s) * Real.exp (-2 * t₁)) *
      Real.sqrt (((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2) +
        (1 - ((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2)) * Real.exp (-2 * t₂)) =
      Real.sqrt (s + (1 - s) * Real.exp (-2 * (t₁ + t₂))) := by
    rw [hD2_eq, Real.sqrt_div hD12.le, mul_div_cancel₀ _ hq1.ne']
  have hq2_pos : 0 < Real.sqrt (((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2) +
      (1 - ((flow p t₁).1 ^ 2 + (flow p t₁).2 ^ 2)) * Real.exp (-2 * t₂)) := by
    rw [hD2_eq]
    exact Real.sqrt_pos.mpr (div_pos hD12 hD1)
  set p₁ : ℝ × ℝ := flow p t₁
  set q1 : ℝ := Real.sqrt (s + (1 - s) * Real.exp (-2 * t₁))
  set q2 : ℝ := Real.sqrt ((p₁.1 ^ 2 + p₁.2 ^ 2) + (1 - (p₁.1 ^ 2 + p₁.2 ^ 2)) * Real.exp (-2 * t₂))
  set q12 : ℝ := Real.sqrt (s + (1 - s) * Real.exp (-2 * (t₁ + t₂)))
  have hp1_1 : p₁.1 = (p.1 * Real.cos t₁ - p.2 * Real.sin t₁) / q1 := rfl
  have hp1_2 : p₁.2 = (p.1 * Real.sin t₁ + p.2 * Real.cos t₁) / q1 := rfl
  have hprod : q1 * q2 = q12 := hsqrt_prod
  ext
  · change (p.1 * Real.cos (t₁ + t₂) - p.2 * Real.sin (t₁ + t₂)) / q12 =
        (p₁.1 * Real.cos t₂ - p₁.2 * Real.sin t₂) / q2
    rw [hp1_1, hp1_2, Real.cos_add, Real.sin_add, ← hprod]
    field_simp [hq1.ne', hq2_pos.ne']
    ring
  · change (p.1 * Real.sin (t₁ + t₂) + p.2 * Real.cos (t₁ + t₂)) / q12 =
        (p₁.1 * Real.sin t₂ + p₁.2 * Real.cos t₂) / q2
    rw [hp1_1, hp1_2, Real.sin_add, Real.cos_add, ← hprod]
    field_simp [hq1.ne', hq2_pos.ne']
    ring

theorem flow_realizes_returnMap (r : ℝ) :
    flow (r, 0) (2 * Real.pi) = (returnMap r, 0) := by
  ext
  · dsimp [flow, returnMap]
    have hcos : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    have hsin : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    rw [hcos, hsin]
    ring_nf
  · dsimp [flow]
    simp [Real.sin_two_pi, Real.cos_two_pi]

/-- Concrete verified `AnnularReturnFlow (ℝ × ℝ)` instantiation for the Stuart–Landau
limit-cycle ODE on `[1/2, 2]`, proving non-vacuity of `AnnularReturnFlow`. -/
noncomputable def annularReturnFlow : AnnularReturnFlow (ℝ × ℝ) where
  field := field
  flow := flow
  a := 1 / 2
  b := 2
  hab := by norm_num
  sectionPt := fun r => (r, 0)
  returnMap := returnMap
  returnTime := fun _ => 2 * Real.pi
  returnMap_cont := returnMap_continuousOn
  returnMap_mapsTo := returnMap_mapsTo
  returnTime_pos := fun _ _ => by positivity
  flow_zero := flow_zero
  flow_solution := flow_solution
  flow_semigroup := fun p _ _ ht₁ ht₂ => flow_semigroup p ht₁ ht₂
  realizes := fun r _ => flow_realizes_returnMap r
  field_ne_zero := fun r hr h0 => by
    have h2 : (field (r, 0)).2 = 0 := congrArg Prod.snd h0
    dsimp [field] at h2
    linarith [hr.1]

/-- **Non-vacuity**: `annularReturnFlow.exists_periodicTrajectory` produces a genuine nonconstant
`PeriodicTrajectory` of the Stuart–Landau vector field `field`. -/
theorem exists_periodicTrajectory : Nonempty (PeriodicTrajectory field) :=
  annularReturnFlow.exists_periodicTrajectory

end AnnularLimitCycleExample

end CRNT.Oscillation
