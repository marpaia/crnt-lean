import CRNT.Dynamics.StrongOrderConvex
import CRNT.Dynamics.StrongMonotone
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Dynamics.Flow
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Hirsch–Smith Monotone Dynamical Systems Theory (Leaf D14)

This module proves the core qualitative theorems of Hirsch (*Systems of differential equations
that are competitive or cooperative*, SIAM J. Math. Anal. 13 (1982), 16 (1985)) and Smith
(*Monotone Dynamical Systems*, AMS Mathematical Surveys and Monographs 41, 1995, Ch. 1–2)
for monotone and strongly monotone semiflows `ϕ : Flow ℝ≥0 (Concentration S)`:

1. **`IsStronglyMonotoneFlow`**: a monotone semiflow satisfying `x ≤ y → x ≠ y → ∀ t > 0, ϕ t x ≪ ϕ t y`.
2. **Monotone Convergence Criterion** (`omegaLimit_eq_periodicOrbit_of_le_orbit`): if a forward
   orbit absorbed by a compact set satisfies `ϕ t₁ x₀ ≤ ϕ t₂ x₀` with `t₁ < t₂`, then
   `ω(x₀)` is the periodic orbit `{ϕ s z | s ∈ [0, t₂ - t₁]}` of `z = lim_n ϕ (t₁ + n (t₂ - t₁)) x₀`.
3. **No Strongly Ordered Pair on a Periodic Orbit** (`not_stronglyBelow_on_periodicOrbit`):
   using Dirichlet's pigeonhole principle on `ℝ / Tℤ`, no periodic orbit of a monotone semiflow
   can contain two points `p ≪ q`.
4. **Hirsch's Non-Ordering Principle** (`nonOrdering_principle`): for any monotone semiflow and
   any compactly absorbed orbit, `ω(x₀)` contains no pair `p ≪ q`.
5. **Strong Non-Ordering Principle** (`strong_nonOrdering_principle`): for a strongly monotone
   semiflow, `ω(x₀)` contains no pair `p ≤ q` with `p ≠ q`.
6. **Strongly Monotone Convergence Criterion** (`tendsto_equilibrium_of_strictly_ordered_orbit`,
   Smith 1995, Thm. 1.2.1): if `ϕ` is strongly monotone and `ϕ t₁ x₀ ≤ ϕ t₂ x₀` with
   `ϕ t₁ x₀ ≠ ϕ t₂ x₀` and `t₁ < t₂`, then `ϕ t x₀` converges to an equilibrium as `t → ∞`.
7. **Hirsch's Intersection-Equilibrium Theorem** (`omegaLimit_inter_subset_equilibria`): for a
   strongly monotone semiflow, if `x ≤ y` with `x ≠ y`, then every point in `ω(x) ∩ ω(y)` is
   an equilibrium; more generally, if `p ∈ ω(x)` and `q ∈ ω(y)` satisfy `q ≤ p`, then `p = q`
   is an equilibrium (`omegaLimit_le_implies_eq_and_equilibrium`).
8. **Nonexistence of Attracting Periodic Orbits** (`interior_basin_nonEquilibrium_empty`): for a
   strongly monotone semiflow, the basin of attraction of any non-equilibrium periodic orbit
   cannot contain two ordered points `x < y` and therefore has empty interior.
-/

open Set Filter Topology
open scoped BigOperators NNReal CRNT

namespace CRNT

section HirschMonotone

variable {S : Type} [Fintype S] [Nonempty S]

/-- A **strongly monotone semiflow** on `Concentration S`: monotone at all times and strictly
mapping `x < y` into the strong order `ϕ t x ≪ ϕ t y` at every positive time `t > 0`. -/
def IsStronglyMonotoneFlow (ϕ : Flow ℝ≥0 (Concentration S)) : Prop :=
  CRNT.Monotone.IsMonotoneFlow ϕ ∧
    ∀ x y : Concentration S, x ≤ y → x ≠ y → ∀ t : ℝ≥0, 0 < t → ϕ t x ≪ ϕ t y

omit [Nonempty S] in
/-- A helper: extracting a sequence `t_n → ∞` in `ℝ≥0` with `ϕ (t_n) x₀ → p` from
`p ∈ omegaLimit atTop ϕ {x₀}`. -/
private theorem exists_seq_tendsto_of_mem_omegaLimit (ϕ : Flow ℝ≥0 (Concentration S))
    {x₀ p : Concentration S} (hp : p ∈ omegaLimit atTop ϕ {x₀}) :
    ∃ u : ℕ → ℝ≥0, Tendsto u atTop atTop ∧ Tendsto (fun n => ϕ (u n) x₀) atTop (nhds p) := by
  have hfreq : ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ dist (ϕ t x₀) p < 1 / ((n : ℝ) + 1) := by
    intro n
    rw [mem_omegaLimit_iff_frequently] at hp
    have h1 : ∀ᶠ y in nhds p, dist y p < 1 / ((n : ℝ) + 1) :=
      Metric.ball_mem_nhds p (by positivity)
    have h2 : ∃ᶠ t in (atTop : Filter ℝ≥0), dist (ϕ t x₀) p < 1 / ((n : ℝ) + 1) := by
      have h3 := hp (Metric.ball p (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds p (by positivity))
      exact h3.mono fun t ht => by
        obtain ⟨y, hy, hty⟩ := ht
        simp only [mem_singleton_iff] at hy
        subst hy
        exact hty
    have h4 : ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ dist (ϕ t x₀) p < 1 / ((n : ℝ) + 1) := by
      have h5 := h2.and_eventually (Filter.eventually_ge_atTop (n : ℝ≥0))
      obtain ⟨t, ht1, ht2⟩ := h5.exists
      exact ⟨t, ht2, ht1⟩
    exact h4
  choose u hu_ge hu_dist using hfreq
  refine ⟨u, tendsto_atTop_atTop.mpr fun b => ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (b : ℝ)
    refine ⟨N, fun n hn => ?_⟩
    exact_mod_cast hN.trans ((Nat.cast_le.mpr hn).trans (by exact_mod_cast hu_ge n))
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => lt_trans (hu_dist n) ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hn1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1e : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith

omit [Fintype S] [Nonempty S] in
/-- A helper: if `u : ℕ → ℝ≥0` tends to `atTop` and `ϕ (u n) x₀ → p`, then
`p ∈ omegaLimit atTop ϕ {x₀}`. -/
private theorem mem_omegaLimit_of_seq_tendsto (ϕ : Flow ℝ≥0 (Concentration S))
    {x₀ p : Concentration S} {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop atTop) (hlim : Tendsto (fun n => ϕ (u n) x₀) atTop (nhds p)) :
    p ∈ omegaLimit atTop ϕ {x₀} := by
  rw [mem_omegaLimit_iff_frequently]
  intro U hU
  rw [Filter.frequently_atTop]
  intro T
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hu (Filter.Ici_mem_atTop T))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim hU)
  refine ⟨u (max N₁ N₂), hN₁ _ (le_max_left _ _), x₀, rfl, hN₂ _ (le_max_right _ _)⟩

omit [Nonempty S] in
/-- A helper: forward invariance of `omegaLimit atTop ϕ {x₀}`. -/
private theorem mem_omegaLimit_map_of_mem (ϕ : Flow ℝ≥0 (Concentration S))
    {x₀ p : Concentration S} (hp : p ∈ omegaLimit atTop ϕ {x₀}) (t : ℝ≥0) :
    ϕ t p ∈ omegaLimit atTop ϕ {x₀} := by
  obtain ⟨u, hu_top, hu_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hp
  have hshift : Tendsto (fun n => t + u n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_top (Filter.Ici_mem_atTop b))
      exact ⟨N, fun n hn => le_trans (hN n hn) le_add_self⟩
  have hlim : Tendsto (fun n => ϕ (t + u n) x₀) atTop (nhds (ϕ t p)) := by
    have hcont : Continuous (fun y => ϕ t y) := ϕ.continuous continuous_const continuous_id
    have heq : (fun n => ϕ (t + u n) x₀) = fun n => ϕ t (ϕ (u n) x₀) := by
      funext n; exact ϕ.map_add t (u n) x₀
    rw [heq]
    exact (hcont.tendsto p).comp hu_lim
  exact mem_omegaLimit_of_seq_tendsto ϕ hshift hlim

omit [Nonempty S] in
/-- **Monotone Convergence Criterion (Smith 1995, Thm. 1.2.1).**
If `ϕ` is a monotone semiflow, `x₀` is absorbed by a compact set `K`, and `ϕ t₁ x₀ ≤ ϕ t₂ x₀`
for some `t₁ < t₂` (with `T = t₂ - t₁ > 0`), then `n ↦ ϕ (t₁ + n • T) x₀` converges to a
`T`-periodic point `z` and `omegaLimit atTop ϕ {x₀}` equals the periodic orbit
`{ϕ s z | s ∈ [0, T]}`. -/
theorem omegaLimit_eq_periodicOrbit_of_le_orbit (ϕ : Flow ℝ≥0 (Concentration S))
    (hmono : CRNT.Monotone.IsMonotoneFlow ϕ) (x₀ : Concentration S)
    (K : Set (Concentration S)) (hK : IsCompact K)
    (habs : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x₀}) ⊆ K)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) (hle : ϕ t₁ x₀ ≤ ϕ t₂ x₀) :
    ∃ z : Concentration S, ϕ (t₂ - t₁) z = z ∧
      Tendsto (fun n : ℕ => ϕ (t₁ + n • (t₂ - t₁)) x₀) atTop (nhds z) ∧
      omegaLimit atTop ϕ {x₀} = (fun s : ℝ≥0 => ϕ s z) '' Set.Icc 0 (t₂ - t₁) := by
  set T : ℝ≥0 := t₂ - t₁
  have hT_pos : 0 < T := tsub_pos_of_lt ht
  have ht₂ : t₁ + T = t₂ := add_tsub_cancel_of_le ht.le
  -- The discrete orbit `a n = ϕ (t₁ + n • T) x₀` is monotone increasing.
  let a : ℕ → Concentration S := fun n => ϕ (t₁ + n • T) x₀
  have ha_step : ∀ n : ℕ, a n ≤ a (n + 1) := by
    intro n
    have h1 : a n = ϕ (n • T) (ϕ t₁ x₀) := by
      dsimp [a]; rw [add_comm, ϕ.map_add]
    have h2 : a (n + 1) = ϕ (n • T) (ϕ t₂ x₀) := by
      dsimp [a]
      rw [succ_nsmul, ← add_assoc, add_comm t₁ (n • T), add_assoc, ht₂, ϕ.map_add]
    rw [h1, h2]
    exact hmono (n • T) hle
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  -- Eventually `a n ∈ K`.
  obtain ⟨v, hv, hvK⟩ := habs
  obtain ⟨t₀, ht₀⟩ := Filter.mem_atTop_sets.mp hv
  have ht_top : Tendsto (fun n : ℕ => t₁ + n • T) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge ((b : ℝ) / (T : ℝ))
    refine ⟨N, fun n hn => ?_⟩
    have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    have h1 : (b : ℝ) ≤ (N : ℝ) * (T : ℝ) := (div_le_iff₀ hT0).mp hN
    have h2 : (N : ℝ) * (T : ℝ) ≤ (n : ℝ) * (T : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hT0.le
    have h3 : (b : ℝ) ≤ ((t₁ + n • T : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      linarith [NNReal.coe_nonneg t₁]
    exact_mod_cast h3
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht_top (Filter.Ici_mem_atTop t₀))
  have ha_in_K : ∀ n ≥ N₀, a n ∈ K := fun n hn =>
    hvK (subset_closure ⟨t₁ + n • T, ht₀ _ (hN₀ n hn), x₀, rfl, rfl⟩)
  -- Since `a` is monotone and eventually in the compact set `K`, it converges coordinatewise to `z`.
  have ha_bdd : ∀ s : S, BddAbove (Set.range fun n => a n s) := by
    intro s
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_apply s).continuousOn
    refine ⟨max M (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (N₀ + 1) => a k.val s)), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : N₀ ≤ n
    · have hnorm := hM (a n) (ha_in_K n hn)
      rw [Real.norm_eq_abs] at hnorm
      exact ((le_abs_self _).trans hnorm).trans (le_max_left _ _)
    · push Not at hn
      have hle' : a n s ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
          (fun k : Fin (N₀ + 1) => a k.val s) :=
        Finset.le_sup' (f := fun k : Fin (N₀ + 1) => a k.val s) (Finset.mem_univ ⟨n, by omega⟩)
      exact hle'.trans (le_max_right _ _)
  let z : Concentration S := fun s => ⨆ n, a n s
  have ha_lim : Tendsto a atTop (nhds z) := by
    rw [tendsto_pi_nhds]
    intro s
    exact tendsto_atTop_ciSup (fun m n hmn => ha_mono hmn s) (ha_bdd s)
  -- `z` is `T`-periodic.
  have hz_per : ϕ T z = z := by
    have hcont : Continuous (fun y => ϕ T y) := ϕ.continuous continuous_const continuous_id
    have h1 : Tendsto (fun n => ϕ T (a n)) atTop (nhds (ϕ T z)) := (hcont.tendsto z).comp ha_lim
    have h2 : (fun n => ϕ T (a n)) = fun n => a (n + 1) := by
      funext n
      dsimp [a]
      rw [← ϕ.map_add, succ_nsmul]
      congr 1; abel
    rw [h2] at h1
    have h3 : Tendsto (fun n => a (n + 1)) atTop (nhds z) :=
      ha_lim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h3
  -- `omegaLimit atTop ϕ {x₀} = {ϕ s z | s ∈ [0, T]}`.
  have hΩ_eq : omegaLimit atTop ϕ {x₀} = (fun s : ℝ≥0 => ϕ s z) '' Set.Icc 0 T := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu_top, hu_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hp
      -- Eventually `u k ≥ t₁`; write `u k = t₁ + n_k • T + r_k` with `r_k ∈ [0, T]`.
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hu_top (Filter.Ici_mem_atTop t₁))
      let n : ℕ → ℕ := fun k => Nat.floor (((u (k + K₀) - t₁ : ℝ≥0) : ℝ) / (T : ℝ))
      let r : ℕ → ℝ≥0 := fun k => (u (k + K₀) - t₁) - (n k) • T
      have hr_mem : ∀ k, r k ∈ Set.Icc 0 T := by
        intro k
        refine ⟨zero_le, ?_⟩
        have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
        have hlt := Nat.lt_floor_add_one (((u (k + K₀) - t₁ : ℝ≥0) : ℝ) / (T : ℝ))
        have hle1 : ((n k : ℕ) : ℝ) * (T : ℝ) ≤ ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) := by
          have := Nat.floor_le (div_nonneg (NNReal.coe_nonneg (u (k + K₀) - t₁)) hT0.le)
          exact (le_div_iff₀ hT0).mp this
        have hle2 : ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) ≤ ((n k : ℕ) : ℝ) * (T : ℝ) + (T : ℝ) := by
          have := (div_lt_iff₀ hT0).mp hlt
          linarith
        have hle1_nn : (n k) • T ≤ u (k + K₀) - t₁ := by
          exact_mod_cast (show ((n k • T : ℝ≥0) : ℝ) ≤ ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) by
            simpa [nsmul_eq_mul] using hle1)
        have hsub : ((r k : ℝ≥0) : ℝ) = ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) - ((n k : ℕ) : ℝ) * (T : ℝ) := by
          dsimp [r]
          rw [NNReal.coe_sub hle1_nn]
          simp [nsmul_eq_mul]
        exact_mod_cast (show ((r k : ℝ≥0) : ℝ) ≤ (T : ℝ) by linarith)
      have hu_decomp : ∀ k, u (k + K₀) = r k + (t₁ + (n k) • T) := by
        intro k
        have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
        have hle1 : (n k) • T ≤ u (k + K₀) - t₁ := by
          have := Nat.floor_le (div_nonneg (NNReal.coe_nonneg (u (k + K₀) - t₁)) hT0.le)
          have h := (le_div_iff₀ hT0).mp this
          exact_mod_cast (show ((n k • T : ℝ≥0) : ℝ) ≤ ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) by
            simpa [nsmul_eq_mul] using h)
        have hle2 : t₁ ≤ u (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
        dsimp [r]
        rw [add_comm t₁ _, ← add_assoc, tsub_add_cancel_of_le hle1, tsub_add_cancel_of_le hle2]
      have hn_top : Tendsto n atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
        obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
          (hu_top (Filter.Ici_mem_atTop (t₁ + M • T)))
        refine ⟨K₁, fun k hk => ?_⟩
        have h1 : t₁ + M • T ≤ u (k + K₀) := hK₁ (k + K₀) (le_trans hk (Nat.le_add_right k K₀))
        have h2 : M • T ≤ u (k + K₀) - t₁ := le_tsub_of_add_le_left h1
        have h3 : (M : ℝ) ≤ ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) / (T : ℝ) := by
          rw [le_div_iff₀ hT0]
          have h2' : ((M • T : ℝ≥0) : ℝ) ≤ ((u (k + K₀) - t₁ : ℝ≥0) : ℝ) := by exact_mod_cast h2
          simpa [nsmul_eq_mul] using h2'
        exact Nat.le_floor h3
      obtain ⟨s, hs_mem, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
      have hsub_u : Tendsto (fun k => ϕ (u (ψ k + K₀)) x₀) atTop (nhds p) :=
        hu_lim.comp ((tendsto_add_atTop_nat K₀).comp hψ_mono.tendsto_atTop)
      have hsub_a : Tendsto (fun k => a (n (ψ k))) atTop (nhds z) :=
        ha_lim.comp (hn_top.comp hψ_mono.tendsto_atTop)
      have hsub_prod : Tendsto (fun k => ϕ (r (ψ k)) (a (n (ψ k)))) atTop (nhds (ϕ s z)) :=
        ((ϕ.continuous continuous_fst continuous_snd).tendsto (s, z)).comp
          (hψ_lim.prodMk_nhds hsub_a)
      have heq_fn : (fun k => ϕ (u (ψ k + K₀)) x₀) = fun k => ϕ (r (ψ k)) (a (n (ψ k))) := by
        funext k
        dsimp [a]
        rw [hu_decomp (ψ k), ϕ.map_add]
      rw [heq_fn] at hsub_u
      exact ⟨s, hs_mem, tendsto_nhds_unique hsub_prod hsub_u⟩
    · rintro ⟨s, _, rfl⟩
      have hz_mem : z ∈ omegaLimit atTop ϕ {x₀} := mem_omegaLimit_of_seq_tendsto ϕ ht_top ha_lim
      exact mem_omegaLimit_map_of_mem ϕ hz_mem s
  exact ⟨z, hz_per, ha_lim, hΩ_eq⟩

/-- **No Strongly Ordered Pair on a Periodic Orbit.**
For any monotone semiflow `ϕ` and any `T`-periodic point `z` (`T > 0`), the periodic orbit
`{ϕ s z | s ∈ [0, T]}` contains no pair `p ≪ q`. -/
theorem not_stronglyBelow_on_periodicOrbit (ϕ : Flow ℝ≥0 (Concentration S))
    (hmono : CRNT.Monotone.IsMonotoneFlow ϕ) {z : Concentration S} {T : ℝ≥0}
    (hT : 0 < T) (hper : ϕ T z = z)
    {p q : Concentration S}
    (hp : p ∈ (fun s : ℝ≥0 => ϕ s z) '' Set.Icc 0 T)
    (hq : q ∈ (fun s : ℝ≥0 => ϕ s z) '' Set.Icc 0 T) :
    ¬ (p ≪ q) := by
  intro hpq
  obtain ⟨s₁, hs₁, rfl⟩ := hp
  obtain ⟨s₂, hs₂, rfl⟩ := hq
  -- Note `ϕ (k • T) (ϕ s₁ z) = ϕ s₁ z` for all `k : ℕ`.
  have hper_nat : ∀ k : ℕ, ϕ (k • T) z = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, add_comm, ϕ.map_add, ih, hper]
  have hp_per : ∀ k : ℕ, ϕ (k • T) (ϕ s₁ z) = ϕ s₁ z := fun k => by
    rw [← ϕ.map_add, add_comm, ϕ.map_add, hper_nat k]
  -- Write `ϕ s₂ z = ϕ τ (ϕ s₁ z)` for some `τ > 0`.
  have hτ_exists : ∃ τ : ℝ≥0, 0 < τ ∧ ϕ τ (ϕ s₁ z) = ϕ s₂ z := by
    by_cases h12 : s₁ < s₂
    · refine ⟨s₂ - s₁, tsub_pos_of_lt h12, ?_⟩
      rw [← ϕ.map_add, tsub_add_cancel_of_le h12.le]
    · have h21 : s₂ ≤ s₁ := not_lt.mp h12
      refine ⟨T + s₂ - s₁, ?_, ?_⟩
      · have hne : s₁ ≠ s₂ := fun h => hpq.ne (by rw [h])
        have hlt : s₂ < s₁ := lt_of_le_of_ne h21 hne.symm
        have hle : s₁ ≤ T := hs₁.2
        have : s₁ < T + s₂ := by
          have : (s₁ : ℝ) < (T : ℝ) + (s₂ : ℝ) := by
            have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
            have hs2 : (0 : ℝ) ≤ (s₂ : ℝ) := NNReal.coe_nonneg _
            have hlt' : (s₂ : ℝ) < (s₁ : ℝ) := by exact_mod_cast hlt
            have hle' : (s₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
            by_cases hs20 : (s₂ : ℝ) = 0
            · linarith [show (s₁ : ℝ) < (T : ℝ) by
                by_contra hge
                have hST : s₁ = T := le_antisymm hle (by exact_mod_cast not_lt.mp hge)
                have hS2 : s₂ = 0 := by exact_mod_cast hs20
                dsimp only at hpq
                rw [hST, hS2, hper] at hpq
                simp only [ϕ.map_zero, id_eq] at hpq
                exact hpq.irrefl]
            · have : (0 : ℝ) < (s₂ : ℝ) := lt_of_le_of_ne hs2 (Ne.symm hs20)
              linarith
          exact_mod_cast this
        exact tsub_pos_of_lt this
      · rw [← ϕ.map_add, tsub_add_cancel_of_le (le_trans hs₁.2 le_self_add), add_comm, ϕ.map_add,
          hper]
  obtain ⟨τ, hτ_pos, hτ_eq⟩ := hτ_exists
  set p := ϕ s₁ z
  have hstep : p ≪ ϕ τ p := hτ_eq.symm ▸ hpq
  have hpow_ge : ∀ d : ℕ, 1 ≤ d → ϕ τ p ≤ ϕ (d • τ) p := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · simp
      · have h1 : ϕ τ p ≤ ϕ (d • τ) p := ih hdpos
        have h2 : ϕ (d • τ) p ≤ ϕ (d • τ) (ϕ τ p) := hmono (d • τ) hstep.le
        have h3 : ϕ (d • τ) (ϕ τ p) = ϕ ((d + 1) • τ) p := by
          rw [← ϕ.map_add, succ_nsmul]
        exact h1.trans (h2.trans_eq h3)
  -- By Dirichlet pigeonhole, for every `M ≥ 1` there exist `d ≥ 1`, `k : ℕ`, and `r : ℝ`
  -- with `|r| < T / M` and `d * τ = k * T + r`.
  have hT_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have happrox : ∀ M : ℕ, 1 ≤ M →
      ∃ r : ℝ≥0, (r : ℝ) < (T : ℝ) / (M : ℝ) ∧ (ϕ τ p ≤ ϕ r p ∨ ϕ r (ϕ τ p) ≤ p) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let frac : ℕ → ℝ := fun i => ((i : ℝ) * (τ : ℝ)) - (Nat.floor (((i : ℝ) * (τ : ℝ)) / (T : ℝ)) : ℝ) * (T : ℝ)
    have hfrac_nonneg : ∀ i, 0 ≤ frac i := by
      intro i
      dsimp [frac]
      have := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg i) (NNReal.coe_nonneg τ)) hT_real.le)
      linarith [(le_div_iff₀ hT_real).mp this]
    have hfrac_lt : ∀ i, frac i < (T : ℝ) := by
      intro i
      dsimp [frac]
      have := Nat.lt_floor_add_one (((i : ℝ) * (τ : ℝ)) / (T : ℝ))
      linarith [(div_lt_iff₀ hT_real).mp this]
    let bin : Fin (M + 1) → Fin M := fun i =>
      ⟨Nat.floor (frac i.val * (M : ℝ) / (T : ℝ)), by
        have h1 : frac i.val * (M : ℝ) / (T : ℝ) < (M : ℝ) := by
          rw [div_lt_iff₀ hT_real, mul_comm (M : ℝ) (T : ℝ)]
          exact mul_lt_mul_of_pos_right (hfrac_lt i.val) hMpos
        exact Nat.floor_lt (div_nonneg (mul_nonneg (hfrac_nonneg i.val) hMpos.le) hT_real.le) |>.mpr h1⟩
    obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hbin.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
    have hsame_bin : |frac j.val - frac i.val| < (T : ℝ) / (M : ℝ) := by
      have hb : Nat.floor (frac i.val * (M : ℝ) / (T : ℝ)) =
          Nat.floor (frac j.val * (M : ℝ) / (T : ℝ)) := congrArg Fin.val hbin
      set m : ℕ := Nat.floor (frac i.val * (M : ℝ) / (T : ℝ))
      have hi1 : (m : ℝ) ≤ frac i.val * (M : ℝ) / (T : ℝ) :=
        Nat.floor_le (div_nonneg (mul_nonneg (hfrac_nonneg i.val) hMpos.le) hT_real.le)
      have hi2 : frac i.val * (M : ℝ) / (T : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (m : ℝ) ≤ frac j.val * (M : ℝ) / (T : ℝ) := by
        rw [hb]; exact Nat.floor_le (div_nonneg (mul_nonneg (hfrac_nonneg j.val) hMpos.le) hT_real.le)
      have hj2 : frac j.val * (M : ℝ) / (T : ℝ) < (m : ℝ) + 1 := by
        rw [hb]; exact Nat.lt_floor_add_one _
      have hdiff : |frac j.val * (M : ℝ) / (T : ℝ) - frac i.val * (M : ℝ) / (T : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hfac : frac j.val * (M : ℝ) / (T : ℝ) - frac i.val * (M : ℝ) / (T : ℝ) =
          (frac j.val - frac i.val) * ((M : ℝ) / (T : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_pos (div_pos hMpos hT_real)] at hdiff
      have hdiv : |frac j.val - frac i.val| < 1 / ((M : ℝ) / (T : ℝ)) :=
        (lt_div_iff₀ (div_pos hMpos hT_real)).mpr hdiff
      simpa [one_div_div] using hdiv
    let d : ℕ := j.val - i.val
    have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
    let ki : ℕ := Nat.floor (((i.val : ℝ) * (τ : ℝ)) / (T : ℝ))
    let kj : ℕ := Nat.floor (((j.val : ℝ) * (τ : ℝ)) / (T : ℝ))
    have hki_le_kj : ki ≤ kj := Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (NNReal.coe_nonneg τ)) hT_real.le)
    let k : ℕ := kj - ki
    have hrel : (d : ℝ) * (τ : ℝ) - (k : ℝ) * (T : ℝ) = frac j.val - frac i.val := by
      dsimp [d, k, frac]
      rw [Nat.cast_sub hlt.le, Nat.cast_sub hki_le_kj]
      ring
    by_cases hsign : 0 ≤ frac j.val - frac i.val
    · let r0 : ℝ≥0 := ⟨frac j.val - frac i.val, hsign⟩
      refine ⟨r0, ?_, Or.inl ?_⟩
      · change frac j.val - frac i.val < (T : ℝ) / (M : ℝ)
        rwa [abs_of_nonneg hsign] at hsame_bin
      · have heq_t : d • τ = r0 + k • T := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, nsmul_eq_mul, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_natCast]
          change (d : ℝ) * (τ : ℝ) = (frac j.val - frac i.val) + (k : ℝ) * (T : ℝ)
          linarith [hrel]
        have h1 := hpow_ge d hd
        rw [heq_t, ϕ.map_add, hp_per k] at h1
        exact h1
    · push Not at hsign
      have hpos_r : 0 ≤ frac i.val - frac j.val := by linarith
      let r0 : ℝ≥0 := ⟨frac i.val - frac j.val, hpos_r⟩
      refine ⟨r0, ?_, Or.inr ?_⟩
      · have habs : |frac j.val - frac i.val| = frac i.val - frac j.val := by
          rw [abs_of_neg hsign]; ring
        rw [habs] at hsame_bin
        exact hsame_bin
      · have heq_t : r0 + d • τ = k • T := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, nsmul_eq_mul, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_natCast]
          change (frac i.val - frac j.val) + (d : ℝ) * (τ : ℝ) = (k : ℝ) * (T : ℝ)
          linarith [hrel]
        have h1 : ϕ r0 (ϕ τ p) ≤ ϕ r0 (ϕ (d • τ) p) := hmono r0 (hpow_ge d hd)
        have h2 : ϕ r0 (ϕ (d • τ) p) = p := by
          rw [← ϕ.map_add, heq_t, hp_per k]
        rwa [h2] at h1
  -- Extract a sequence `r_n → 0` and pass to the limit in either `ϕ τ p ≤ ϕ r_n p` or
  -- `ϕ r_n (ϕ τ p) ≤ p`, obtaining `ϕ τ p ≤ p`, contradicting `p ≪ ϕ τ p`.
  choose r hr_lt hr_case using fun n : ℕ => happrox (n + 1) (Nat.succ_pos n)
  have hr_lim : Tendsto r atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    have h1 : (T : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
    have h3 : (T : ℝ) / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      nlinarith
    exact (hr_lt n).trans h3
  have hle_contra : ϕ τ p ≤ p := by
    by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, ϕ τ p ≤ ϕ (r n) p
    · intro s
      have hcont : Tendsto (fun n => ϕ (r n) p s) atTop (nhds (p s)) := by
        have h1 : Tendsto (fun n => ϕ (r n) p) atTop (nhds (ϕ 0 p)) :=
          ((ϕ.continuous continuous_id continuous_const).tendsto 0).comp hr_lim
        rw [ϕ.map_zero] at h1
        exact (tendsto_pi_nhds.mp h1) s
      by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcont (Iio_mem_nhds hgt))
      obtain ⟨n, hn, hle⟩ := hinf N
      exact not_lt_of_ge (hle s) (hN n hn)
    · push Not at hinf
      obtain ⟨N₀, hN₀⟩ := hinf
      have hright : ∀ n ≥ N₀, ϕ (r n) (ϕ τ p) ≤ p := fun n hn =>
        (hr_case n).resolve_left (hN₀ n hn)
      intro s
      have hcont : Tendsto (fun n => ϕ (r n) (ϕ τ p) s) atTop (nhds (ϕ τ p s)) := by
        have h1 : Tendsto (fun n => ϕ (r n) (ϕ τ p)) atTop (nhds (ϕ 0 (ϕ τ p))) :=
          ((ϕ.continuous continuous_id continuous_const).tendsto 0).comp hr_lim
        rw [ϕ.map_zero] at h1
        exact (tendsto_pi_nhds.mp h1) s
      exact le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => hright n hn s⟩)
  exact not_lt_of_ge (hle_contra (Classical.choice (inferInstance : Nonempty S)))
    (hstep.lt (Classical.choice (inferInstance : Nonempty S)))

/-- **Hirsch's Non-Ordering Principle (Hirsch 1982, Thm. 1.2.1).**
For any monotone semiflow `ϕ` and any compactly absorbed orbit, `omegaLimit atTop ϕ {x₀}`
contains no pair `p ≪ q`. -/
theorem nonOrdering_principle (ϕ : Flow ℝ≥0 (Concentration S))
    (hmono : CRNT.Monotone.IsMonotoneFlow ϕ) (x₀ : Concentration S)
    (K : Set (Concentration S)) (hK : IsCompact K)
    (habs : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x₀}) ⊆ K)
    {p q : Concentration S}
    (hp : p ∈ omegaLimit atTop ϕ {x₀}) (hq : q ∈ omegaLimit atTop ϕ {x₀}) :
    ¬ (p ≪ q) := by
  intro hpq
  obtain ⟨δ, hδ, hgap⟩ := hpq.gap
  -- Find `t₁ < t₂` with `dist (ϕ t₁ x₀) p < δ / 2` and `dist (ϕ t₂ x₀) q < δ / 2`.
  obtain ⟨u, hu_top, hu_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hp
  obtain ⟨v, hv_top, hv_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hq
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_lim) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hv_lim) (δ / 2) (half_pos hδ)
  set t₁ : ℝ≥0 := u N₁
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hv_top (Filter.Ioi_mem_atTop t₁))
  set t₂ : ℝ≥0 := v (max N₂ N₃)
  have ht : t₁ < t₂ := hN₃ _ (le_max_right _ _)
  have h1 : dist (ϕ t₁ x₀) p < δ / 2 := hN₁ N₁ le_rfl
  have h2 : dist (ϕ t₂ x₀) q < δ / 2 := hN₂ _ (le_max_left _ _)
  have hle : ϕ t₁ x₀ ≤ ϕ t₂ x₀ := by
    intro s
    have hs1 : |ϕ t₁ x₀ s - p s| < δ / 2 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp h1 s
    have hs2 : |ϕ t₂ x₀ s - q s| < δ / 2 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp h2 s
    have hgs := hgap s
    linarith [(abs_lt.mp hs1).2, (abs_lt.mp hs2).1]
  obtain ⟨z, hz_per, _, hΩ_eq⟩ :=
    omegaLimit_eq_periodicOrbit_of_le_orbit ϕ hmono x₀ K hK habs ht hle
  rw [hΩ_eq] at hp hq
  exact not_stronglyBelow_on_periodicOrbit ϕ hmono (tsub_pos_of_lt ht) hz_per hp hq hpq

/-- **Hirsch's Strong Non-Ordering Principle.**
For a strongly monotone semiflow `ϕ` and any compactly absorbed orbit, `omegaLimit atTop ϕ {x₀}`
contains no pair `p ≤ q` with `p ≠ q`. -/
theorem strong_nonOrdering_principle (ϕ : Flow ℝ≥0 (Concentration S))
    (hstrong : IsStronglyMonotoneFlow ϕ) (x₀ : Concentration S)
    (K : Set (Concentration S)) (hK : IsCompact K)
    (habs : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x₀}) ⊆ K)
    {p q : Concentration S}
    (hp : p ∈ omegaLimit atTop ϕ {x₀}) (hq : q ∈ omegaLimit atTop ϕ {x₀})
    (hle : p ≤ q) : p = q := by
  by_contra hne
  have hp1 : ϕ 1 p ∈ omegaLimit atTop ϕ {x₀} := mem_omegaLimit_map_of_mem ϕ hp 1
  have hq1 : ϕ 1 q ∈ omegaLimit atTop ϕ {x₀} := mem_omegaLimit_map_of_mem ϕ hq 1
  have hstr : ϕ 1 p ≪ ϕ 1 q := hstrong.2 p q hle hne 1 zero_lt_one
  exact nonOrdering_principle ϕ hstrong.1 x₀ K hK habs hp1 hq1 hstr

/-- **Strongly Monotone Convergence Criterion (Smith 1995, Thm. 1.2.1).**
If `ϕ` is strongly monotone, `x₀` is compactly absorbed, and `ϕ t₁ x₀ ≤ ϕ t₂ x₀` with
`ϕ t₁ x₀ ≠ ϕ t₂ x₀` and `t₁ < t₂`, then `ϕ t x₀` converges to an equilibrium `z` as `t → ∞`. -/
theorem tendsto_equilibrium_of_strictly_ordered_orbit (ϕ : Flow ℝ≥0 (Concentration S))
    (hstrong : IsStronglyMonotoneFlow ϕ) (x₀ : Concentration S)
    (K : Set (Concentration S)) (hK : IsCompact K)
    (habs : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x₀}) ⊆ K)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) (hle : ϕ t₁ x₀ ≤ ϕ t₂ x₀) (hne : ϕ t₁ x₀ ≠ ϕ t₂ x₀) :
    ∃ z : Concentration S, (∀ t : ℝ≥0, ϕ t z = z) ∧
      Tendsto (fun t : ℝ≥0 => ϕ t x₀) atTop (nhds z) := by
  obtain ⟨z, hz_per, ha_lim, hΩ_eq⟩ :=
    omegaLimit_eq_periodicOrbit_of_le_orbit ϕ hstrong.1 x₀ K hK habs ht hle
  set T : ℝ≥0 := t₂ - t₁
  -- Since `ϕ 1 (ϕ t₁ x₀) ≪ ϕ 1 (ϕ t₂ x₀)`, by continuity there is `δ > 0` such that
  -- `ϕ (1 + s) (ϕ t₁ x₀) ≤ ϕ 1 (ϕ t₂ x₀)` for all `s ∈ [0, δ]`.
  have hstr : ϕ 1 (ϕ t₁ x₀) ≪ ϕ 1 (ϕ t₂ x₀) := hstrong.2 _ _ hle hne 1 zero_lt_one
  obtain ⟨γ, hγ, hgap⟩ := hstr.gap
  have hcont0 : ContinuousAt (fun s : ℝ≥0 => ϕ s (ϕ 1 (ϕ t₁ x₀))) 0 :=
    (ϕ.continuous continuous_id continuous_const).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 γ hγ
  have hsmall_eq : ∀ s : ℝ≥0, (s : ℝ) < δ → ϕ s (ϕ 1 z) = ϕ 1 z := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
      exact hs
    have hball := hδ_ball hs_dist
    rw [ϕ.map_zero] at hball
    have hle_s : ϕ s (ϕ 1 (ϕ t₁ x₀)) ≤ ϕ 1 (ϕ t₂ x₀) := by
      intro i
      have hi : |ϕ s (ϕ 1 (ϕ t₁ x₀)) i - ϕ 1 (ϕ t₁ x₀) i| < γ := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hγ).mp hball i
      linarith [(abs_lt.mp hi).2, hgap i]
    -- Apply `ϕ (n • T)` and take `n → ∞` to obtain `ϕ s (ϕ 1 z) ≤ ϕ 1 z`.
    have hle_z : ϕ s (ϕ 1 z) ≤ ϕ 1 z := by
      intro i
      have h1 : ∀ n : ℕ, ϕ s (ϕ 1 (ϕ (t₁ + n • T) x₀)) i ≤ ϕ 1 (ϕ (t₁ + (n + 1) • T) x₀) i := by
        intro n
        have hstep := hstrong.1 (n • T) hle_s
        have hL : ϕ (n • T) (ϕ s (ϕ 1 (ϕ t₁ x₀))) = ϕ s (ϕ 1 (ϕ (t₁ + n • T) x₀)) := by
          simp only [← ϕ.map_add]; congr 1; abel
        have hR : ϕ (n • T) (ϕ 1 (ϕ t₂ x₀)) = ϕ 1 (ϕ (t₁ + (n + 1) • T) x₀) := by
          simp only [← ϕ.map_add, succ_nsmul]
          congr 1
          have ht₂ : t₁ + T = t₂ := add_tsub_cancel_of_le ht.le
          calc n • T + (1 + t₂) = 1 + (t₁ + T + n • T) := by rw [ht₂]; abel
            _ = 1 + (t₁ + (n • T + T)) := by abel
        rw [hL, hR] at hstep
        exact hstep i
      have hlimL : Tendsto (fun n : ℕ => ϕ s (ϕ 1 (ϕ (t₁ + n • T) x₀)) i) atTop
          (nhds (ϕ s (ϕ 1 z) i)) := by
        have hc : Continuous (fun y => ϕ s (ϕ 1 y)) :=
          (ϕ.continuous continuous_const continuous_id).comp
            (ϕ.continuous continuous_const continuous_id)
        exact (tendsto_pi_nhds.mp ((hc.tendsto z).comp ha_lim)) i
      have hlimR : Tendsto (fun n : ℕ => ϕ 1 (ϕ (t₁ + (n + 1) • T) x₀) i) atTop
          (nhds (ϕ 1 z i)) := by
        have hc : Continuous (fun y => ϕ 1 y) := ϕ.continuous continuous_const continuous_id
        exact (tendsto_pi_nhds.mp ((hc.tendsto z).comp (ha_lim.comp (tendsto_add_atTop_nat 1)))) i
      exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall h1)
    have hz_mem : z ∈ omegaLimit atTop ϕ {x₀} := by
      rw [hΩ_eq]; exact ⟨0, ⟨le_rfl, zero_le⟩, congrFun ϕ.map_zero z⟩
    have hz1_mem : ϕ 1 z ∈ omegaLimit atTop ϕ {x₀} := mem_omegaLimit_map_of_mem ϕ hz_mem 1
    have hzs_mem : ϕ s (ϕ 1 z) ∈ omegaLimit atTop ϕ {x₀} := mem_omegaLimit_map_of_mem ϕ hz1_mem s
    exact strong_nonOrdering_principle ϕ hstrong x₀ K hK habs hzs_mem hz1_mem hle_z
  -- Extend `ϕ s (ϕ 1 z) = ϕ 1 z` from `s < δ` to all `t : ℝ≥0`.
  have hz1_eq : ∀ t : ℝ≥0, ϕ t (ϕ 1 z) = ϕ 1 z := by
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (δ / 2))
    have hstep_lt : ((t / (m + 1 : ℕ) : ℝ≥0) : ℝ) < δ := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : (t : ℝ) < (m : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hm
      have h2 : (t : ℝ) < δ * ((m + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [NNReal.coe_nonneg t]
      simpa using (div_lt_iff₀ hm1).mpr h2
    have hiter : ∀ k : ℕ, ϕ (k • (t / (m + 1 : ℕ))) (ϕ 1 z) = ϕ 1 z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, add_comm, ϕ.map_add, ih, hsmall_eq _ hstep_lt]
    have ht_eq : (m + 1) • (t / (m + 1 : ℕ)) = t := by
      apply NNReal.coe_injective
      simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
      exact mul_div_cancel₀ _ (by positivity)
    have h := hiter (m + 1)
    rwa [ht_eq] at h
  -- Since `z ∈ ω(x₀)` is `T`-periodic, `ϕ 1 z` is an equilibrium and `ω(x₀) = {ϕ 1 z}`.
  set e := ϕ 1 z
  have hΩ_singleton : omegaLimit atTop ϕ {x₀} = {e} := by
    ext y
    constructor
    · intro hy
      rw [hΩ_eq] at hy
      obtain ⟨s, _, rfl⟩ := hy
      -- `ϕ s z = ϕ s (ϕ (k • T) z)` for large `k` with `k • T ≥ 1`.
      have hT_pos : 0 < T := tsub_pos_of_lt ht
      obtain ⟨k, hk⟩ := exists_nat_ge (1 / (T : ℝ))
      have hk1 : (1 : ℝ≥0) ≤ k • T := by
        have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
        have h1 : (1 : ℝ) ≤ (k : ℝ) * (T : ℝ) := (div_le_iff₀ hT0).mp hk
        exact_mod_cast (show ((1 : ℝ≥0) : ℝ) ≤ ((k • T : ℝ≥0) : ℝ) by simpa [nsmul_eq_mul] using h1)
      have hper_all : ∀ m : ℕ, ϕ (m • T) z = z := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [succ_nsmul, add_comm, ϕ.map_add, ih, hz_per]
      have hper_k : ϕ (k • T) z = z := hper_all k
      have h1 : ϕ s z = ϕ (s + (k • T - 1)) e := by
        dsimp [e]
        rw [← ϕ.map_add, add_assoc, tsub_add_cancel_of_le hk1, ϕ.map_add, hper_k]
      change ϕ s z ∈ {e}
      rw [h1, hz1_eq]
      rfl
    · rintro rfl
      have hz_mem : z ∈ omegaLimit atTop ϕ {x₀} := by
        rw [hΩ_eq]; exact ⟨0, ⟨le_rfl, zero_le⟩, congrFun ϕ.map_zero z⟩
      exact mem_omegaLimit_map_of_mem ϕ hz_mem 1
  -- Compactness + singleton ω-limit set gives convergence `ϕ t x₀ → e`.
  refine ⟨e, hz1_eq, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hv, hvK⟩ := habs
  obtain ⟨t₀, ht₀⟩ := Filter.mem_atTop_sets.mp hv
  have hfreq : ∀ n : ℕ, ∃ t : ℝ≥0, max (n : ℝ≥0) t₀ ≤ t ∧ ε ≤ dist (ϕ t x₀) e :=
    fun n => hnot (max (n : ℝ≥0) t₀)
  choose t ht_ge ht_far using hfreq
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := exists_nat_ge (b : ℝ)
      refine ⟨N, fun n hn => ?_⟩
      have hb : b ≤ (n : ℝ≥0) := by exact_mod_cast hN.trans (Nat.cast_le.mpr hn)
      exact hb.trans ((le_max_left _ _).trans (ht_ge n))
  have ht_K : ∀ n, ϕ (t n) x₀ ∈ K := fun n =>
    hvK (subset_closure ⟨t n, ht₀ _ ((le_max_right _ _).trans (ht_ge n)), x₀, rfl, rfl⟩)
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq ht_K
  have hy_mem : y ∈ omegaLimit atTop ϕ {x₀} :=
    mem_omegaLimit_of_seq_tendsto ϕ (ht_top.comp hψ_mono.tendsto_atTop) hψ_lim
  rw [hΩ_singleton, mem_singleton_iff] at hy_mem
  subst hy_mem
  have h0 : ε ≤ 0 :=
    ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp hψ_lim)
      (Filter.Eventually.of_forall fun n => ht_far (ψ n))
  linarith

/-- **Hirsch's Intersection-Equilibrium Theorem (Hirsch 1985).**
For a strongly monotone semiflow `ϕ`, if `x ≤ y` with `x ≠ y` and both orbits are compactly
absorbed, then every point `z ∈ omegaLimit atTop ϕ {x} ∩ omegaLimit atTop ϕ {y}` is an
equilibrium (`∀ t : ℝ≥0, ϕ t z = z`). -/
theorem omegaLimit_inter_subset_equilibria (ϕ : Flow ℝ≥0 (Concentration S))
    (hstrong : IsStronglyMonotoneFlow ϕ) {x y : Concentration S} (hxy : x ≤ y) (hne : x ≠ y)
    (Kx Ky : Set (Concentration S)) (hKx : IsCompact Kx) (hKy : IsCompact Ky)
    (habsx : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x}) ⊆ Kx)
    (habsy : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {y}) ⊆ Ky)
    {z : Concentration S}
    (hzx : z ∈ omegaLimit atTop ϕ {x}) (hzy : z ∈ omegaLimit atTop ϕ {y}) :
    ∀ t : ℝ≥0, ϕ t z = z := by
  -- Step 1: Extract `u n → ∞` with `ϕ (u n) x → z` and `ϕ (u n) y → z`.
  obtain ⟨u, hu_top, hu_limx⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hzx
  rcases habsy with ⟨vy, hvy, hvyK⟩
  have habsy' : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {y}) ⊆ Ky := ⟨vy, hvy, hvyK⟩
  obtain ⟨ty₀, hty₀⟩ := Filter.mem_atTop_sets.mp hvy
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hu_top (Filter.Ici_mem_atTop (max ty₀ 1)))
  have huy_K : ∀ n, ϕ (u (n + N₀)) y ∈ Ky := fun n =>
    hvyK (subset_closure ⟨u (n + N₀),
      hty₀ _ (le_trans (le_max_left _ _) (hN₀ (n + N₀) (Nat.le_add_left N₀ n))), y, rfl, rfl⟩)
  obtain ⟨w, _, ψ, hψ_mono, hψ_limy⟩ := hKy.tendsto_subseq huy_K
  let tseq : ℕ → ℝ≥0 := fun n => u (ψ n + N₀)
  have ht_top : Tendsto tseq atTop atTop :=
    hu_top.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
  have ht_ge1 : ∀ n, (1 : ℝ≥0) ≤ tseq n := fun n =>
    le_trans (le_max_right _ _) (hN₀ (ψ n + N₀) (Nat.le_add_left N₀ (ψ n)))
  have ht_limx : Tendsto (fun n => ϕ (tseq n) x) atTop (nhds z) :=
    hu_limx.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
  have ht_limy : Tendsto (fun n => ϕ (tseq n) y) atTop (nhds w) := hψ_limy
  have hw_mem : w ∈ omegaLimit atTop ϕ {y} := mem_omegaLimit_of_seq_tendsto ϕ ht_top ht_limy
  have hzw : z ≤ w := fun s =>
    le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp ht_limx) s) ((tendsto_pi_nhds.mp ht_limy) s)
      (Filter.Eventually.of_forall fun n => hstrong.1 (tseq n) hxy s)
  have hzw_eq : z = w :=
    strong_nonOrdering_principle ϕ hstrong y Ky hKy habsy' hzy hw_mem hzw
  subst hzw_eq
  -- Step 2: `ϕ 1 x ≪ ϕ 1 y` gives `δ > 0` such that `ϕ (1 + s) x ≤ ϕ 1 y` for `s < δ`.
  have hstr : ϕ 1 x ≪ ϕ 1 y := hstrong.2 x y hxy hne 1 zero_lt_one
  obtain ⟨γ, hγ, hgap⟩ := hstr.gap
  have hcont0 : ContinuousAt (fun s : ℝ≥0 => ϕ s (ϕ 1 x)) 0 :=
    (ϕ.continuous continuous_id continuous_const).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 γ hγ
  have hsmall_eq : ∀ s : ℝ≥0, (s : ℝ) < δ → ϕ s z = z := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
      exact hs
    have hball := hδ_ball hs_dist
    rw [ϕ.map_zero] at hball
    have hle_s : ϕ s (ϕ 1 x) ≤ ϕ 1 y := by
      intro i
      have hi : |ϕ s (ϕ 1 x) i - ϕ 1 x i| < γ := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hγ).mp hball i
      linarith [(abs_lt.mp hi).2, hgap i]
    -- Apply `ϕ (tseq n - 1)` and let `n → ∞` to obtain `ϕ s z ≤ z`.
    have hle_z : ϕ s z ≤ z := by
      intro i
      have h1 : ∀ n, ϕ s (ϕ (tseq n) x) i ≤ ϕ (tseq n) y i := by
        intro n
        have hstep := hstrong.1 (tseq n - 1) hle_s
        have hL : ϕ (tseq n - 1) (ϕ s (ϕ 1 x)) = ϕ s (ϕ (tseq n) x) := by
          simp only [← ϕ.map_add]
          congr 1
          calc tseq n - 1 + (s + 1) = s + (tseq n - 1 + 1) := by rw [add_left_comm]
            _ = s + tseq n := by rw [tsub_add_cancel_of_le (ht_ge1 n)]
        have hR : ϕ (tseq n - 1) (ϕ 1 y) = ϕ (tseq n) y := by
          rw [← ϕ.map_add, tsub_add_cancel_of_le (ht_ge1 n)]
        rw [hL, hR] at hstep
        exact hstep i
      have hlimL : Tendsto (fun n => ϕ s (ϕ (tseq n) x) i) atTop (nhds (ϕ s z i)) := by
        have hc : Continuous (fun v => ϕ s v) := ϕ.continuous continuous_const continuous_id
        exact (tendsto_pi_nhds.mp ((hc.tendsto z).comp ht_limx)) i
      exact le_of_tendsto_of_tendsto hlimL ((tendsto_pi_nhds.mp ht_limy) i)
        (Filter.Eventually.of_forall h1)
    have hsz_mem : ϕ s z ∈ omegaLimit atTop ϕ {x} := mem_omegaLimit_map_of_mem ϕ hzx s
    exact strong_nonOrdering_principle ϕ hstrong x Kx hKx habsx hsz_mem hzx hle_z
  -- Step 3: Extend from `s < δ` to all `t : ℝ≥0`.
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (δ / 2))
  have hstep_lt : ((t / (m + 1 : ℕ) : ℝ≥0) : ℝ) < δ := by
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 : (t : ℝ) < (m : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hm
    have h2 : (t : ℝ) < δ * ((m + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [NNReal.coe_nonneg t]
    simpa using (div_lt_iff₀ hm1).mpr h2
  have hiter : ∀ k : ℕ, ϕ (k • (t / (m + 1 : ℕ))) z = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, add_comm, ϕ.map_add, ih, hsmall_eq _ hstep_lt]
  have ht_eq : (m + 1) • (t / (m + 1 : ℕ)) = t := by
    apply NNReal.coe_injective
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
    exact mul_div_cancel₀ _ (by positivity)
  have h := hiter (m + 1)
  rwa [ht_eq] at h

/-- **Order-separation corollary of Hirsch's Intersection-Equilibrium Theorem.**
If `ϕ` is strongly monotone, `x ≤ y` with `x ≠ y`, both orbits are compactly absorbed, and
`p ∈ ω(x)`, `q ∈ ω(y)` satisfy `q ≤ p`, then `p = q` and `p` is an equilibrium! -/
theorem omegaLimit_le_implies_eq_and_equilibrium (ϕ : Flow ℝ≥0 (Concentration S))
    (hstrong : IsStronglyMonotoneFlow ϕ) {x y : Concentration S} (hxy : x ≤ y) (hne : x ≠ y)
    (Kx Ky : Set (Concentration S)) (hKx : IsCompact Kx) (hKy : IsCompact Ky)
    (habsx : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x}) ⊆ Kx)
    (habsy : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {y}) ⊆ Ky)
    {p q : Concentration S}
    (hp : p ∈ omegaLimit atTop ϕ {x}) (hq : q ∈ omegaLimit atTop ϕ {y})
    (hqp : q ≤ p) :
    p = q ∧ ∀ t : ℝ≥0, ϕ t p = p := by
  -- Extract `u n → ∞` with `ϕ (u n) y → q` and `ϕ (u n) x → p' ∈ ω(x)`, giving `p' ≤ q ≤ p`.
  obtain ⟨u, hu_top, hu_limy⟩ := exists_seq_tendsto_of_mem_omegaLimit ϕ hq
  rcases habsx with ⟨vx, hvx, hvxK⟩
  have habsx' : ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x}) ⊆ Kx := ⟨vx, hvx, hvxK⟩
  obtain ⟨tx₀, htx₀⟩ := Filter.mem_atTop_sets.mp hvx
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hu_top (Filter.Ici_mem_atTop tx₀))
  have hux_K : ∀ n, ϕ (u (n + N₀)) x ∈ Kx := fun n =>
    hvxK (subset_closure ⟨u (n + N₀),
      htx₀ _ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)), x, rfl, rfl⟩)
  obtain ⟨p', _, ψ, hψ_mono, hψ_limx⟩ := hKx.tendsto_subseq hux_K
  have hp'_mem : p' ∈ omegaLimit atTop ϕ {x} :=
    mem_omegaLimit_of_seq_tendsto ϕ
      (hu_top.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)) hψ_limx
  have hp'q : p' ≤ q := fun s =>
    le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hψ_limx) s)
      ((tendsto_pi_nhds.mp (hu_limy.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop))) s)
      (Filter.Eventually.of_forall fun n => hstrong.1 (u (ψ n + N₀)) hxy s)
  have hp'p : p' = p :=
    strong_nonOrdering_principle ϕ hstrong x Kx hKx habsx' hp'_mem hp (hp'q.trans hqp)
  have hpq : p = q := le_antisymm (hp'p ▸ hp'q) hqp
  refine ⟨hpq, ?_⟩
  exact omegaLimit_inter_subset_equilibria ϕ hstrong hxy hne Kx Ky hKx hKy habsx' habsy hp
    (hpq ▸ hq)

/-- **Hirsch's Nonexistence of Attracting Periodic Orbits.**
For a strongly monotone semiflow `ϕ`, the basin of attraction of any ω-limit set `Ω` containing a
non-equilibrium point `z` (`∃ t, ϕ t z ≠ z`) cannot contain two ordered points `x ≤ y` with
`x ≠ y` (whose orbits are compactly absorbed). In particular, the basin has **empty interior**. -/
theorem interior_basin_nonEquilibrium_empty (ϕ : Flow ℝ≥0 (Concentration S))
    (hstrong : IsStronglyMonotoneFlow ϕ) (Ω : Set (Concentration S))
    {z : Concentration S} (hzΩ : z ∈ Ω) (hz_notEq : ∃ t : ℝ≥0, ϕ t z ≠ z) :
    interior {x : Concentration S | omegaLimit atTop ϕ {x} = Ω ∧
      ∃ K : Set (Concentration S), IsCompact K ∧
        ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x}) ⊆ K} = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  let y : Concentration S := fun s => x s + ε / 2
  have hxy : x ≤ y := fun s => by dsimp [y]; linarith
  have hne : x ≠ y := fun h => by
    have h0 := congrFun h (Classical.choice (inferInstance : Nonempty S))
    dsimp [y] at h0
    linarith
  have hx_mem := hball (Metric.mem_ball_self hε)
  have hy_mem : y ∈ {x : Concentration S | omegaLimit atTop ϕ {x} = Ω ∧
      ∃ K : Set (Concentration S), IsCompact K ∧
        ∃ v ∈ (atTop : Filter ℝ≥0), closure (Set.image2 ϕ v {x}) ⊆ K} := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro s
    rw [Real.dist_eq]
    dsimp [y]
    rw [show x s + ε / 2 - x s = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨hΩx, Kx, hKx, habsx⟩ := hx_mem
  obtain ⟨hΩy, Ky, hKy, habsy⟩ := hy_mem
  have hzeq := omegaLimit_inter_subset_equilibria ϕ hstrong hxy hne Kx Ky hKx hKy habsx habsy
    (hΩx.symm ▸ hzΩ) (hΩy.symm ▸ hzΩ)
  obtain ⟨t, ht⟩ := hz_notEq
  exact ht (hzeq t)

end HirschMonotone

end CRNT
