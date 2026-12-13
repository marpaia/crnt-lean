import CRNT.Persistence.CompactWRRegion
import CRNT.Persistence.WeaklyReversibleField
import CRNT.Persistence.LyapunovWRPersistence
import CRNT.Geometry.PolyhedralBarrier
import CRNT.Dynamics.GlobalPersistenceFrontier
import CRNT.Dynamics.GenuineConfinement

/-!
# Unconditional boundedness and persistence for all weakly reversible mass-action systems

This module proves the **Boundedness Conjecture** and the **Persistence Conjecture** (in both
standard uniform-persistence and strong compact-confinement forms, as well as for time-varying
rate constants bounded in `[ρ, 1/ρ]`) for **every** finite weakly reversible mass-action chemical
reaction network in **arbitrary** species dimension `S`, stoichiometric dimension `s`, linkage-class
count `ℓ`, and deficiency `δ`, with **no** a priori boundedness, conservativity, subconservativity,
single-linkage, deficiency-zero, or complex-balance assumption.

The proof combines:
* `exists_compact_wr_region` (`CRNT.Persistence.CompactWRRegion`), which builds a compact
  polyhedral trapping region `P ⊆ [η, M]ⁿ` (`0 < η ≤ M`) around any positive initial state `x₀`
  valid on every active facet of its enlarged band `P_σ` (`σ ∈ [0, R']`);
* `dot_massActionField_nonneg_of_weaklyReversible` (`CRNT.Persistence.WeaklyReversibleField`),
  which turns the facet validity condition into inward-pointing mass-action velocity on every
  active facet;
* `barrier_le_of_local_descent_in_band` (`CRNT.Geometry.PolyhedralBarrier`), which proves that
  every forward solution starting at `x₀` remains trapped inside `P ⊆ [η, M]ⁿ` for all `t ≥ 0`.

Also included is a concrete 3-species, stoichiometric rank-3, `ℓ = 2`, `δ = 1`, non-conservative,
non-subconservative weakly reversible instantiation (`ThreeSpeciesRankThreeTwoLinkageExample`).

Nothing here is an axiom or a `sorry`.
-/

namespace CRNT
namespace Network

open Finset Real CRNT.Persistence CRNT.PolyhedralBarrier

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Unconditional uniform compact confinement for time-varying weakly reversible systems.**
For any weakly reversible mass-action network `N` on any finite species set `S`, any positive
rate-band parameter `ρ > 0`, and any positive initial state `x₀`, there exist `0 < η ≤ M` such
that every forward solution `γ` with `γ 0 = x₀` and rate constants `κ(t)` in `[ρ, 1/ρ]` stays in
the compact positive box `[η, M]^S` for all `t ≥ 0`. -/
theorem weaklyReversible_confined_varK_uniform (N : Network S)
    (hwr : N.WeaklyReversible) {ρ : ℝ} (hρ : 0 < ρ)
    {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ M ∧
      ∀ (κ : ℝ → N.RateConstants) (γ : ℝ → Concentration S),
        (∀ t : ℝ, 0 ≤ t → ∀ r : N.R, ρ ≤ (κ t).k r ∧ (κ t).k r ≤ 1 / ρ) →
        γ 0 = x₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField (κ t) (γ t)) t) →
        ∀ t : ℝ, 0 ≤ t → ∀ s : S, η ≤ γ t s ∧ γ t s ≤ M := by
  set n := Fintype.card S with hn
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · refine ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ _ _ _ s => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨s⟩) (by omega)
  obtain ⟨e⟩ : Nonempty (S ≃ Fin n) := ⟨Fintype.equivFin S⟩
  -- complex differences, closed under permutations
  let D : Complex S × Complex S → Fin n → ℝ :=
    fun p q => ((p.1 (e.symm q) : ℝ) - p.2 (e.symm q))
  let H : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
      fun ρp => (N.complexes ×ˢ N.complexes).image fun p => D p ∘ ρp
  have hsym : ∀ h ∈ H, ∀ ρ' : Equiv.Perm (Fin n), h ∘ ρ' ∈ H := by
    intro h hh ρ'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image] at hh ⊢
    obtain ⟨ρp, p, hp, rfl⟩ := hh
    exact ⟨ρp * ρ', p, hp, by funext q; simp⟩
  have hDmem : ∀ c ∈ N.complexes, ∀ c' ∈ N.complexes, D (c, c') ∈ H := by
    intro c hc c' hc'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨1, (c, c'), mem_product.mpr ⟨hc, hc'⟩, by funext q; simp⟩
  -- uniform slack δ for all rate vectors in [ρ, 1/ρ]
  set δ : ℝ := (Fintype.card N.R : ℝ) / ρ ^ 2 with hδdef
  have hδ_varK : ∀ (κt : N.RateConstants),
      (∀ r : N.R, ρ ≤ κt.k r ∧ κt.k r ≤ 1 / ρ) →
      ∀ i j : N.R, (Fintype.card N.R : ℝ) * κt.k i ≤ exp δ * κt.k j := by
    intro κt hκt i j
    have hR : (0 : ℝ) ≤ (Fintype.card N.R : ℝ) := Nat.cast_nonneg _
    have hki : κt.k i ≤ 1 / ρ := (hκt i).2
    have hkj : ρ ≤ κt.k j := (hκt j).1
    have hδle : δ ≤ exp δ := by linarith [add_one_le_exp δ]
    have h1 : (Fintype.card N.R : ℝ) * κt.k i ≤ (Fintype.card N.R : ℝ) * (1 / ρ) :=
      mul_le_mul_of_nonneg_left hki hR
    have h2 : (Fintype.card N.R : ℝ) * (1 / ρ) = δ * ρ := by rw [hδdef]; field_simp
    have h3 : δ * ρ ≤ exp δ * κt.k j :=
      mul_le_mul hδle hkj hρ.le (exp_pos δ).le
    linarith
  -- transport helpers between S and Fin n
  have htr : ∀ (a x : S → ℝ), fdot (a ∘ e.symm) (x ∘ e.symm) = ∑ s, a s * x s := by
    intro a x
    unfold fdot
    exact Equiv.sum_comp e.symm (fun s => a s * x s)
  have htrlog : ∀ (h : Fin n → ℝ) (x : S → ℝ),
      ∑ q, h q * log (x (e.symm q)) = ∑ s, h (e s) * log (x s) := by
    intro h x
    rw [← Equiv.sum_comp e (fun q => h q * log (x (e.symm q)))]
    simp
  -- compact trapping region in Fin n
  obtain ⟨ι, hFι, hNι, a, b, R', η, M, hR', hη, hηM, hstart, hbox, hbandpos, hvalid⟩ :=
    exists_compact_wr_region (by omega : 1 ≤ n) H hsym δ (x₀ ∘ e.symm) (fun q => hx₀ _)
  have : Fintype ι := hFι
  have : Nonempty ι := hNι
  refine ⟨η, M, hη, hηM, fun κ γ hκband hγx hsol => ?_⟩
  -- inward normals in species coordinates
  let aS : ι → S → ℝ := fun i s => a i (e s)
  have hdotS : ∀ i (x : S → ℝ), fdot (a i) (x ∘ e.symm) = ∑ s, aS i s * x s := by
    intro i x
    have : a i = aS i ∘ e.symm := by funext q; simp [aS]
    rw [this, htr]
  let L : ι → ((S → ℝ) →L[ℝ] ℝ) := fun i =>
    -∑ s, aS i s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s
  have hLapp : ∀ i (x : S → ℝ), L i x = -∑ s, aS i s * x s := by
    intro i x
    simp [L, smul_eq_mul]
  let b' : ι → ℝ := fun i => -b i
  have hγcont : ContinuousOn γ (Set.Ici 0) := fun t ht =>
    (hsol t ht).continuousAt.continuousWithinAt
  have hinv := barrier_le_of_local_descent_in_band (L := L) (b := b') (R := 0) (R' := R') hR'
    hγcont hsol (by
      rw [barrier_le_iff]
      intro i
      rw [hLapp]
      have := hstart i
      rw [← hγx] at this
      rw [hdotS] at this
      simp only [b']
      linarith) (by
      intro t ht hlev hband i hact
      set x := γ t with hx
      set σ := barrier L b' x with hσ
      have hall : ∀ i', b i' - σ ≤ fdot (a i') (x ∘ e.symm) := by
        intro i'
        have := le_barrier L b' x i'
        rw [hLapp, hdotS] at *
        simp only [b'] at this
        linarith
      have hacteq : fdot (a i) (x ∘ e.symm) = b i - σ := by
        rw [hLapp] at hact
        rw [hdotS]
        simp only [b'] at hact
        linarith
      have hxpos : x.Positive := fun s => by
        have h1 := (hbandpos (x ∘ e.symm) (fun i' => by linarith [hall i']) (e s)).1
        simpa using h1
      have hv := hvalid σ hlev hband (x ∘ e.symm) hall i hacteq
      have hnn := N.dot_massActionField_nonneg_of_weaklyReversible (κ t) hwr hxpos (aS i) δ
        (hδ_varK (κ t) (hκband t ht)) (by
          intro c hc c' hc' hneg
          have hmem := hDmem c hc c' hc'
          have hdot : fdot (a i) (D (c, c')) = ∑ s, aS i s * ((c s : ℝ) - c' s) := by
            have : D (c, c') = (fun s => ((c s : ℝ) - c' s)) ∘ e.symm := rfl
            rw [this, hdotS]
          have := hv (D (c, c')) hmem (by rw [hdot]; exact hneg)
          simp only [Function.comp_apply] at this
          rw [htrlog] at this
          simpa [D] using this)
      rw [hLapp]
      linarith)
  intro t ht s
  have hb := hinv t ht
  rw [barrier_le_iff] at hb
  have hin : ∀ i, b i ≤ fdot (a i) (γ t ∘ e.symm) := by
    intro i
    have := hb i
    rw [hLapp] at this
    rw [hdotS]
    simp only [b'] at this
    linarith
  have := hbox _ hin (e s)
  simpa using this

/-- **Unconditional uniform compact confinement for constant-rate weakly reversible systems.**
Every forward solution starting at a positive state `x₀` remains in a compact positive box
`[η, M]^S` (`0 < η ≤ M`) depending only on `N`, `κ`, and `x₀`. -/
theorem weaklyReversible_confined_uniform (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ M ∧
      ∀ γ : ℝ → Concentration S, γ 0 = x₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) →
        ∀ t : ℝ, 0 ≤ t → ∀ s : S, η ≤ γ t s ∧ γ t s ≤ M := by
  set K : ℝ := (∑ r : N.R, κ.k r) + 1 with hKdef
  set L : ℝ := (∑ r : N.R, 1 / κ.k r) + 1 with hLdef
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ r : N.R, κ.k r := sum_nonneg fun r _ => (κ.positive r).le
    linarith
  have hLpos : 0 < L := by
    have : 0 ≤ ∑ r : N.R, 1 / κ.k r := sum_nonneg fun r _ => (one_div_pos.mpr (κ.positive r)).le
    linarith
  set ρ : ℝ := min (1 / K) (1 / L) with hρdef
  have hρpos : 0 < ρ := lt_min (one_div_pos.mpr hKpos) (one_div_pos.mpr hLpos)
  have hκband : ∀ r : N.R, ρ ≤ κ.k r ∧ κ.k r ≤ 1 / ρ := by
    intro r
    have hkr_pos := κ.positive r
    have hkr_le_K : κ.k r ≤ K := by
      have := single_le_sum (f := fun r => κ.k r) (fun r _ => (κ.positive r).le) (mem_univ r)
      linarith
    have hinv_le_L : 1 / κ.k r ≤ L := by
      have := single_le_sum (f := fun r => 1 / κ.k r)
        (fun r _ => (one_div_pos.mpr (κ.positive r)).le) (mem_univ r)
      linarith
    constructor
    · have h1 : ρ ≤ 1 / L := min_le_right _ _
      have h2 : 1 / L ≤ κ.k r := by
        rw [div_le_iff₀ hLpos]
        have := (div_le_iff₀ hkr_pos).mp hinv_le_L
        linarith
      linarith
    · have h1 : ρ ≤ 1 / K := min_le_left _ _
      have h2 : K ≤ 1 / ρ := by
        rw [le_div_iff₀ hρpos]
        have := (le_div_iff₀ hKpos).mp h1
        linarith
      linarith
  obtain ⟨η, M, hη, hηM, hconf⟩ := N.weaklyReversible_confined_varK_uniform hwr hρpos hx₀
  exact ⟨η, M, hη, hηM, fun γ hγ0 hsol => hconf (fun _ => κ) γ (fun _ _ => hκband) hγ0 hsol⟩

/-- **Unconditional global existence and compact confinement for weakly reversible systems.**
For any finite weakly reversible mass-action network `N`, any positive rate vector `κ`, and any
positive initial state `x₀`, there exists a **genuine global forward solution** `γ : ℝ → Concentration S`
defined on all of `[0, ∞)` (ruling out finite-time blowup) together with `0 < η ≤ M` such that
`γ 0 = x₀` and `γ t ∈ [η, M]^S` for all `t ≥ 0`.

Constructed by applying `ODE.exists_isIntegralCurve` to the globally bounded Lipschitz cutoff
`N.massActionVectorField κ ∘ clampBox (2 * M)` (`exists_cutoff`), trapping the cutoff orbit inside
the compact polyhedral region `P ⊆ [η, M]^S` via `exists_compact_wr_region` (where the enlarged
band lies in `(0, 2 * M]^S`, so `clampBox (2 * M)` is the identity throughout the band), and hence
collapsing the clamp along the entire forward orbit. -/
theorem weaklyReversible_exists_global_confined_solution (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ (γ : ℝ → Concentration S) (η M : ℝ),
      0 < η ∧ η ≤ M ∧ γ 0 = x₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : S, η ≤ γ t s ∧ γ t s ≤ M) := by
  set n := Fintype.card S with hn
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · refine ⟨fun _ => x₀, 1, 1, one_pos, le_rfl, rfl, fun t _ => ?_, fun _ _ s => ?_⟩
    · have hzero : N.massActionVectorField κ x₀ = 0 := by
        funext s; exact absurd (Fintype.card_pos_iff.mpr ⟨s⟩) (by omega)
      rw [hzero]; exact hasDerivAt_const t x₀
    · exact absurd (Fintype.card_pos_iff.mpr ⟨s⟩) (by omega)
  obtain ⟨e⟩ : Nonempty (S ≃ Fin n) := ⟨Fintype.equivFin S⟩
  let D : Complex S × Complex S → Fin n → ℝ :=
    fun p q => ((p.1 (e.symm q) : ℝ) - p.2 (e.symm q))
  let H : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
      fun ρp => (N.complexes ×ˢ N.complexes).image fun p => D p ∘ ρp
  have hsym : ∀ h ∈ H, ∀ ρ' : Equiv.Perm (Fin n), h ∘ ρ' ∈ H := by
    intro h hh ρ'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image] at hh ⊢
    obtain ⟨ρp, p, hp, rfl⟩ := hh
    exact ⟨ρp * ρ', p, hp, by funext q; simp⟩
  have hDmem : ∀ c ∈ N.complexes, ∀ c' ∈ N.complexes, D (c, c') ∈ H := by
    intro c hc c' hc'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨1, (c, c'), mem_product.mpr ⟨hc, hc'⟩, by funext q; simp⟩
  set Krate : ℝ := (∑ r : N.R, κ.k r) + 1
  set Lrate : ℝ := (∑ r : N.R, 1 / κ.k r) + 1
  have hKpos : 0 < Krate := by
    have : 0 ≤ ∑ r : N.R, κ.k r := sum_nonneg fun r _ => (κ.positive r).le
    linarith
  have hLpos : 0 < Lrate := by
    have : 0 ≤ ∑ r : N.R, 1 / κ.k r := sum_nonneg fun r _ => (one_div_pos.mpr (κ.positive r)).le
    linarith
  set ρ : ℝ := min (1 / Krate) (1 / Lrate)
  have hρpos : 0 < ρ := lt_min (one_div_pos.mpr hKpos) (one_div_pos.mpr hLpos)
  set δ : ℝ := (Fintype.card N.R : ℝ) / ρ ^ 2 with hδdef
  have hδ : ∀ i j : N.R, (Fintype.card N.R : ℝ) * κ.k i ≤ exp δ * κ.k j := by
    intro i j
    have hR : (0 : ℝ) ≤ (Fintype.card N.R : ℝ) := Nat.cast_nonneg _
    have hki : κ.k i ≤ 1 / ρ := by
      have h1 : κ.k i ≤ Krate := by
        have := single_le_sum (f := fun r => κ.k r) (fun r _ => (κ.positive r).le) (mem_univ i)
        linarith
      have h2 : Krate ≤ 1 / ρ := by
        rw [le_div_iff₀ hρpos]
        have := (le_div_iff₀ hKpos).mp (min_le_left (1 / Krate) (1 / Lrate))
        linarith
      linarith
    have hkj : ρ ≤ κ.k j := by
      have h1 : 1 / κ.k j ≤ Lrate := by
        have := single_le_sum (f := fun r => 1 / κ.k r)
          (fun r _ => (one_div_pos.mpr (κ.positive r)).le) (mem_univ j)
        linarith
      have h2 : 1 / Lrate ≤ κ.k j := by
        rw [div_le_iff₀ hLpos]
        have := (div_le_iff₀ (κ.positive j)).mp h1
        linarith
      exact le_trans (min_le_right _ _) h2
    have hδle : δ ≤ exp δ := by linarith [add_one_le_exp δ]
    have h1 : (Fintype.card N.R : ℝ) * κ.k i ≤ (Fintype.card N.R : ℝ) * (1 / ρ) :=
      mul_le_mul_of_nonneg_left hki hR
    have h2 : (Fintype.card N.R : ℝ) * (1 / ρ) = δ * ρ := by rw [hδdef]; field_simp
    have h3 : δ * ρ ≤ exp δ * κ.k j := mul_le_mul hδle hkj hρpos.le (exp_pos δ).le
    linarith
  have htr : ∀ (a x : S → ℝ), fdot (a ∘ e.symm) (x ∘ e.symm) = ∑ s, a s * x s := by
    intro a x; unfold fdot; exact Equiv.sum_comp e.symm (fun s => a s * x s)
  have htrlog : ∀ (h : Fin n → ℝ) (x : S → ℝ),
      ∑ q, h q * log (x (e.symm q)) = ∑ s, h (e s) * log (x s) := by
    intro h x; rw [← Equiv.sum_comp e (fun q => h q * log (x (e.symm q)))]; simp
  obtain ⟨ι, hFι, hNι, a, b, R', η, M, hR', hη, hηM, hstart, hbox, hband, hvalid⟩ :=
    exists_compact_wr_region (by omega : 1 ≤ n) H hsym δ (x₀ ∘ e.symm) (fun q => hx₀ _)
  have : Fintype ι := hFι
  have : Nonempty ι := hNι
  set B : ℝ := 2 * M with hBdef
  have hBnn : 0 ≤ B := by linarith
  obtain ⟨Klip, Mbd, hlip, hbd⟩ := N.exists_cutoff κ hBnn
  obtain ⟨γ, hγ0, hγd⟩ := ODE.exists_isIntegralCurve hlip hbd x₀
  let aS : ι → S → ℝ := fun i s => a i (e s)
  have hdotS : ∀ i (x : S → ℝ), fdot (a i) (x ∘ e.symm) = ∑ s, aS i s * x s := by
    intro i x
    have : a i = aS i ∘ e.symm := by funext q; simp [aS]
    rw [this, htr]
  let L : ι → ((S → ℝ) →L[ℝ] ℝ) := fun i =>
    -∑ s, aS i s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s
  have hLapp : ∀ i (x : S → ℝ), L i x = -∑ s, aS i s * x s := by
    intro i x; simp [L, smul_eq_mul]
  let b' : ι → ℝ := fun i => -b i
  have hγcont : ContinuousOn γ (Set.Ici 0) := fun t _ =>
    (hγd t).continuousAt.continuousWithinAt
  have hinv := barrier_le_of_local_descent_in_band (L := L) (b := b') (R := 0) (R' := R') hR'
    hγcont (fun t _ => hγd t) (by
      rw [barrier_le_iff]
      intro i
      rw [hLapp]
      have := hstart i
      rw [← hγ0] at this
      rw [hdotS] at this
      simp only [b']
      linarith) (by
      intro t _ hlev hband_t i hact
      set x := γ t with hx
      set σ := barrier L b' x with hσ
      have hall : ∀ i', b i' - σ ≤ fdot (a i') (x ∘ e.symm) := by
        intro i'
        have := le_barrier L b' x i'
        rw [hLapp, hdotS] at *
        simp only [b'] at this
        linarith
      have hacteq : fdot (a i) (x ∘ e.symm) = b i - σ := by
        rw [hLapp] at hact
        rw [hdotS]
        simp only [b'] at hact
        linarith
      have hband_x : ∀ s : S, 0 < x s ∧ x s ≤ B := fun s => by
        have h1 := hband (x ∘ e.symm) (fun i' => by linarith [hall i']) (e s)
        simpa [hBdef] using h1
      have hxpos : Concentration.Positive x := fun s => (hband_x s).1
      have hclamp : clampBox B x = x := clampBox_eq_of_mem fun s => by
        rw [abs_le]; exact ⟨by linarith [(hband_x s).1], (hband_x s).2⟩
      have hv := hvalid σ hlev hband_t (x ∘ e.symm) hall i hacteq
      have hnn := N.dot_massActionField_nonneg_of_weaklyReversible κ hwr hxpos (aS i) δ hδ (by
        intro c hc c' hc' hneg
        have hmem := hDmem c hc c' hc'
        have hdot : fdot (a i) (D (c, c')) = ∑ s, aS i s * ((c s : ℝ) - c' s) := by
          have : D (c, c') = (fun s => ((c s : ℝ) - c' s)) ∘ e.symm := rfl
          rw [this, hdotS]
        have := hv (D (c, c')) hmem (by rw [hdot]; exact hneg)
        simp only [Function.comp_apply] at this
        rw [htrlog] at this
        simpa [D] using this)
      rw [hLapp, Function.comp_apply, hclamp]
      linarith)
  have hconf : ∀ t : ℝ, 0 ≤ t → ∀ s : S, η ≤ γ t s ∧ γ t s ≤ M := by
    intro t ht s
    have hb := hinv t ht
    rw [barrier_le_iff] at hb
    have hin : ∀ i, b i ≤ fdot (a i) (γ t ∘ e.symm) := by
      intro i
      have := hb i
      rw [hLapp] at this
      rw [hdotS]
      simp only [b'] at this
      linarith
    have := hbox _ hin (e s)
    simpa using this
  refine ⟨γ, η, M, hη, hηM, hγ0, fun t ht => ?_, hconf⟩
  have hclamp : clampBox B (γ t) = γ t := clampBox_eq_of_mem fun s => by
    have ⟨hlo, hhi⟩ := hconf t ht s
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hd := hγd t
  simpa only [Function.comp_apply, hclamp] using hd

/-- **Unconditional uniqueness of forward solutions for weakly reversible mass-action systems.**
Any two genuine forward solutions from the same positive initial state `x₀` agree for all `t ≥ 0`. -/
theorem weaklyReversible_unique_forward_solution (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {x₀ : Concentration S} (hx₀ : x₀.Positive)
    {γ₁ γ₂ : ℝ → Concentration S} (hγ₁0 : γ₁ 0 = x₀) (hγ₂0 : γ₂ 0 = x₀)
    (hsol₁ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ₁ (N.massActionVectorField κ (γ₁ t)) t)
    (hsol₂ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ₂ (N.massActionVectorField κ (γ₂ t)) t) :
    ∀ t : ℝ, 0 ≤ t → γ₁ t = γ₂ t := by
  obtain ⟨η, M, hη, hηM, hconf⟩ := N.weaklyReversible_confined_uniform κ hwr hx₀
  have hMnn : 0 ≤ M := by linarith
  have hboxOf : ∀ γ : ℝ → Concentration S, γ 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ s : S, |γ t s| ≤ M := fun γ h0 hsol t ht s => by
    have ⟨hlo, hhi⟩ := hconf γ h0 hsol t ht s
    rw [abs_le]; exact ⟨by linarith, hhi⟩
  exact N.genuineOrbit_unique_of_box κ hMnn hsol₁ hsol₂
    (hboxOf γ₁ hγ₁0 hsol₁) (hboxOf γ₂ hγ₂0 hsol₂) (by rw [hγ₁0, hγ₂0])

/-- **The Boundedness Conjecture for weakly reversible mass-action systems.**
Every forward solution starting at a positive state is bounded above for all `t ≥ 0`. -/
theorem weaklyReversible_forward_bounded (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {γ : ℝ → Concentration S} (hγ0 : (γ 0).Positive)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ s : S, γ t s ≤ M := by
  obtain ⟨_, M, _, _, hconf⟩ := N.weaklyReversible_confined_uniform κ hwr hγ0
  exact ⟨M, fun t ht s => (hconf γ rfl hsol t ht s).2⟩

/-- **The Persistence Conjecture (uniform coordinate floor, no boundedness assumption).**
Every forward solution starting at a positive state is uniformly bounded below by a positive
constant for all `t ≥ 0`. -/
theorem weaklyReversible_forward_floor_unconditional (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {γ : ℝ → Concentration S} (hγ0 : (γ 0).Positive)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : S, η ≤ γ t s := by
  obtain ⟨η, _, hη, _, hconf⟩ := N.weaklyReversible_confined_uniform κ hwr hγ0
  exact ⟨η, hη, fun t ht s => (hconf γ rfl hsol t ht s).1⟩

/-- **Unconditional ω-limit persistence for weakly reversible mass-action systems.**
Every accumulation point (in particular every ω-limit point) of any positive forward solution is
strictly positive, with no a priori boundedness assumption. -/
theorem weaklyReversible_omegaPoint_positive (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {γ : ℝ → Concentration S} (hγ0 : (γ 0).Positive)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t)
    {w : Concentration S} (hw : ∀ ε > 0, ∃ t, 0 ≤ t ∧ dist (γ t) w < ε) :
    w.Positive := by
  obtain ⟨η, hη, hfloor⟩ := N.weaklyReversible_forward_floor_unconditional κ hwr hγ0 hsol
  intro s
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, hd⟩ := hw (η - w s) (by linarith)
  have h1 := lt_of_le_of_lt (dist_le_pi_dist _ _ s) hd
  rw [Real.dist_eq] at h1
  have := (abs_lt.mp h1).2
  linarith [hfloor t ht s]

/-- **Unconditional strong persistence certificate (`PersistentFrom`) for all weakly reversible
mass-action systems.** -/
theorem weaklyReversible_persistentFrom (N : Network S) (hwr : N.WeaklyReversible)
    (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    N.PersistentFrom κ x₀ := by
  obtain ⟨η, M, hη, _, hconf⟩ := N.weaklyReversible_confined_uniform κ hwr hx₀
  refine ⟨Set.pi Set.univ (fun _ => Set.Icc η M), isCompact_univ_pi (fun _ => isCompact_Icc),
    fun y hy s => lt_of_lt_of_le hη (hy s (Set.mem_univ s)).1, ?_⟩
  intro Γ hΓ0 hsol t ht s _
  exact hconf Γ hΓ0 hsol t ht s

/-- **Unconditional structural strong persistence (`StructurallyPersistent`) for all weakly
reversible mass-action systems.** -/
theorem weaklyReversible_structurallyPersistent (N : Network S) (hwr : N.WeaklyReversible) :
    N.StructurallyPersistent :=
  fun κ _ hx₀ => N.weaklyReversible_persistentFrom hwr κ hx₀

/-- **Unconditional structural standard persistence (`StructurallyPersistentStd`) for all weakly
reversible mass-action systems.** -/
theorem weaklyReversible_structurallyPersistentStd (N : Network S) (hwr : N.WeaklyReversible) :
    N.StructurallyPersistentStd :=
  (N.weaklyReversible_structurallyPersistent hwr).toStd

/-- **Resolution of the Strong Persistence Conjecture (`PersistenceConjectureStrong`)** for every
finite chemical reaction network `N`. -/
theorem persistenceConjectureStrong_unconditional (N : Network S) :
    N.PersistenceConjectureStrong :=
  fun hwr => N.weaklyReversible_structurallyPersistent hwr

/-- **Resolution of the Persistence Conjecture (`PersistenceConjecture`)** for every finite
chemical reaction network `N`. -/
theorem persistenceConjecture_unconditional (N : Network S) :
    N.PersistenceConjecture :=
  persistenceConjectureStrong_implies_standard N.persistenceConjectureStrong_unconditional

/-- **Unconditional structural omega-limit persistence (`StructurallyOmegaPersistent`)** for every
weakly reversible chemical reaction network `N`. -/
theorem weaklyReversible_structurallyOmegaPersistent (N : Network S) (hwr : N.WeaklyReversible) :
    N.StructurallyOmegaPersistent :=
  (N.weaklyReversible_structurallyPersistentStd hwr).toBoundaryOmegaExcludedStd

/-! ## Concrete 3-species, rank-3, `ℓ = 2`, `δ = 1`, non-conservative, non-subconservative example -/

namespace ThreeSpeciesRankThreeTwoLinkageExample

/-- The 3-species, rank-3, `ℓ = 2`, `δ = 1`, non-conservative, non-subconservative weakly
reversible network on `Fin 3`:
* Linkage class 1: `0 → A → B → 0` (reactions `0, 1, 2`)
* Linkage class 2: `2A ⇌ A + C ⇌ 2C` (reactions `3, 4, 5, 6`) -/
private def c0 : Complex (Fin 3) := fun _ => 0
private def cA : Complex (Fin 3) := fun i => if i = 0 then 1 else 0
private def cB : Complex (Fin 3) := fun i => if i = 1 then 1 else 0
private def c2A : Complex (Fin 3) := fun i => if i = 0 then 2 else 0
private def cAC : Complex (Fin 3) := fun i => if i = 0 then 1 else if i = 2 then 1 else 0
private def c2C : Complex (Fin 3) := fun i => if i = 2 then 2 else 0

def N : Network (Fin 3) where
  R := Fin 7
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | ⟨0, _⟩ => ⟨c0, cA⟩
    | ⟨1, _⟩ => ⟨cA, cB⟩
    | ⟨2, _⟩ => ⟨cB, c0⟩
    | ⟨3, _⟩ => ⟨c2A, cAC⟩
    | ⟨4, _⟩ => ⟨cAC, c2A⟩
    | ⟨5, _⟩ => ⟨cAC, c2C⟩
    | ⟨6, _⟩ => ⟨c2C, cAC⟩

theorem N_weaklyReversible : N.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨⟨1, by decide⟩, rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨⟨2, by decide⟩, rfl, rfl⟩)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨⟨2, by decide⟩, rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨⟨0, by decide⟩, rfl, rfl⟩)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨⟨0, by decide⟩, rfl, rfl⟩)
      (Relation.ReflTransGen.single ⟨⟨1, by decide⟩, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single ⟨⟨4, by decide⟩, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨⟨3, by decide⟩, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨⟨6, by decide⟩, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨⟨5, by decide⟩, rfl, rfl⟩

/-- Unconditional structural strong persistence of the 3-species rank-3 `ℓ = 2` `δ = 1` example. -/
theorem N_structurallyPersistent : N.StructurallyPersistent :=
  N.weaklyReversible_structurallyPersistent N_weaklyReversible

/-- Unconditional structural standard persistence of the 3-species rank-3 `ℓ = 2` `δ = 1` example. -/
theorem N_structurallyPersistentStd : N.StructurallyPersistentStd :=
  N.weaklyReversible_structurallyPersistentStd N_weaklyReversible

/-- Every positive forward solution of `N` is bounded above and uniformly bounded away from `0`. -/
theorem N_bounded_and_persistent (κ : N.RateConstants) {γ : ℝ → Concentration (Fin 3)}
    (hγ0 : (γ 0).Positive)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : Fin 3, η ≤ γ t s ∧ γ t s ≤ M := by
  obtain ⟨η, M, hη, hηM, hconf⟩ := N.weaklyReversible_confined_uniform κ N_weaklyReversible hγ0
  exact ⟨η, M, hη, hηM, hconf γ rfl hsol⟩

/-- `N` is not subconservative: reaction `0` (`0 → A`) strictly increases every positive weight. -/
theorem N_not_isSubconservative : ¬ N.IsSubconservative := by
  rintro ⟨w, hwpos, hwnonpos⟩
  have h0 := hwnonpos ⟨0, by decide⟩
  simp only [Fin.sum_univ_three, reactionVector_apply, N, c0, cA] at h0
  have : 0 < w 0 := hwpos 0
  norm_num at h0
  linarith

/-- `N` is not conservative. -/
theorem N_not_isConservative : ¬ N.IsConservative :=
  fun hcons => N_not_isSubconservative (N.isSubconservative_of_isConservative hcons)

/-- Every positive initial state of `N` has a genuine global forward solution confined to a
compact positive box `[η, M]³`. -/
theorem N_exists_global_confined_solution (κ : N.RateConstants) {x₀ : Concentration (Fin 3)}
    (hx₀ : x₀.Positive) :
    ∃ (γ : ℝ → Concentration (Fin 3)) (η M : ℝ),
      0 < η ∧ η ≤ M ∧ γ 0 = x₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : Fin 3, η ≤ γ t s ∧ γ t s ≤ M) :=
  N.weaklyReversible_exists_global_confined_solution κ N_weaklyReversible hx₀

end ThreeSpeciesRankThreeTwoLinkageExample

end Network
end CRNT
