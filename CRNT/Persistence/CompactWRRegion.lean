import CRNT.Persistence.ZeroSeparatingRegion

/-!
# Compact polyhedral trapping region in arbitrary dimension

`exists_compact_wr_region` combines the polynomial-scale zero-separating region (`exists_zsh_poly`)
with a dual nested-envelope barrier at infinity (`level_validity_min`) to produce a **compact**
polyhedron `P = {x | ∀ i, b i ≤ ⟨a i, x⟩} ⊆ [η, M]ⁿ` (`0 < η ≤ M`) in arbitrary dimension `n ≥ 1`
containing any given positive initial point `x₀`, such that on every active facet of the enlarged
band `P_σ` (`σ ∈ [0, R']`), every `h ∈ H` with `⟨a i, h⟩ < 0` satisfies `δ ≤ ∑ h_q log x_q`.

Unlike `exists_zsh`, no a priori upper bound `M` is required.  The lower barrier at scale
`ε₁ = Λ ^ (-C₁)` keeps every coordinate above `(1/2) Λ ^ (-C₁ · eexp H 0)` inside the box
`x ≤ 2Λ`, so on any active infinity facet the rescaled coordinates `w_q = Λ⁻² x_q` satisfy the
fixed box ratio `w₀^B ≤ w_{n-1}` (`B = C₁ · eexp H 0 + 5`) needed by `level_validity_min`.

Nothing here is an axiom or a `sorry`.
-/

namespace CRNT
namespace Persistence

open Finset BTree Real Filter Topology

variable {n : ℕ}

/-- The vector transform mapping `h : Fin n → ℝ` to the `ℕ → ℝ` vector used in `level_validity_min`
for the infinity barrier: `h̃ 0 = -extZ h 0 - 2 ∑_{l < n-1} extZ h (l+1)` and
`h̃ (l+1) = extZ h (l+1)`. -/
noncomputable def infTransform (h : Fin n → ℝ) : ℕ → ℝ
  | 0 => -extZ h 0 - 2 * ∑ l ∈ range (n - 1), extZ h (l + 1)
  | l + 1 => extZ h (l + 1)

/-- The inward normal of the infinity facet for a path `P` of a depth-`(n-1)` blueprint tree. -/
noncomputable def infNormal (t : BTree (n - 1)) (P : List ℕ) : Fin n → ℝ :=
  fun q => if q.val = 0 then -1 else leafB t 0 (fun _ => 1) P (q.val - 1) - 2

/-- The inward offset of the infinity facet at scale `Λ > 0`. -/
noncomputable def infOffset (t : BTree (n - 1)) (Λ : ℝ) (P : List ℕ) : ℝ :=
  -Λ - Λ ^ 2 * pathD Λ⁻¹ t P

/-- Along any path of a well-formed blueprint tree with basepoint `1`, every leaf coordinate is at
least `1`. -/
theorem leafB_ge_one {m : ℕ} (t : BTree m) (ρ0 : ℝ) (hWF : WF t 1 ρ0) (P : List ℕ)
    (hP : IsPath t P) : ∀ l, l < m → 1 ≤ leafB t 0 (fun _ => 1) P l := by
  have hmono := leafB_mono t 0 (fun _ => 1) 1 ρ0 hWF P hP
  intro l hl
  induction l with
  | zero => exact hmono.1 (by omega)
  | succ l ih => exact le_trans (ih (by omega)) (hmono.2 l (by omega) (by omega))

/-- Every infinity inward normal is monotone. -/
theorem infNormal_monotone {t : BTree (n - 1)} {ρ0 : ℝ} (hWF : WF t 1 ρ0) {P : List ℕ}
    (hP : IsPath t P) : Monotone (infNormal t P) := by
  have hmono := leafB_mono t 0 (fun _ => 1) 1 ρ0 hWF P hP
  have hge1 := leafB_ge_one t ρ0 hWF P hP
  have hle : ∀ l l', l ≤ l' → l' < n - 1 →
      leafB t 0 (fun _ => 1) P l ≤ leafB t 0 (fun _ => 1) P l' := by
    intro l l' hll' hl'
    induction l', hll' using Nat.le_induction with
    | base => exact le_rfl
    | succ l' _ ih => exact le_trans (ih (by omega)) (hmono.2 l' (by omega) (by omega))
  intro q q' hqq'
  have hqq'' : q.val ≤ q'.val := hqq'
  have hq' := q'.isLt
  simp only [infNormal]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith [hge1 (q'.val - 1) (by omega)]
  · exfalso; omega
  · linarith [hle (q.val - 1) (q'.val - 1) (by omega) (by omega)]

/-- On the wall path, `leafB` is identically `βp`. -/
theorem leafB_wallPath : ∀ {d : ℕ} (t : BTree d) (βp ρp : ℝ) (j : ℕ) (b : ℕ → ℝ),
    WF t βp ρp → ∀ l, j ≤ l → l < j + d → leafB t j b (wallPath t) l = βp
  | _, .leaf, _, _, _, _, _, _, h1, h2 => by omega
  | d + 1, .node _ β _ hi sub, βp, ρp, j, b, hWF, l, h1, h2 => by
      simp only [wallPath, leafB]
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · rw [leafB_apply_lt (sub 0) (j + 1) _ _ j (by omega), Function.update_self, hWF.2.1]
      · have ih := leafB_wallPath (sub 0) (β 0) (nodeRad ρp _ β hi 0) (j + 1)
          (Function.update b j (β 0)) (hWF.2.2.2.2 0 hWF.1) l (by omega) (by omega)
        rw [ih, hWF.2.1]

/-- On the wall path, `pathD` is `0`. -/
theorem pathD_wallPath (ε : ℝ) : ∀ {d : ℕ} (t : BTree d), pathD ε t (wallPath t) = 0
  | _, .leaf => rfl
  | _ + 1, .node _ _ _ _ sub => by
      simp only [wallPath, pathD, colD_zero, zero_add]
      exact pathD_wallPath ε (sub 0)

/-- On the wall path, `infNormal` is identically `-1`. -/
theorem infNormal_wallPath {t : BTree (n - 1)} {ρ0 : ℝ} (hWF : WF t 1 ρ0) (q : Fin n) :
    infNormal t (wallPath t) q = -1 := by
  simp only [infNormal]
  split_ifs with h0
  · rfl
  · have hq := q.isLt
    have h1 := leafB_wallPath t 1 ρ0 0 (fun _ => 1) hWF (q.val - 1) (by omega) (by omega)
    linarith

/-- Splitting a `Fin n` sum into index `0` and `range (n - 1)` via `extZ`. -/
theorem sum_fin_split (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ q : Fin n, f q = extZ f 0 + ∑ l ∈ range (n - 1), extZ f (l + 1) := by
  rw [sum_fin_eq_range, show range n = range ((n - 1) + 1) from by congr 1; omega,
    sum_range_succ', add_comm]

/-- `extZ` of a product is the product of `extZ` values. -/
theorem extZ_mul (f g : Fin n → ℝ) (i : ℕ) :
    extZ (fun q => f q * g q) i = extZ f i * extZ g i := by
  unfold extZ; split_ifs <;> ring

/-- The inward infinity dot product equals `normalDot` on `infTransform`. -/
theorem fdot_infNormal_eq_normalDot (hn : 1 ≤ n) (t : BTree (n - 1)) (P : List ℕ)
    (h : Fin n → ℝ) :
    fdot (infNormal t P) h = normalDot (n - 1) t P (infTransform h) := by
  unfold fdot normalDot
  rw [sum_fin_split hn]
  have h0 : extZ (fun q => infNormal t P q * h q) 0 = -extZ h 0 := by
    simp only [extZ, show 0 < n by omega, ↓reduceDIte, infNormal, ↓reduceIte]; ring
  have hrest : ∑ l ∈ range (n - 1), extZ (fun q => infNormal t P q * h q) (l + 1) =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ h (l + 1) -
      2 * ∑ l ∈ range (n - 1), extZ h (l + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [extZ, hl', ↓reduceDIte, infNormal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]
    ring
  rw [h0, hrest]
  simp only [infTransform]
  ring

/-- Relation between `fdot (infNormal t P) y` and `BTree.val Λ⁻¹ t P w`. -/
theorem fdot_infNormal_add_pathD (hn : 1 ≤ n) (t : BTree (n - 1)) (Λ : ℝ) (hΛ : Λ ≠ 0)
    (P : List ℕ) (hP : IsPath t P) (y : Fin n → ℝ) (w : ℕ → ℝ)
    (hw : ∀ l, l < n - 1 → w l = Λ⁻¹ ^ 2 * extZ y (l + 1)) :
    fdot (infNormal t P) y + Λ ^ 2 * pathD Λ⁻¹ t P =
      -extZ y 0 - 2 * ∑ l ∈ range (n - 1), extZ y (l + 1) +
      Λ ^ 2 * BTree.val Λ⁻¹ t P w := by
  rw [val_eq Λ⁻¹ t 0 (fun _ => 1) P hP]
  unfold fdot
  rw [sum_fin_split hn]
  have h0 : extZ (fun q => infNormal t P q * y q) 0 = -extZ y 0 := by
    simp only [extZ, show 0 < n by omega, ↓reduceDIte, infNormal, ↓reduceIte]; ring
  have hrest : ∑ l ∈ range (n - 1), extZ (fun q => infNormal t P q * y q) (l + 1) =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ y (l + 1) -
      2 * ∑ l ∈ range (n - 1), extZ y (l + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [extZ, hl', ↓reduceDIte, infNormal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]
    ring
  have hsum : Λ ^ 2 * ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P (0 + l) * w l =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ y (l + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [zero_add, hw l (mem_range.mp hl)]
    have hinv : Λ ^ 2 * Λ⁻¹ ^ 2 = 1 := by field_simp
    calc Λ ^ 2 * (leafB t 0 (fun _ => 1) P l * (Λ⁻¹ ^ 2 * extZ y (l + 1)))
        = (Λ ^ 2 * Λ⁻¹ ^ 2) * (leafB t 0 (fun _ => 1) P l * extZ y (l + 1)) := by ring
      _ = leafB t 0 (fun _ => 1) P l * extZ y (l + 1) := by rw [hinv, one_mul]
  rw [h0, hrest, mul_add, hsum]
  ring

/-- Exact logarithmic identity connecting `infTransform h` evaluated on `w_i = Λ⁻² y_i` to `h`
evaluated on `y_i`. -/
theorem sum_infTransform_log (hn : 1 ≤ n) (Λ : ℝ) (hΛ : 0 < Λ) (h y : Fin n → ℝ)
    (hy : ∀ q, 0 < y q) :
    ∑ i ∈ range ((n - 1) + 1),
      infTransform h i * log (if hi : i < n then Λ⁻¹ ^ 2 * y ⟨i, hi⟩ else 1) =
    ∑ q : Fin n, h q * log (y q) +
      2 * (∑ q : Fin n, h q) * (log Λ - log (y ⟨0, hn⟩)) := by
  rw [sum_range_succ', sum_fin_split hn (fun q => h q * log (y q)), sum_fin_split hn h]
  have hlog : ∀ q : Fin n, log (Λ⁻¹ ^ 2 * y q) = log (y q) - 2 * log Λ := by
    intro q
    rw [log_mul (by positivity) (hy q).ne', log_pow, log_inv]
    ring
  have h0_eq : extZ (fun q => h q * log (y q)) 0 = extZ h 0 * log (y ⟨0, hn⟩) := by
    simp [extZ, show 0 < n by omega]
  have hrest_log : ∑ l ∈ range (n - 1),
      infTransform h (l + 1) * log (if hi : l + 1 < n then Λ⁻¹ ^ 2 * y ⟨l + 1, hi⟩ else 1) =
      ∑ l ∈ range (n - 1), extZ (fun q => h q * log (y q)) (l + 1) -
      2 * (∑ l ∈ range (n - 1), extZ h (l + 1)) * log Λ := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [infTransform, extZ, hl', ↓reduceDIte, hlog]
    ring
  rw [hrest_log, h0_eq]
  simp only [infTransform, show 0 < n by omega, ↓reduceDIte, hlog]
  ring

set_option maxHeartbeats 400000 in
/-- **Compact polyhedral trapping region in arbitrary dimension.**
For any `n ≥ 1`, any permutation-symmetric finite set `H ⊆ ℝⁿ`, any slack `δ`, and any positive
initial point `x₀`, there exists a finite family of half-spaces `b i ≤ ⟨a i, x⟩` such that:
* `x₀` lies in the region `{x | ∀ i, b i ≤ ⟨a i, x⟩}`;
* the region is contained in the compact positive box `[η, M]ⁿ` (`0 < η ≤ M`);
* every point in the enlarged band `{x | ∀ i, b i - R' ≤ ⟨a i, x⟩}` is strictly positive;
* on every active facet of every shifted band `σ ∈ [0, R']`, every `h ∈ H` with `⟨a i, h⟩ < 0`
  satisfies `δ ≤ ∑ q, h q * log (x q)`. -/
theorem exists_compact_wr_region (hn : 1 ≤ n) (H : Finset (Fin n → ℝ))
    (hsym : ∀ h ∈ H, ∀ ρ : Equiv.Perm (Fin n), h ∘ ρ ∈ H)
    (δ : ℝ) (x₀ : Fin n → ℝ) (hx₀ : ∀ q, 0 < x₀ q) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Fin n → ℝ) (b : ι → ℝ)
      (R' η M : ℝ),
      0 < R' ∧ 0 < η ∧ η ≤ M ∧
      (∀ i, b i ≤ fdot (a i) x₀) ∧
      (∀ x, (∀ i, b i ≤ fdot (a i) x) → ∀ q, η ≤ x q ∧ x q ≤ M) ∧
      (∀ x, (∀ i, b i - R' ≤ fdot (a i) x) → ∀ q, 0 < x q ∧ x q ≤ 2 * M) ∧
      (∀ σ, 0 ≤ σ → σ ≤ R' → ∀ x : Fin n → ℝ,
        (∀ i, b i - σ ≤ fdot (a i) x) → ∀ i, fdot (a i) x = b i - σ →
        ∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log (x q)) := by
  -- 1. Polynomial-scale zero-separating region (lower barrier)
  obtain ⟨ι₁, hF₁, hN₁, a₁, bf₁, C₁, hC₁pos, hpoly⟩ := exists_zsh_poly hn H hsym
  obtain ⟨Λ₀, hΛ₀1, hΛ₀⟩ := hpoly δ
  -- 2. Infinity blueprint tree with fixed box exponent B = C₁ * eexp H 0 + 5
  set B : ℝ := C₁ * eexp H 0 + 5 with hBdef
  have hB1 : 1 ≤ B := by
    have := eexp_pos H 0; nlinarith
  set HkInf : List (ℕ → ℝ) := H.toList.map infTransform with hHkInf
  obtain ⟨t, ρ0, hρ0, hWF, hGP, κ, hκ, s₀, hs₀, hs₀', hpD, hval_min⟩ :=
    level_validity_min (n - 1) HkInf B hB1
  -- 3. Choose Λ sufficiently large for all lower and infinity conditions simultaneously
  obtain ⟨μ, hμ, _, hμle⟩ := exists_pos_le_of_forall_pos (List.finRange n) x₀
    (fun q _ => hx₀ q)
  have hμ' : ∀ q, μ ≤ x₀ q := fun q => hμle q (List.mem_finRange q)
  set S₀ : ℝ := ∑ q : Fin n, x₀ q with hS₀def
  have htend_eps : Tendsto (fun Λ : ℝ => Λ ^ (-C₁)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_rpow_neg_atTop hC₁pos) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact rpow_pos_of_pos hΛ _
  have hev_μ : ∀ᶠ Λ in atTop, ∀ m ∈ range n, (Λ ^ (-C₁)) ^ eexp H m < μ / 2 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ range n, ε ^ eexp H m < μ / 2 := by
      rw [Filter.eventually_all_finset]
      exact fun m _ => eventually_small (eexp_pos H m) (by positivity)
    exact htend_eps.eventually h1
  set Klog : ℝ := (δ + 2 * hmaxH H * log (2 * (n : ℝ))) / κ + log 2 with hKlog
  have hΛ_exists : ∃ Λ : ℝ,
      (Λ₀ ≤ Λ ∧ 2 ≤ Λ ∧ s₀⁻¹ < Λ ∧ (4 / 3) * S₀ ≤ Λ ∧
      (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) ∧
      exp Klog ≤ Λ) ∧
      ∀ m ∈ range n, (Λ ^ (-C₁)) ^ eexp H m < μ / 2 := by
    have ht3 : ∀ᶠ Λ : ℝ in atTop, (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).eventually
        (eventually_ge_atTop ((2 : ℝ) ^ (B + 1)))
    have hev : ∀ᶠ Λ in atTop,
        Λ₀ ≤ Λ ∧ 2 ≤ Λ ∧ s₀⁻¹ < Λ ∧ (4 / 3) * S₀ ≤ Λ ∧
        (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) ∧ exp Klog ≤ Λ :=
      (eventually_ge_atTop Λ₀).and ((eventually_ge_atTop 2).and
        ((eventually_gt_atTop s₀⁻¹).and ((eventually_ge_atTop ((4 / 3) * S₀)).and
          (ht3.and (eventually_ge_atTop (exp Klog))))))
    exact (hev.and hev_μ).exists
  obtain ⟨Λ, ⟨hΛ_ge, hΛ2, hΛs₀, hΛS₀, hΛbox, hΛKlog⟩, hΛμ⟩ := hΛ_exists
  have hΛpos : 0 < Λ := by linarith
  have hΛne : Λ ≠ 0 := hΛpos.ne'
  obtain ⟨hε₁0, hε₁1, hstart₁, hfloor₁, hband₁, hvalid₁⟩ := hΛ₀ Λ hΛ_ge
  set ε₁ : ℝ := Λ ^ (-C₁) with hε₁def
  set s : ℝ := Λ⁻¹ with hsdef
  have hs_pos : 0 < s := inv_pos.mpr hΛpos
  have hs_lt : s < s₀ := by
    rw [hsdef, inv_lt_comm₀ hΛpos hs₀]; exact hΛs₀
  -- 4. Infinity facet index type and normals
  let ι₂ := Fin (paths t).length × Equiv.Perm (Fin n)
  let Pof₂ : ι₂ → List ℕ := fun j => (paths t).get j.1
  have hPof₂ : ∀ j : ι₂, IsPath t (Pof₂ j) := fun j =>
    (mem_paths_iff t _).mp (List.get_mem _ _)
  have hidx₂ : ∀ P, IsPath t P → ∃ k : Fin (paths t).length, (paths t).get k = P := fun P hP =>
    List.mem_iff_get.mp ((mem_paths_iff t P).mpr hP)
  obtain ⟨kwall, hkwall⟩ := hidx₂ (wallPath t) (isPath_wallPath t 1 ρ0 hWF)
  let a₂ : ι₂ → Fin n → ℝ := fun j => infNormal t (Pof₂ j) ∘ j.2
  let b₂ : ι₂ → ℝ := fun j => infOffset t Λ (Pof₂ j)
  have hadot₂ : ∀ (j : ι₂) (x : Fin n → ℝ),
      fdot (a₂ j) x = fdot (infNormal t (Pof₂ j)) (x ∘ j.2.symm) := by
    intro j x; rw [fdot_comp_perm]; simp [a₂]
  have hwall_dot : ∀ x : Fin n → ℝ, fdot (a₂ ⟨kwall, 1⟩) x = -∑ r : Fin n, x r := by
    intro x
    rw [hadot₂]
    have hP : Pof₂ ⟨kwall, 1⟩ = wallPath t := hkwall
    rw [hP]
    unfold fdot
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [infNormal_wallPath hWF r]; simp only [Function.comp_apply, neg_mul, one_mul]; rfl
  have hwall_b : b₂ ⟨kwall, 1⟩ = -Λ := by
    simp only [b₂, Pof₂, hkwall, infOffset, pathD_wallPath, mul_zero, sub_zero]
  -- 5. Combine lower and infinity facets
  set η : ℝ := ε₁ ^ eexp H 0 with hηdef
  have hηpos : 0 < η := rpow_pos_of_pos hε₁0 _
  set R' : ℝ := η / 2 with hR'def
  have hR'pos : 0 < R' := by positivity
  have hηlt1 : η < 1 := rpow_lt_one hε₁0.le hε₁1 (eexp_pos H 0)
  have hR'leΛ : R' ≤ Λ / 4 := by linarith
  refine ⟨ι₁ ⊕ ι₂, @instFintypeSum _ _ hF₁ inferInstance, ⟨Sum.inl hN₁.some⟩,
    Sum.elim a₁ a₂, Sum.elim (bf₁ ε₁) b₂, R', η, Λ,
    hR'pos, hηpos, by linarith, ?_, ?_, ?_, ?_⟩
  · -- Start point x₀ satisfies all facets
    intro i
    cases i with
    | inl i₁ =>
      exact hstart₁ μ hμ (fun m hm => hΛμ m (mem_range.mpr hm)) x₀ hμ' i₁
    | inr j₂ =>
      simp only [Sum.elim_inr]
      rw [hadot₂]
      set P := Pof₂ j₂ with hPdef
      have hP := hPof₂ j₂
      have hge : -S₀ ≤ fdot (infNormal t P) (x₀ ∘ j₂.2.symm) := by
        unfold fdot
        have hS₀' : S₀ = ∑ q : Fin n, (x₀ ∘ j₂.2.symm) q := by
          rw [hS₀def]; exact (Equiv.sum_comp j₂.2.symm x₀).symm
        rw [hS₀', ← Finset.sum_neg_distrib]
        refine sum_le_sum fun q _ => ?_
        have hge1 : -1 ≤ infNormal t P q := by
          simp only [infNormal]
          split_ifs with h0
          · exact le_rfl
          · have := leafB_ge_one t ρ0 hWF P hP (q.val - 1) (by omega)
            linarith
        have hxpos' : 0 < (x₀ ∘ j₂.2.symm) q := hx₀ _
        nlinarith
      have hpD_bound := hpD s hs_pos hs_lt P hP
      have hΛ2pD : -(Λ / 4) ≤ Λ ^ 2 * pathD s t P := by
        have h1 : Λ ^ 2 * (-(s / 4)) ≤ Λ ^ 2 * pathD s t P :=
          mul_le_mul_of_nonneg_left hpD_bound (by positivity)
        have h2 : Λ ^ 2 * (-(s / 4)) = -(Λ / 4) := by rw [hsdef]; field_simp
        linarith
      simp only [b₂, infOffset]
      linarith
  · -- Every point in the region lies in [η, Λ]ⁿ
    intro x hx q
    constructor
    · exact hfloor₁ x (fun i₁ => hx (Sum.inl i₁)) q
    · have hwall := hx (Sum.inr ⟨kwall, 1⟩)
      simp only [Sum.elim_inr] at hwall
      rw [hwall_dot, hwall_b] at hwall
      have hnn : ∀ r : Fin n, 0 ≤ x r := fun r =>
        le_trans hηpos.le (hfloor₁ x (fun i₁ => hx (Sum.inl i₁)) r)
      have hle : x q ≤ ∑ r : Fin n, x r :=
        single_le_sum (f := x) (fun r _ => hnn r) (mem_univ q)
      linarith
  · -- Every point in the R'-band is strictly positive and bounded by 2 * Λ
    intro x hx q
    have hxpos : ∀ r, 0 < x r := fun r => by
      have h1 := hband₁ x (fun i₁ => hx (Sum.inl i₁)) r
      linarith
    refine ⟨hxpos q, ?_⟩
    have hwall := hx (Sum.inr ⟨kwall, 1⟩)
    simp only [Sum.elim_inr] at hwall
    rw [hwall_dot, hwall_b] at hwall
    have hle : x q ≤ ∑ r : Fin n, x r :=
      single_le_sum (f := x) (fun r _ => (hxpos r).le) (mem_univ q)
    linarith
  · -- Validity on every active facet of every shifted band σ ∈ [0, R']
    intro σ hσ0 hσ x hxfac i hact h hh hneg
    have hxpos : ∀ q, 0 < x q := fun q => by
      have h1 := hband₁ x (fun i₁ => by
        have := hxfac (Sum.inl i₁); simp only [Sum.elim_inl] at this; linarith) q
      linarith
    have hxsum : ∑ r : Fin n, x r ≤ Λ + σ := by
      have hwall := hxfac (Sum.inr ⟨kwall, 1⟩)
      simp only [Sum.elim_inr] at hwall
      rw [hwall_dot, hwall_b] at hwall
      linarith
    have hx2Λ : ∀ q, x q ≤ 2 * Λ := fun q => by
      have hle : x q ≤ ∑ r : Fin n, x r :=
        single_le_sum (f := x) (fun r _ => (hxpos r).le) (mem_univ q)
      linarith
    cases i with
    | inl i₁ =>
      exact hvalid₁ σ hσ0 hσ x hxpos hx2Λ (fun i₁' => hxfac (Sum.inl i₁')) i₁ hact h hh hneg
    | inr j₂ =>
      obtain ⟨k, pm⟩ := j₂
      set P := Pof₂ ⟨k, pm⟩ with hPdef
      have hP := hPof₂ ⟨k, pm⟩
      set y : Fin n → ℝ := x ∘ pm.symm with hydef
      set N : Fin n → ℝ := infNormal t P with hNdef
      have hval₂ : ∀ (g : Equiv.Perm (Fin n)) (P' : List ℕ), IsPath t P' →
          infOffset t Λ P' - σ ≤ fdot (infNormal t P') (x ∘ g) := by
        intro g P' hP'
        obtain ⟨k', hk'⟩ := hidx₂ P' hP'
        have := hxfac (Sum.inr ⟨k', g.symm⟩)
        simp only [Sum.elim_inr] at this
        rw [hadot₂] at this
        simp only [Pof₂, b₂, hk', Equiv.symm_symm] at this
        exact this
      have hyval : fdot N y = infOffset t Λ P - σ := by
        have := hact
        simp only [Sum.elim_inr] at this
        rw [hadot₂] at this
        exact this
      have hmin_perm : ∀ ρ : Equiv.Perm (Fin n), fdot N y ≤ fdot N (y ∘ ρ) := by
        intro ρ
        rw [hyval]
        have := hval₂ (ρ.trans pm.symm) P hP
        have hcomp : y ∘ ρ = x ∘ ⇑(ρ.trans pm.symm) := by funext q; simp [hydef]
        rw [hcomp]; exact this
      set V : (Fin n → ℝ) → Prop := fun y' => ∀ h' ∈ H, fdot N h' < 0 →
        δ ≤ ∑ q, h' q * log (y' q) with hVdef
      have hNmono : Monotone N := infNormal_monotone hWF hP
      have hVswap : ∀ (y' : Fin n → ℝ) (q r : Fin n), N q = N r →
          (V (y' ∘ Equiv.swap q r) ↔ V y') := by
        intro y' q r hqr
        set τ := Equiv.swap q r
        have hNτ : N ∘ τ = N := by
          funext u
          simp only [Function.comp_apply, τ]
          rcases eq_or_ne u q with rfl | huq
          · rw [Equiv.swap_apply_left]; exact hqr.symm
          · rcases eq_or_ne u r with rfl | hur
            · rw [Equiv.swap_apply_right]; exact hqr
            · rw [Equiv.swap_apply_of_ne_of_ne huq hur]
        have hdot : ∀ h', fdot N (h' ∘ τ) = fdot N h' := by
          intro h'; rw [fdot_comp_perm, Equiv.symm_swap, hNτ]
        constructor
        · intro hV h' hh' hneg'
          have h1 := hV (h' ∘ τ) (hsym h' hh' τ) (by rw [hdot]; exact hneg')
          rw [sum_log_comp_perm] at h1
          have : (h' ∘ τ) ∘ ⇑τ.symm = h' := by funext u; simp
          rwa [this] at h1
        · intro hV h' hh' hneg'
          rw [sum_log_comp_perm]
          exact hV _ (hsym h' hh' τ.symm) (by rw [Equiv.symm_swap]; rw [hdot]; exact hneg')
      have hsorted : ∀ ρ : Equiv.Perm (Fin n), Antitone (y ∘ ρ) → fdot N (y ∘ ρ) = fdot N y →
          V (y ∘ ρ) := by
        intro ρ hanti heq
        set z : Fin n → ℝ := y ∘ ρ with hzdef
        have hz_eq_x : z = x ∘ ⇑(ρ.trans pm.symm) := by funext q; simp [hzdef, hydef]
        have hzpos : ∀ q, 0 < z q := fun q => hxpos _
        have hz2Λ : ∀ q, z q ≤ 2 * Λ := fun q => hx2Λ _
        have hzfloor : ∀ q, R' ≤ z q := fun q =>
          hband₁ x (fun i₁ => by
            have := hxfac (Sum.inl i₁); simp only [Sum.elim_inl] at this; linarith) _
        have hzact : fdot (infNormal t P) z = infOffset t Λ P - σ := by
          rw [← hNdef, heq, hyval]
        have hzall : ∀ Q, IsPath t Q → infOffset t Λ Q - σ ≤ fdot (infNormal t Q) z := by
          intro Q hQ
          rw [hz_eq_x]
          exact hval₂ (ρ.trans pm.symm) Q hQ
        -- Lower bound on z 0: Λ / (2n) ≤ z 0
        have hz0_low : Λ / (2 * (n : ℝ)) ≤ z ⟨0, hn⟩ := by
          have hpD_bound := hpD s hs_pos hs_lt P hP
          have hΛ2pD : -(Λ / 4) ≤ Λ ^ 2 * pathD s t P := by
            have h1 : Λ ^ 2 * (-(s / 4)) ≤ Λ ^ 2 * pathD s t P :=
              mul_le_mul_of_nonneg_left hpD_bound (by positivity)
            have h2 : Λ ^ 2 * (-(s / 4)) = -(Λ / 4) := by rw [hsdef]; field_simp
            linarith
          have hdot_ge : -(∑ q : Fin n, z q) ≤ fdot (infNormal t P) z := by
            unfold fdot
            rw [← Finset.sum_neg_distrib]
            refine sum_le_sum fun q _ => ?_
            have hge1 : -1 ≤ infNormal t P q := by
              simp only [infNormal]
              split_ifs with h0
              · exact le_rfl
              · linarith [leafB_ge_one t ρ0 hWF P hP (q.val - 1) (by omega)]
            nlinarith [hzpos q]
          have hsum_le : ∑ q : Fin n, z q ≤ (n : ℝ) * z ⟨0, hn⟩ := by
            calc ∑ q : Fin n, z q ≤ ∑ _q : Fin n, z ⟨0, hn⟩ :=
                  sum_le_sum fun q _ => hanti (show (⟨0, hn⟩ : Fin n) ≤ q from Nat.zero_le _)
              _ = (n : ℝ) * z ⟨0, hn⟩ := by simp
          simp only [infOffset] at hzact
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        -- Rescaled coordinates w i = Λ⁻² * z i
        let w : ℕ → ℝ := fun i => if hi : i < n then Λ⁻¹ ^ 2 * z ⟨i, hi⟩ else 1
        have hwpos : ∀ i, 0 < w i := fun i => by
          dsimp only [w]; split_ifs with hi
          · exact mul_pos (sq_pos_of_pos hs_pos) (hzpos _)
          · exact one_pos
        have hwdesc : ∀ i, i < n - 1 → w (i + 1) ≤ w i := fun i hi => by
          dsimp only [w]
          split_ifs with h1 h2
          · exact mul_le_mul_of_nonneg_left
              (hanti (show (⟨i, h2⟩ : Fin n) ≤ ⟨i + 1, h1⟩ from Nat.le_succ i))
              (sq_nonneg Λ⁻¹)
          · omega
          · omega
          · omega
        have hw0_low : s / (2 * (((n - 1 : ℕ) : ℝ) + 1)) ≤ w 0 := by
          dsimp only [w]
          split_ifs with h0
          · have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              have : (n - 1) + 1 = n := by omega
              exact_mod_cast this
            rw [hn_cast]
            have h1 : Λ⁻¹ ^ 2 * (Λ / (2 * (n : ℝ))) ≤ Λ⁻¹ ^ 2 * z ⟨0, h0⟩ :=
              mul_le_mul_of_nonneg_left hz0_low (sq_nonneg Λ⁻¹)
            have h2 : Λ⁻¹ ^ 2 * (Λ / (2 * (n : ℝ))) = s / (2 * (n : ℝ)) := by
              rw [hsdef]; field_simp
            linarith
          · omega
        have hw0_up : w 0 ≤ 2 * s := by
          dsimp only [w]
          split_ifs with h0
          · have h1 : Λ⁻¹ ^ 2 * z ⟨0, h0⟩ ≤ Λ⁻¹ ^ 2 * (2 * Λ) :=
              mul_le_mul_of_nonneg_left (hz2Λ _) (sq_nonneg Λ⁻¹)
            have h2 : Λ⁻¹ ^ 2 * (2 * Λ) = 2 * s := by rw [hsdef]; field_simp
            linarith
          · omega
        have hwbox : w 0 ^ B ≤ w (n - 1) := by
          have hw0_le : w 0 ^ B ≤ (2 * s) ^ B :=
            rpow_le_rpow (hwpos 0).le hw0_up (by linarith)
          have hwm_ge : Λ⁻¹ ^ 2 * R' ≤ w (n - 1) := by
            dsimp only [w]
            split_ifs with h1
            · exact mul_le_mul_of_nonneg_left (hzfloor _) (sq_nonneg Λ⁻¹)
            · omega
          have hpow1 : (2 * s) ^ B = (2 : ℝ) ^ B * Λ ^ (-B) := by
            rw [mul_rpow (by norm_num) hs_pos.le, hsdef, inv_rpow hΛpos.le, rpow_neg hΛpos.le]
          have hpow2 : Λ⁻¹ ^ 2 * R' = (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by
            have hinv2 : (Λ⁻¹ : ℝ) ^ 2 = Λ ^ (-2 : ℝ) := by
              rw [rpow_neg hΛpos.le, rpow_two, inv_pow]
            have hrpow_η : (Λ ^ (-C₁)) ^ eexp H 0 = Λ ^ (-C₁ * eexp H 0) :=
              (rpow_mul hΛpos.le (-C₁) (eexp H 0)).symm
            have hmul : Λ ^ (-2 : ℝ) * Λ ^ (-C₁ * eexp H 0) = Λ ^ (-(C₁ * eexp H 0 + 2)) := by
              rw [← rpow_add hΛpos]; congr 1; ring
            calc Λ⁻¹ ^ 2 * R'
                = Λ ^ (-2 : ℝ) * ((Λ ^ (-C₁)) ^ eexp H 0 / 2) := by rw [hR'def, hηdef, hε₁def, hinv2]
              _ = (1 / 2) * (Λ ^ (-2 : ℝ) * Λ ^ (-C₁ * eexp H 0)) := by rw [hrpow_η]; ring
              _ = (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by rw [hmul]
          have hkey : (2 : ℝ) ^ B * Λ ^ (-B) ≤ (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by
            have hsplit : Λ ^ (-B) = Λ ^ (-(C₁ * eexp H 0 + 2)) * Λ ^ (-3 : ℝ) := by
              rw [← rpow_add hΛpos]; congr 1; rw [hBdef]; ring
            have hΛ3 : (2 : ℝ) ^ B * Λ ^ (-3 : ℝ) ≤ 1 / 2 := by
              rw [rpow_neg hΛpos.le]
              have hΛ3pos : 0 < Λ ^ (3 : ℝ) := rpow_pos_of_pos hΛpos _
              have h2B1 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by
                rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]; ring
              have hdiv : (2 : ℝ) ^ B / Λ ^ (3 : ℝ) ≤ 1 / 2 := by
                rw [div_le_iff₀ hΛ3pos]; linarith
              simpa [div_eq_mul_inv] using hdiv
            have hpos' : 0 < Λ ^ (-(C₁ * eexp H 0 + 2)) := rpow_pos_of_pos hΛpos _
            calc (2 : ℝ) ^ B * Λ ^ (-B)
                = ((2 : ℝ) ^ B * Λ ^ (-3 : ℝ)) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by rw [hsplit]; ring
              _ ≤ (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) :=
                  mul_le_mul_of_nonneg_right hΛ3 hpos'.le
          linarith
        -- P minimizes BTree.val s t Q (fun l => w (l + 1))
        have hmin_val : ∀ Q, IsPath t Q →
            BTree.val s t P (fun l => w (l + 1)) ≤ BTree.val s t Q (fun l => w (l + 1)) := by
          intro Q hQ
          have hQfac := hzall Q hQ
          have hws : ∀ l, l < n - 1 → w (l + 1) = Λ⁻¹ ^ 2 * extZ z (l + 1) := fun l hl => by
            dsimp only [w]; unfold extZ
            split_ifs <;> [rfl; omega]
          have hPeq := fdot_infNormal_add_pathD hn t Λ hΛne P hP z (fun l => w (l + 1)) hws
          have hQeq := fdot_infNormal_add_pathD hn t Λ hΛne Q hQ z (fun l => w (l + 1)) hws
          simp only [infOffset] at hzact hQfac
          have hΛ2pos : 0 < Λ ^ 2 := sq_pos_of_pos hΛpos
          have hmul : Λ ^ 2 * BTree.val s t P (fun l => w (l + 1)) ≤
              Λ ^ 2 * BTree.val s t Q (fun l => w (l + 1)) := by
            rw [hsdef]; linarith
          exact le_of_mul_le_mul_left hmul hΛ2pos
        intro h' hh' hneg'
        have hmem : infTransform h' ∈ HkInf :=
          List.mem_map.mpr ⟨h', Finset.mem_toList.mpr hh', rfl⟩
        have hndot : normalDot (n - 1) t P (infTransform h') < 0 := by
          rwa [← fdot_infNormal_eq_normalDot hn t P h']
        have hlv := hval_min s hs_pos hs_lt w hwpos hwdesc hw0_low hw0_up hwbox P hP hmin_val
          (infTransform h') hmem hndot
        have hid := sum_infTransform_log hn Λ hΛpos h' z hzpos
        have hlv' : κ * (-log (w 0)) ≤
            ∑ q : Fin n, h' q * log (z q) +
              2 * (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) := by
          exact le_trans hlv (le_of_eq hid)
        -- Bound `-log (w 0) ≥ log Λ - log 2`
        have hneglogw0 : log Λ - log 2 ≤ -log (w 0) := by
          have h1 := log_le_log (hwpos 0) hw0_up
          rw [log_mul (by norm_num) hs_pos.ne', hsdef, log_inv] at h1
          linarith
        -- Bound `|log Λ - log (z 0)| ≤ log (2n)`
        have habs_log : |log Λ - log (z ⟨0, hn⟩)| ≤ log (2 * (n : ℝ)) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [abs_le]
          constructor
          · have h1 := log_le_log (hzpos ⟨0, hn⟩) (hz2Λ ⟨0, hn⟩)
            rw [log_mul (by norm_num) hΛne] at h1
            have h2 : log 2 ≤ log (2 * (n : ℝ)) := log_le_log (by norm_num) (by linarith)
            linarith
          · have h1 := log_le_log (by positivity) hz0_low
            rw [log_div hΛne (by positivity)] at h1
            linarith
        have hsum_h_le : |∑ q : Fin n, h' q| ≤ hmaxH H :=
          le_trans (abs_sum_le_sum_abs _ _) (norm1_le_hmaxH hh')
        have hprod_le : 2 * (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) ≤
            2 * hmaxH H * log (2 * (n : ℝ)) := by
          have h1 : (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) ≤
              |(∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩))| := le_abs_self _
          rw [abs_mul] at h1
          have h2 : |∑ q : Fin n, h' q| * |log Λ - log (z ⟨0, hn⟩)| ≤
              hmaxH H * log (2 * (n : ℝ)) :=
            mul_le_mul hsum_h_le habs_log (abs_nonneg _) (hmaxH_nonneg H)
          linarith
        have hlogΛ_ge : Klog ≤ log Λ := by
          have h1 := log_le_log (exp_pos Klog) hΛKlog
          rwa [log_exp] at h1
        have hκlog : δ + 2 * hmaxH H * log (2 * (n : ℝ)) ≤ κ * (log Λ - log 2) := by
          have h1 : (δ + 2 * hmaxH H * log (2 * (n : ℝ))) / κ ≤ log Λ - log 2 := by
            rw [hKlog] at hlogΛ_ge; linarith only [hlogΛ_ge]
          have h2 := (div_le_iff₀ hκ).mp h1
          linarith only [h2]
        have hκw : κ * (log Λ - log 2) ≤ κ * (-log (w 0)) :=
          mul_le_mul_of_nonneg_left hneglogw0 hκ.le
        linarith only [hκlog, hκw, hlv', hprod_le]
      have hVy := sort_reduce N hNmono V hVswap y hmin_perm hsorted 1 (by simp)
      have hVy' : V y := by simpa using hVy
      have hdotπ : fdot (a₂ ⟨k, pm⟩) h = fdot N (h ∘ pm.symm) := hadot₂ ⟨k, pm⟩ h
      simp only [Sum.elim_inr] at hneg
      rw [hdotπ] at hneg
      have := hVy' (h ∘ pm.symm) (hsym h hh _) hneg
      have hre : ∑ q, (h ∘ pm.symm) q * log (y q) = ∑ q, h q * log (x q) :=
        Equiv.sum_comp pm.symm (fun q => h q * log (x q))
      linarith [hre]

end Persistence
end CRNT
