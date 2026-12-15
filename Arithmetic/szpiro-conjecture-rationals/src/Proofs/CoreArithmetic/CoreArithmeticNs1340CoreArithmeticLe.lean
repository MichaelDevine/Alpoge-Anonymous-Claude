module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpec

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340

theorem core_arithmetic_le_lem_120 {α β L t δ ρ : ℝ} (hL : 0 < L) (hs : L ≤ α + β) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) :
    δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, α + β = L + ξ := ⟨α + β - L, by ring⟩
  have h_ne_zero_hyp_416 : 0 ≤ ξ := by linarith
  have hα : α = t * (L + ξ) := by rw [← hξ, ht]
  have hβ : β = (1 - t) * (L + ξ) := by linarith
  have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2 = t * (1 - t) * (ξ * (2 * L + ξ)) := by
    rw [hα, hβ]; ring
  have h2 : t * (1 - t) * (ξ * (2 * L + ξ)) ≤ 1 / 4 * (ξ * (2 * L + ξ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t - 1 / 2)]) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, L / (4 * ρ) = k := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_758 : 0 ≤ k := hk ▸ by positivity
  have h_step_hyp_39216 : L = 4 * ρ * k := by rw [← hk]; field_simp
  rw [hk, hξ, add_sub_cancel_left]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : (ρ + (k + 1 / 2) * ξ) ^ 2 =
      1 / 4 * (ξ * (2 * L + ξ)) + (ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2) := by rw [h_step_hyp_39216]; ring
  have h4 : 0 ≤ ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2 := by positivity
  linarith

theorem core_arithmetic_le_lem_5582 {α β L t δ ρ a M c lam η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β)
    (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a) (hc : 0 ≤ c)
    (hη : 0 ≤ η) (val_fld_4140 : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have h1 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_120 hL hs ht hρ hδ) val_fld_4140
  have h2 := mul_le_mul_of_nonneg_left ha hα
  have h3 : t * c ≤ α * (c / L) := by
    have : t * L ≤ α := (mul_le_mul_of_nonneg_left hs matrix_linear_exists_lem_1318).trans_eq ht
    calc t * c = t * L * (c / L) := by field_simp
      _ ≤ α * (c / L) := mul_le_mul_of_nonneg_right this (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hs)
  have h5 := mul_nonneg hη hβ
  linarith

theorem core_arithmetic_eq_lem_21128 {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β) :
    ∃ t : Set.Icc (0 : ℝ) 1, t * (α + β) = α := by
  have h : 0 < α + β := hL.trans_le hs
  exact ⟨⟨α / (α + β), by positivity, (div_le_one h).2 (by linarith)⟩, div_mul_cancel₀ _ h.ne'⟩

theorem core_arithmetic_le_lem_1182 {P : Type} (F : LogPlacedTensorCost P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P) {L ρ a M c lam η : ℝ}
    (hL : 0 < L) (hkx : F.d k x = L) (matrix_linear_exists_lem_288 : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (val_fld_4140 : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs : L ≤ F.d k w + F.d w x := hkx ▸ F.tensor_liouville_le_lem_212 k w x
  obtain ⟨t, ht⟩ := core_arithmetic_eq_lem_21128 (F.tensor_liouville_eq_zero_lem_14 k w) (F.tensor_liouville_eq_zero_lem_14 w x) hL hs
  have core_arithmetic_mem_lem_832 := F.combinatoricsGraphDef_36 t.2 (hkx ▸ (matrix_linear_exists_lem_288 t).1) (hkx ▸ (matrix_linear_exists_lem_288 t).2) w
  rw [hkx, F.log_card_ne_zero_lem (pt t), F.log_card_ne_zero_lem x] at core_arithmetic_mem_lem_832
  exact ⟨t, core_arithmetic_le_lem_5582 (F.tensor_liouville_eq_zero_lem_14 k w) (F.tensor_liouville_eq_zero_lem_14 w x) hL hs t.2.1 ht hρ core_arithmetic_mem_lem_832 ha hc hη val_fld_4140 hM⟩

theorem log_le_lem_1226 {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  have hlt : Real.exp (-η) < 1 := (Real.exp_lt_exp.2 (neg_lt_zero.2 hη)).trans_eq Real.exp_zero
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (1 - Real.exp (-η)))
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_gt_atTop 0] with m hm hm0 s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hx : (m : ℝ) ≤ m * Real.exp s := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hs)
  have hd : 0 < ⌊m * Real.exp s⌋₊ := Nat.floor_pos.2 (hm1.trans hx)
  have diff_on_diff_exists_lem_8 : Real.log (m * Real.exp s) = Real.log m + s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  refine ⟨_, hd, ?_, diff_on_diff_exists_lem_8 ▸ Real.log_le_log (by exact_mod_cast hd) (Nat.floor_le (by positivity))⟩
  rw [← diff_on_diff_exists_lem_8, sub_eq_add_neg, ← Real.log_exp (-η), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 := (div_le_iff₀ (sub_pos.2 hlt)).1 (hm.trans hx)
  linarith [Nat.lt_floor_add_one (m * Real.exp s)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
