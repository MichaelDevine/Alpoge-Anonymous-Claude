module
public import Proofs.ConvexMeasure.HeightsMatrixLinear14

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_8 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_eventually_lem_44).mono_left R.hU

theorem core_arithmetic_eventually_lem_84 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) := by
  filter_upwards [S.tendsto_eventually_lem_8.eventually_ge_atTop 1, R.hU (R.matrix_eq_zero_lem_168.eventually_ge_atTop 1),
    R.hU S.exp_le_lem_62] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem convex_measure_eventually_lem_100 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.core_arithmetic_eventually_lem_84] with i ⟨hl, matrix_eq_zero_lem_168, _⟩
  exact mul_pos (pow_pos (by linarith) 2) (by linarith)

theorem _root_.PlacedTensorLiouville.Heights.ConvexMeasureNs2052.core_arithmetic_eventually_lem_122 (R : ConvexMeasureNs2052) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have hT := R.hU (((tendsto_rpow_atTop (sub_pos.2 h)).comp R.matrix_eq_zero_lem_168).eventually_ge_atTop (|K| / ε))
  filter_upwards [R.hU (R.matrix_eq_zero_lem_168.eventually_gt_atTop 0), hT] with i hi hk
  have hk' : |K| ≤ ε * R.J i ^ (t - s) := (div_le_iff₀' hε).1 hk
  have hs : 0 ≤ R.J i ^ s := Real.rpow_nonneg hi.le s
  calc K * R.J i ^ s ≤ (ε * R.J i ^ (t - s)) * R.J i ^ s :=
        mul_le_mul_of_nonneg_right ((le_abs_self K).trans hk') hs
    _ = ε * R.J i ^ t := by rw [mul_assoc, ← Real.rpow_add hi, sub_add_cancel]

theorem core_arithmetic_eventually_lem_76 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.core_arithmetic_eventually_lem_122 K h hε, S.core_arithmetic_eventually_lem_84] with i hi ⟨hl, matrix_eq_zero_lem_168, _⟩
  rw [Real.rpow_one] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl)

theorem log_le_lem_544 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  have prop_fld_1538 : 0 < 2 + B * a := by positivity
  filter_upwards [S.core_arithmetic_eventually_lem_84, S.core_arithmetic_eventually_lem_76 (C * Real.log (2 + B * a)) (s := 1 / 2) (by norm_num)
    (half_pos hε), S.core_arithmetic_eventually_lem_76 (12 * C) (s := 3 / 4) (by norm_num) (half_pos hε)]
    with i ⟨hl, matrix_eq_zero_lem_168, h_le_hyp_4776⟩ h1 h2 ρ h_lt_hyp_894 hρ
  have h_lt_hyp_1466 : 0 < R.J i := by linarith
  have hle : ∀ x : ℝ, x ≤ 1 → R.J i ^ x ≤ R.J i := fun x hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 hx
  have h_le_hyp_8448 := h_le_hyp_4776.trans (hle _ (by norm_num))
  have h_le_hyp_4602 := hρ.trans (hle _ (by norm_num))
  have hx0 : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
  have hx : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ 3 := by
    have : ρ * (S.lam i * R.J i) ≤ R.J i ^ 3 := by
      calc ρ * (S.lam i * R.J i) ≤ R.J i * (R.J i * R.J i) := by gcongr
        _ = R.J i ^ 3 := by ring
    have h3 : 1 ≤ R.J i ^ 3 := one_le_pow₀ matrix_eq_zero_lem_168
    nlinarith [mul_nonneg hB ha]
  have hL : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      Real.log (2 + B * a) + 12 * R.J i ^ (1 / 4 : ℝ) := by
    have diff_on_diff_exists_lem_8 : Real.log (R.J i) ≤ R.J i ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div h_lt_hyp_1466.le (by norm_num)
    calc _ ≤ Real.log ((2 + B * a) * R.J i ^ 3) := Real.log_le_log (by linarith) hx
      _ = Real.log (2 + B * a) + 3 * Real.log (R.J i) := by
        rw [Real.log_mul prop_fld_1538.ne' (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ _ := by linarith
  have hsplit : R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 / 4 : ℝ) = R.J i ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add h_lt_hyp_1466]
    norm_num
  calc C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i)))
      ≤ C * R.J i ^ (1 / 2 : ℝ) * (Real.log (2 + B * a) + 12 * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρ hC) hL (Real.log_nonneg (by linarith))
          (by positivity)
    _ = C * Real.log (2 + B * a) * R.J i ^ (1 / 2 : ℝ) + 12 * C * R.J i ^ (3 / 4 : ℝ) := by
        rw [← hsplit]; ring
    _ ≤ ε / 2 * ((S.lam i : ℝ) ^ 2 * R.J i) + ε / 2 * ((S.lam i : ℝ) ^ 2 * R.J i) :=
        add_le_add h1 h2
    _ = ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by ring

theorem log_le_lem_1068 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.core_arithmetic_eventually_lem_84, R.core_arithmetic_eventually_lem_122 (2 * C * e ^ 4) (s := 1 / 10) (t := 1) (by norm_num) hε]
    with i ⟨hl, matrix_eq_zero_lem_168, h_le_hyp_4776⟩ hK r hr0 hr
  rw [Real.rpow_one] at hK
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  calc C * r ^ 3 * Real.log (2 * r) ≤ C * r ^ 3 * (2 * r) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = 2 * C * r ^ 4 := by ring
    _ ≤ 2 * C * (e * S.lam i) ^ 4 := by gcongr
    _ = (S.lam i : ℝ) ^ 2 * (2 * C * e ^ 4 * (S.lam i : ℝ) ^ 2) := by ring
    _ ≤ (S.lam i : ℝ) ^ 2 * (ε * R.J i) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity)).trans hK) (by positivity)
    _ = ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by ring

theorem tendsto_eq_lem_392 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 a) := by
    simpa using S.tendsto_eventually_lem_8.inv_tendsto_atTop.const_add (a : ℝ)
  have hpos := S.tendsto_eventually_lem_8.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42 ?_ ?_ <;>
    filter_upwards [hpos] with i hi <;> push_cast
  · rw [le_div_iff₀ hi]
    exact le_max_of_le_right (Nat.le_ceil _)
  · rw [div_le_iff₀ hi, add_mul, inv_mul_cancel₀ hi.ne']
    exact max_le (by nlinarith [a.2]) (Nat.ceil_lt_add_one (by positivity)).le

theorem core_arithmetic_eventually_of_tendsto_lem_4 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually (gt_mem_nhds hc), S.tendsto_eventually_lem_8.eventually_gt_atTop 0]
    with i h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
