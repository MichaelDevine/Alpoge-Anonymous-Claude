import Mathlib

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs3574

open Filter

private theorem convex_measure_le_lem_2408 {u c : ℝ} {D m a : ℕ} (hu : 2 ≤ u) (hc : c ≤ 2 ^ m) (ha : D + m ≤ a) :
    c * u ^ D ≤ u ^ a := by
  have hu1 : 1 ≤ u := by linarith
  have h_le_hyp_4158 : (2 : ℝ) ^ m ≤ u ^ m := pow_le_pow_left₀ (by norm_num) hu m
  calc c * u ^ D ≤ u ^ m * u ^ D :=
        mul_le_mul_of_nonneg_right (hc.trans h_le_hyp_4158) (pow_nonneg (by linarith) _)
    _ = u ^ (D + m) := by rw [pow_add, mul_comm]
    _ ≤ u ^ a := pow_le_pow_right₀ hu1 ha

theorem core_arithmetic_le_lem_2052 (C₀ C : ℝ) (D₀ D K : ℕ) (hK : 1 ≤ K) (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ u δ : ℝ, 2 ≤ u → 0 < δ → δ ≤ C₀ * u ^ D₀ →
      C₀ * u ^ D₀ ≤ u ^ a ∧ (δ / u ^ a) ^ a ≤ 1 ∧ (δ / u ^ a) ^ a ≤ δ ^ K / (C * u ^ D) := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (K + (D₀ + m₀) + (D + m₁))] with a ha u δ hu hδ h_mem_hyp_3756
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h1 : C₀ * u ^ D₀ ≤ u ^ a := convex_measure_le_lem_2408 hu hm₀.le (by omega)
  have hua : 0 < u ^ a := pow_pos hu0 a
  have hx0 : 0 ≤ δ / u ^ a := div_nonneg hδ.le hua.le
  have hx1 : δ / u ^ a ≤ 1 := (div_le_one hua).mpr (h_mem_hyp_3756.trans h1)
  refine ⟨h1, pow_le_one₀ hx0 hx1, ?_⟩
  have h_le_hyp_14488 : K ≤ a := by omega
  have hCD : C * u ^ D ≤ u ^ (a * K) := convex_measure_le_lem_2408 hu hm₁.le (by nlinarith)
  have h_lt_hyp_1224 : 0 < C * u ^ D := mul_pos hC (pow_pos hu0 D)
  calc (δ / u ^ a) ^ a ≤ (δ / u ^ a) ^ K := pow_le_pow_of_le_one hx0 hx1 h_le_hyp_14488
    _ = δ ^ K / u ^ (a * K) := by rw [div_pow, pow_mul]
    _ ≤ δ ^ K / (C * u ^ D) := div_le_div_of_nonneg_left (pow_nonneg hδ.le K) h_lt_hyp_1224 hCD

end Arithmetic2.Hyperbolic.CoreArithmeticNs3574
