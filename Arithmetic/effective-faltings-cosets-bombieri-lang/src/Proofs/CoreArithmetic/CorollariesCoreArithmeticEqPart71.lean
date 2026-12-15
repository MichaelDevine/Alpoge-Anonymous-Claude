module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_14306 : IsPolynomialRingsEqPred132 := by
  rintro ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  by_contra! hle
  have log_height_le_lem_26 : 2 ^ k * (3 ^ k / 2 ^ k) + 3 ^ k % 2 ^ k = 3 ^ k := Nat.div_add_mod _ _
  have absDef_164 : 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  set q := 3 ^ k / 2 ^ k
  set r := 3 ^ k % 2 ^ k
  have h_eq_hyp_9302 : (2 : ℝ) ^ k * q + r = 3 ^ k := by exact_mod_cast log_height_le_lem_26
  have h_lt_hyp_1252 : (r : ℝ) < 2 ^ k := by exact_mod_cast absDef_164
  have h_le_hyp_16 : (2 : ℝ) ^ k ≤ r + q := by exact_mod_cast hle
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have hx : ((3 : ℝ) / 2) ^ k * 2 ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
  have hy : ((3 : ℝ) / 4) ^ k * 2 ^ k = (3 / 2) ^ k := by rw [← mul_pow]; norm_num
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hq : (q : ℝ) ≤ (3 / 2) ^ k := by nlinarith
  have hlt : ((3 : ℝ) / 2) ^ k < q + 1 := by nlinarith
  have h_eq_hyp_3334 : (q + 1 : ℝ) - (3 / 2) ^ k ≤ (3 / 4) ^ k := by nlinarith
  have := hk₀ k hk (q + 1)
  rw [abs_of_neg (by push_cast; linarith)] at this
  push_cast at this
  linarith

end Corollaries
