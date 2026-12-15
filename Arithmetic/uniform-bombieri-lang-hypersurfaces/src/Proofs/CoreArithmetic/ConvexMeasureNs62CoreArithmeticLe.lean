module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


theorem core_arithmetic_le_lem_6636 {p : ℕ} (hp : 10 ^ 40 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - 10 ^ 8 := by
  set x : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have h_eq_hyp_5498 : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ 40) ^ (1 / 4 : ℝ) := by
    rw [show (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 10) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_ne_zero_hyp_1438 : (10 : ℝ) ^ 10 ≤ x := by
    rw [h_eq_hyp_5498, hx]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by norm_num)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  norm_num at h_ne_zero_hyp_1438 ⊢
  linarith

end Corollaries.ConvexMeasureNs62
