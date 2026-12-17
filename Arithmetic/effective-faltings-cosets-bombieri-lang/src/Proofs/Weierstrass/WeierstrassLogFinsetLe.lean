module
public import Proofs.Polynomial.PolyPrimeLog3

@[expose] public section

namespace AuxNs3019

open Real WeierstrassCurve

private theorem log_le_lem_118 (A B : ℤ) : Real.log 2 ≤ logDef_64 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem log_sum_le_lem_5 (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem log_sum_le_of_finset_lem_45 {c : ℝ}
    (hc : logFinsetSumDef_26 c) {A B : ℤ} (hd : aux_sym_2112 A B ≠ 0) (S : Finset ℕ)
    (Q : auxDef_2138 A B) (hQ : finsetDef_169 S Q) :
    Q.naiveHeight ≤ c * (1 + logDef_64 A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have h_step_12015 : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [weierstrassDef_71] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y h_step_12015 hQ

theorem aux_lem_24027 : auxDef_1503 := by
  intro c D hH h_step_38974 hSup h_step_35765 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := h_step_35765
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := logDef_64 A B
  set s := ∑ p ∈ S, Real.log p
  have h_step_3617 : Real.log 2 ≤ J := log_le_lem_118 A B
  have aux_sym_5417 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_step_30711 : (2 : ℝ) / 3 < J := lt_of_lt_of_le aux_sym_5417 h_step_3617
  have aux_sym_5952 : 0 < J := by linarith
  have hs : 0 ≤ s := log_sum_le_lem_5 S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have h_step_21241 : ((auxDef_349 : ℕ) : ℝ) = 8 := by norm_num [auxDef_349]
  have h_step_30468 : filterDef_7 (n • P) = (n : ℝ) ^ 2 * filterDef_7 P := hH.2.1 A B hd P n
  have aux_sym_8976 : 1 / (D : ℝ) * J ≤ filterDef_7 P := hL A B hd hR P hP
  have h_step_18966 : filterDef_7 (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (h_step_38974 A B hd (n • P))).2
    rw [h_step_21241] at this
    linarith
  have h_step_38231 := log_sum_le_of_finset_lem_45 hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * filterDef_7 P :=
    mul_le_mul_of_nonneg_left aux_sym_8976 hX
  have h_step_7688 : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have h_step_2030 : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left h_step_30711.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [h_step_21241, hgoal, le_div_iff₀ aux_sym_5952]
  nlinarith [mul_le_mul_of_nonneg_left h_step_2030 hD.le]

end AuxNs3019
