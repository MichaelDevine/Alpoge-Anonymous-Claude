module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma core_arithmetic_lt_lem_902 {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma core_arithmetic_eq_lem_12774 {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma core_arithmetic_eq_lem_7336 {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [core_arithmetic_eq_lem_12774 hδ, h2]
  field_simp
  ring

private lemma core_arithmetic_le_lem_1536 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [core_arithmetic_eq_lem_12774 hδ, h2]
  linarith

private lemma core_arithmetic_le_lem_2930 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have h_le_hyp_4398 : 0 ≤ N ^ b := rpow_nonneg hN b
  have h_lt_hyp_1186 : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow h_lt_hyp_1186.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK h_le_hyp_4398, ← rpow_mul hN]

private lemma core_arithmetic_eq_lem_5106 (m : ℕ) :
    (1 : ℝ) / ((szpiroIndex m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [szpiroIndex]
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_1422 : IsCoreArithmeticEqPred354 := by
  intro hInt h_le_hyp_8720 K hK m x y hxy h_step_hyp_26672
  have hε := core_arithmetic_eq_lem_5106 m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (szpiroIndex m)) 1 : ℕ) : ℝ) with h_step_hyp_52958
  have h_le_hyp_13040 : 1 ≤ K' := by
    rw [h_step_hyp_52958]
    exact_mod_cast le_max_right _ _
  have log_height_abs_le_lem : NaturalInequalityAt (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact core_arithmetic_lt_lem_902 (hK _) (by rw [h_step_hyp_52958]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have prop_fld_734 : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h_eq_hyp_1224 := h_le_hyp_8720 _ _ hε0 prop_fld_734 h_le_hyp_13040 (hInt _ _ log_height_abs_le_lem) x y hxy h_step_hyp_26672
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := core_arithmetic_le_lem_2930 hM (Nat.cast_nonneg _) ha h_eq_hyp_1224
  rw [core_arithmetic_eq_lem_7336 hδ] at h
  refine h.trans ?_
  have deriv_coeff_nat_deg_le_lem_6 : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le h_le_hyp_13040 (by exact_mod_cast core_arithmetic_le_lem_1536 hδ hδ1)
  rw [rpow_natCast] at deriv_coeff_nat_deg_le_lem_6
  rw [abelianHeightsDef_698, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (rpow_nonneg (Nat.cast_nonneg _) _)

end Corollaries
