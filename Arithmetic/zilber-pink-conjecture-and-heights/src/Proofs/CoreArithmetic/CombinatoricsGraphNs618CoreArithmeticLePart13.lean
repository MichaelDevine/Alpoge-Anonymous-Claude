module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
open AnalyticZeroFree

theorem core_arithmetic_le_lem_3690 {T β Λ : ℝ} {a cH aH c : ℕ} (h_le_hyp_13692 : 100 ≤ T) (h_step_hyp_55652 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (h_mem_hyp_4096 : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (h_eq_hyp_1426 : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_2972 : 1 ≤ β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : 1 ≤ β * T := by nlinarith
  have h_step_hyp_19836 : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ val_fld_5822 hm).trans h_step_hyp_55652
  have h_step_hyp_35408 : T ≤ T ^ a := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_214 : β * T ^ a ≤ (β * T) ^ a := CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by omega)
  have h_le_hyp_1442 : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (val_fld_5822.trans h_step_hyp_35408)
  have h_step_hyp_416 : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_mem_hyp_4096]; ring_nf
  have h_le_hyp_9600 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(h_step_hyp_35408.trans (le_mul_of_one_le_left (by positivity) h_le_hyp_2972)).trans (le_self_pow₀ h_le_hyp_1442 (by omega)),
    by rw [one_div]; exact inv_anti₀ val_fld_2864 h_step_hyp_35408, ?_, ?_, h_step_hyp_416⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_hyp_19836 _ h_eq_hyp_1426)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 hc
      _ ≤ Λ := hΛ

theorem core_arithmetic_le_lem_5344 {T β Λ G e : ℝ} {CoreArithmeticNs966 mvpoly_poly_det_exists_lem_2 c : ℕ} (h_le_hyp_13692 : 100 ≤ T) (h_step_hyp_55652 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (h_step_hyp_58986 : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * CoreArithmeticNs966))⁻¹)
    (h_diff_on_diff_hyp_6 : 20 ≤ mvpoly_poly_det_exists_lem_2) (hc : 20 * (mvpoly_poly_det_exists_lem_2 + 20 * CoreArithmeticNs966) ≤ c) (h_eq_hyp_1426 : 4 * (20 * CoreArithmeticNs966 + 20) ≤ c) (h_compact_hyp_6 : 1 ≤ CoreArithmeticNs966) :
    T ^ 20 ≤ max G ((β * T) ^ mvpoly_poly_det_exists_lem_2) ∧ (T ^ (20 * CoreArithmeticNs966))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * CoreArithmeticNs966))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ mvpoly_poly_det_exists_lem_2) / (T ^ (20 * CoreArithmeticNs966))⁻¹) ^ 20 ≤ Λ := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_2972 : 1 ≤ β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : 1 ≤ β * T := by nlinarith
  have h_lt_hyp_1016 : 0 < T ^ 20 := by positivity
  have h_lt_hyp_1882 : T ^ 20 ≤ T ^ (20 * CoreArithmeticNs966) := pow_le_pow_right₀ val_fld_5822 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ h_lt_hyp_1016 h_lt_hyp_1882, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
      _ ≤ (β * T) ^ mvpoly_poly_det_exists_lem_2 := pow_le_pow_right₀ h_mem_hyp_3552 h_diff_on_diff_hyp_6
  · have h : ((T ^ (20 * CoreArithmeticNs966))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * CoreArithmeticNs966 + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ val_fld_5822 h_eq_hyp_1426).trans h_step_hyp_55652)
  · rcases le_total G ((β * T) ^ mvpoly_poly_det_exists_lem_2) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * CoreArithmeticNs966) ≤ (β * T) ^ (20 * CoreArithmeticNs966) := by
        gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
      calc ((β * T) ^ mvpoly_poly_det_exists_lem_2 * T ^ (20 * CoreArithmeticNs966)) ^ 20 ≤ ((β * T) ^ mvpoly_poly_det_exists_lem_2 * (β * T) ^ (20 * CoreArithmeticNs966)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (mvpoly_poly_det_exists_lem_2 + 20 * CoreArithmeticNs966)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ h_step_hyp_58986
      have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 he0 hee) 20

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
