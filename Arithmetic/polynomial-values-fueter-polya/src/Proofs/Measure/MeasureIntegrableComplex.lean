module
public import Proofs.Measure.MeasureIntegralComplex15
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs4048
open UnitAddTorus MeasureTheory aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs1959

theorem continuous_of_complex_lem_12 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (sumDef_82 d n a) := by
  unfold sumDef_82
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem norm_le_lem_253 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖sumDef_82 d n a t‖ ^ 2 ≤ (finsetDef_77 d n).card * complexNormSumDef_2 d n a := by
  have h1 : ‖sumDef_82 d n a t‖ ≤ ∑ x ∈ finsetDef_77 d n, ‖a x‖ := by
    unfold sumDef_82
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := finsetDef_77 d n) (f := fun x => ‖a x‖)
  calc ‖sumDef_82 d n a t‖ ^ 2 ≤ (∑ x ∈ finsetDef_77 d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [complexNormSumDef_2] using h2

theorem norm_card_le_of_complex_lem_14 (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖sumDef_82 d n a t‖ ^ p ≤
      ((finsetDef_77 d n).card * complexNormSumDef_2 d n a) ^ ((p - 4) / 2) * ‖sumDef_82 d n a t‖ ^ (4 : ℝ) := by
  set r := ‖sumDef_82 d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact norm_le_lem_253 d n a t

end AuxNs1959

open AuxNs1959 in
theorem aux_lem_30593 : AuxNs1959 := by
  intro p hp d n a
  have hc := continuous_of_complex_lem_12 d n a
  have hint : Integrable fun t => ‖sumDef_82 d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => norm_card_le_of_complex_lem_14 p hp d n a t)

end aux_sym_5167.AuxNs6785.AuxNs4048
