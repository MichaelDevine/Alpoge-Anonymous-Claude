module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216
import all Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.ConvexMeasure.ConvexMeasureNs1282IntegralLe56

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2200
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

open ConvexMeasureNs1282 in
theorem tensor_liouville_eq_lem_190 [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (T : WittSubspaceNs138 D η l) (n : ℕ) :
    ∃ T' : CoreArithmeticNs106 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq sum_ne_zero_of_abs_lem using T.step
  have hG := T.good
  have hf := fun j => (O j).convex_measure_prop_lem_18 h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (convexMeasureDef_394 (T.G j)).up n
    q j := (T.q j).up n
    convex_measure_eq_zero_lem_32 E := by rw [T.zero]
    convex_measure_le_lem_3974 j hj := convex_measure_le_lem_4338 hj (hG j).convex_measure_eq_lem_1910
    zmod_le_fld j hj E E' := convex_measure_le_of_zmod_lem_160 hj _
    convex_measure_eq_of_zmod_lem_152 j hj β E := convex_measure_eq_of_zmod_lem_180 hj (hG j).unit β
    convex_measure_prop_lem_922 j j' := T.core_arithmetic_le_lem_6642 h
    convex_measure_eq_lem_6666 j hj := convex_measure_eq_lem_218 hj (hG j).convex_measure_eq_lem_1910.eqv ((hG j).abs_eq_lem_1510 h)
    convex_measure_eq_lem_2468 j hj E hE := ⟨((hG j).zmod_lt_lem_36 h hj).2.2.2.2.1 E hE, (hG j).finrank_abs_zmod_eq_lem h (convex_measure_le_lem_882 hj hE)⟩
    convex_measure_lt_lem_296 j hj := ((hG j).zmod_lt_lem_36 h hj).2.2.2.2.2
    prop_fld_660 j hj L L' hL := by simpa only [one_smul] using convex_measure_eq_lem_1906 h (hG j) hj (hG' j) hL
    convex_measure_eq_lem_4822 j hj := convex_measure_le_lem_4338 hj (hf j).convex_measure_eq_lem_1910
    zmod_eq_lem_384 j hj := convex_measure_eq_lem_218 hj (hf j).convex_measure_eq_lem_1910.eqv ((hG j).zmod_eq_lem_384 h)
    log_lt_fld j hj E hE := ((hG j).log_eq_lem_234 h (convex_measure_le_lem_882 hj hE)).2
    zmod_lt_fld j hj E E' := convex_measure_le_of_zmod_lem_160 hj _
    convex_measure_eq_lem_6112 j hj := ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hj ((hG j).convex_measure_eq_lem_6112 h)
    convex_measure_eq_of_zmod_lem_124 j hj L L' hL := by simpa only [one_smul] using convex_measure_eq_lem_1906 h (hG j) hj (hf j) hL
    prop_fld_1912 j hj := ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    prop_fld_360 j hj := convex_measure_le_lem_4338 hj (hq j).convex_measure_eq_lem_1910
    zmod_lt_fld_4 j hj E E' := convex_measure_le_of_zmod_lem_160 hj _
    ideal_eq_lem_464 j hj β E := convex_measure_eq_of_zmod_lem_180 hj (fun β _ => (hq j).tensor_liouville_prop_lem_2 h (hG j) β) β
    prop_fld_1098 j hj := ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    core_arithmetic_eq_lem_5852 j hj := convex_measure_eq_lem_1050 hj (hq j).convex_measure_eq_lem_1910.eqv (hq j).le
    prop_fld_494 j hj E hE := log_sqrt_le_of_zmod_lem h (hG j) (hq j) hj.le (convex_measure_le_lem_882 hj hE)
    prop_fld_2078 j hj L L' := convex_measure_eq_lem_1906 h (hG j) hj (hq j)
    convex_measure_prop_lem_406 j hj α := convex_measure_prop_lem_406 h (hG j) hj (hG' j)
    convex_measure_eq_lem_6164 j hj α hα α' hα' E := convex_measure_eq_lem_6164 h (hG j) hj (hG' j) hα hα'
    convex_measure_eq_lem_5984 j hj α hα L L' := convex_measure_eq_lem_5984 h (hG j) hj (hG' j) hα
    convex_measure_prop_lem_1822 j hj α hα E E' := convex_measure_prop_lem_1822 h (hG j) hj (hG' j) (hq j) hα
    convex_measure_prop_lem_1452 j hj x hx E₁ E₂ := convex_measure_prop_lem_1452 h (hG j) hj (hG' j) (hq j) hx
    convex_measure_le_lem_3728 j hj ρ hρ := convex_measure_le_lem_3728 h (hG j) hj (hq j) hρ (sum_ne_zero_of_abs_lem j ρ hρ)
    zmod_le_fld_4 j hj c ϱ h_lt_hyp_82 E E' := convex_measure_eq_lem_4598 h (hG j) hj h_lt_hyp_82
    convex_measure_prop_of_exp_card_lem_6 j hj α hα C E₁ E₂ s := convex_measure_prop_of_exp_card_lem_6 h (hG j) hj (hG' j) hα C s
    convex_measure_prop_of_card_zmod_lem_12 j hj C E₁ E₂ s := convex_measure_prop_of_card_zmod_lem_12 h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2200
