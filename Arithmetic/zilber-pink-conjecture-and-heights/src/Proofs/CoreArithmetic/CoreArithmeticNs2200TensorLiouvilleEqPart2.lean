module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part2
import all Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1282ConvexMeasureEqPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2200
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

open ConvexMeasureNs1282 in
theorem tensor_liouville_eq_lem_190 [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (T : WittSubspaceNs138 D η l) (n : ℕ) :
    ∃ T' : CoreArithmeticNs106 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq norm_sum_eq_lem_28 using fun j => id (T.step j)
  have finrank_exists_lem_34 := fun {j} (hj : j ≤ n) => (hG j).zmod_lt_lem_36 h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (convexMeasureDef_394 (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (finrank_exists_lem_34 hj).1, fun _ hj _ _ => convex_measure_le_of_zmod_lem_160 hj _,
    fun _ hj => (finrank_exists_lem_34 hj).2.2.2.1, fun _ _ => T.core_arithmetic_le_lem_6642 h, fun _ hj => (finrank_exists_lem_34 hj).2.2.1,
    fun j hj _ hE => ⟨(finrank_exists_lem_34 hj).2.2.2.2.1 _ hE, (hG j).finrank_abs_zmod_eq_lem h (convex_measure_le_lem_882 hj hE)⟩,
    fun _ hj => (finrank_exists_lem_34 hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using convex_measure_eq_lem_1906 h (hG j) hj (hG' j) hL,
    fun j hj => convex_measure_le_lem_4338 hj ((hG j).convex_measure_eq_lem_4822 h),
    fun j hj => convex_measure_eq_lem_218 hj ((hG j).convex_measure_eq_lem_4822 h).eqv ((hG j).zmod_eq_lem_384 h),
    fun j hj _ hE => ((hG j).log_eq_lem_234 h (convex_measure_le_lem_882 hj hE)).2, fun _ hj _ _ => convex_measure_le_of_zmod_lem_160 hj _,
    fun j hj => core_arithmetic_le_lem_6642 hj ((hG j).convex_measure_eq_lem_6112 h), fun j hj _ _ hL => by
      rw [← core_arithmetic_eq_lem_5634 j.le_succ hj (T.G j)]; exact convex_measure_eq_lem_2878 hj (fun _ _ => (hG j).convex_measure_eq_of_zmod_lem_124 h) hL,
    fun j hj => core_arithmetic_le_lem_6642 hj ((hG' j).mono h (hG j) ((O j).convex_measure_prop_lem_18 h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]),
    fun j hj => convex_measure_le_lem_4338 hj (hq j).convex_measure_eq_lem_1910, fun _ hj _ _ => convex_measure_le_of_zmod_lem_160 hj _,
    fun j hj β _ => convex_measure_eq_of_zmod_lem_180 hj (fun β _ => (hq j).tensor_liouville_prop_lem_2 h (hG j) β) β,
    fun j hj => core_arithmetic_le_lem_6642 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => convex_measure_eq_lem_1050 hj (hq j).convex_measure_eq_lem_1910.eqv (hq j).le,
    fun j hj _ hE => log_sqrt_le_of_zmod_lem h (hG j) (hq j) hj.le (convex_measure_le_lem_882 hj hE),
    fun j hj _ _ => convex_measure_eq_lem_1906 h (hG j) hj (hq j),
    fun j hj _ => convex_measure_prop_lem_406 h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => convex_measure_eq_lem_6164 h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => convex_measure_eq_lem_5984 h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => convex_measure_prop_lem_1822 h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => convex_measure_prop_lem_1452 h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => convex_measure_le_lem_3728 h (hG j) hj (hq j) hρ (norm_sum_eq_lem_28 j ρ hρ),
    fun j hj _ _ h_lt_hyp_82 _ _ => convex_measure_eq_lem_4598 h (hG j) hj h_lt_hyp_82,
    fun j hj _ hα C _ _ s => convex_measure_prop_of_exp_card_lem_6 h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => convex_measure_prop_of_card_zmod_lem_12 h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2200
