module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart13
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart34
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace PlacedTensorLiouville.Place.CoreArithmeticNs2964
open Closed2 Closed2.ConvexMeasureNs744
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z z' : FilteredRingGrading 𝔏}

theorem convex_measure_le_lem_2116 (S : 𝔏) : v.IsPolynomialRingsExistsPred102 S ∈ v.T.C Unit := (v.pure S).1

theorem matrix_le_lem_110 (S : 𝔏) : v.IsPolynomialRingsExistsPred102 S ≤ v.T.o := matrix_mem_lem_262 v.T.o ▸ (v.pure S).2.1

theorem core_arithmetic_le_lem_4640 (z : FilteredRingGrading 𝔏) : (v.val_fld_6074 z).pt.1 ∈ v.T.C Unit := v.T.prop_fld_1106 _ (v.val_fld_6074 z).pt.2

theorem core_arithmetic_le_lem_496 (hz : (range z.step).Finite) (c : ℝ) : v.IsPolynomialRingsExistsPred102 (z.step c) ≤ v.T.tensorPower c (v.val_fld_6074 z).pt.1 := by
  have le := (submodule_abs_le_lem_32 c (v.T.submodule_lt_lem_10 _ _ (convex_measure_le_lem_2116 v _)) (core_arithmetic_le_lem_4640 v z)).2 ((v.prop_fld_572 z hz).1 (mem_range_self c))
  rwa [← core_arithmetic_eq_lem_15122 _ _ (convex_measure_le_lem_2116 v _), add_neg_cancel, convex_measure_mem_lem_46 (convex_measure_le_lem_2116 v _)] at le

theorem convex_measure_le_lem_688 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.val_fld_6074 z).pt.1 ≤ v.T.tensorPower (-M) (v.IsPolynomialRingsExistsPred102 (z.step c)) ⊔ v.T.tensorPower (-c) v.T.o := by
  have hs := FilteredRingGrading.convex_measure_eq_lem_3180 hz
  obtain ⟨R, -, -, top⟩ := hs.convex_measure_exists_lem_244
  refine ⟨max M₀ R, le_max_left _ _, (v.prop_fld_572 z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((submodule_abs_le_lem_32 _ (convex_measure_le_lem_2116 v _) convex_measure_le_lem_1412).2 (matrix_le_lem_110 v _)).trans
      (convex_measure_le_lem_3892 (neg_le_neg h₁) convex_measure_le_lem_1412)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((submodule_abs_le_lem_32 _ (convex_measure_le_lem_2116 v _) (convex_measure_le_lem_2116 v _)).2 (v.IsPolynomialRingsExistsPred102.monotone (hs.anti h₁))).trans
      (convex_measure_le_lem_3892 (neg_le_neg (h₂.trans (le_max_right _ _))) (convex_measure_le_lem_2116 v _))).trans le_sup_left
  · rw [top β h₂, v.matrix_eq_lem_1346, convex_measure_mem_lem_446]
    exact bot_le

theorem core_arithmetic_le_lem_898 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.tensorPower c (v.val_fld_6074 z).pt.1 ≤ v.T.coreArithmeticDef_804 φ (v.IsPolynomialRingsExistsPred102 (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := convex_measure_le_lem_688 v hz (c - φ) c
  set S := v.IsPolynomialRingsExistsPred102 (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := convex_measure_le_lem_2116 v _
  have ho : v.T.o ∈ v.T.C Unit := convex_measure_le_lem_1412
  have IsSumEqZeroPred6 := (submodule_abs_le_lem_32 c (core_arithmetic_le_lem_4640 v z) ((v.T.C Unit).sup_mem (v.T.submodule_lt_lem_10 _ _ hS) (v.T.submodule_lt_lem_10 _ _ ho))).2 le
  rw [convex_measure_eq_lem_2176 _ (v.T.submodule_lt_lem_10 _ _ hS) (v.T.submodule_lt_lem_10 _ _ ho), ← core_arithmetic_eq_lem_15122 _ _ hS, ← core_arithmetic_eq_lem_15122 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at IsSumEqZeroPred6
  have pure := convex_measure_eq_lem_1074 (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, convex_measure_mem_lem_46 ho, convex_measure_mem_lem_46 hS] at pure
  refine (inf_le_inf_left _ IsSumEqZeroPred6).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.polynomial_rings_le_lem_388 φ hφ _ ho), inf_comm, pure, coreArithmeticDef_804, matrix_mem_lem_262]

theorem convex_measure_le_lem_3870 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.IsPolynomialRingsExistsPred102 (z.step c)) (v.T.coreArithmeticDef_804 φ (v.IsPolynomialRingsExistsPred102 (z'.step (c - φ))))).toReal ≤ dist (v.val_fld_6074 z) (v.val_fld_6074 z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (v.val_fld_6074 z).pt (v.val_fld_6074 z').pt) ?_) (convex_measure_le_lem_418 _ _)
  calc v.T.rel (v.IsPolynomialRingsExistsPred102 (z.step c)) (v.T.coreArithmeticDef_804 φ (v.IsPolynomialRingsExistsPred102 (z'.step (c - φ))))
      ≤ v.T.rel (v.IsPolynomialRingsExistsPred102 (z.step c)) (v.IsPolynomialRingsExistsPred102 (z.step c) ⊓ v.T.tensorPower c (v.val_fld_6074 z').pt.1) :=
        v.T.convex_measure_le_lem_3936 _ ((inf_le_inf_right _ (matrix_le_lem_110 v _)).trans (core_arithmetic_le_lem_898 v hz' c hφ))
    _ = v.T.rel (v.IsPolynomialRingsExistsPred102 (z.step c)) (v.T.tensorPower c (v.val_fld_6074 z').pt.1) := v.T.prop_fld_2318 _ _
    _ ≤ v.T.rel (v.T.tensorPower c (v.val_fld_6074 z).pt.1) (v.T.tensorPower c (v.val_fld_6074 z').pt.1) := v.T.convex_measure_le_lem_2076 (core_arithmetic_le_lem_496 v hz c) _
    _ = v.T.rel (v.val_fld_6074 z).pt.1 (v.val_fld_6074 z').pt.1 := convex_measure_eq_lem_4098 c (core_arithmetic_le_lem_4640 v z) (core_arithmetic_le_lem_4640 v z')

end PlacedTensorLiouville.Place.CoreArithmeticNs2964
