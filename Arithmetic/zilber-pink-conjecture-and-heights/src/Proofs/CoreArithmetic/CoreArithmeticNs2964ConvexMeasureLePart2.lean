module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart78
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace PlacedTensorLiouville.Place.CoreArithmeticNs2964
open Closed2 Closed2.ConvexMeasureNs744
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z z' : FilteredRingGrading 𝔏}

theorem convex_measure_le_lem_2116 (S : 𝔏) : v.IsPolynomialRingsExistsPred102 S ∈ v.T.C Unit := (v.pure S).1

theorem matrix_le_lem_110 (S : 𝔏) : v.IsPolynomialRingsExistsPred102 S ≤ v.T.o := by simpa only [Closed2.matrix_mem_lem_262] using (v.pure S).2.1

theorem core_arithmetic_le_lem_4640 (z : FilteredRingGrading 𝔏) : (v.val_fld_6074 z).pt.1 ∈ v.T.C Unit := v.T.prop_fld_1106 Unit (v.val_fld_6074 z).pt.2

theorem core_arithmetic_le_lem_496 (hz : (range z.step).Finite) (c : ℝ) :
    v.IsPolynomialRingsExistsPred102 (z.step c) ≤ v.T.tensorPower c (v.val_fld_6074 z).pt.1 := by
  have hB := CoreArithmeticNs2964.convex_measure_le_lem_2116 v (z.step c)
  rw [← convex_measure_mem_lem_46 hB, ← add_neg_cancel c, core_arithmetic_eq_lem_15122 c (-c) hB]
  exact (submodule_abs_le_lem_32 c (v.T.submodule_lt_lem_10 _ _ hB) (core_arithmetic_le_lem_4640 v z)).2 ((v.prop_fld_572 z hz).1 ⟨c, rfl⟩)

theorem convex_measure_le_lem_688 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.val_fld_6074 z).pt.1 ≤ v.T.tensorPower (-M) (v.IsPolynomialRingsExistsPred102 (z.step c)) ⊔ v.T.tensorPower (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (FilteredRingGrading.convex_measure_eq_lem_3180 hz).convex_measure_exists_lem_244
  refine ⟨max M₀ R, le_max_left _ _, (v.prop_fld_572 z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := CoreArithmeticNs2964.convex_measure_le_lem_2116 v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, Place.matrix_eq_lem_1346, convex_measure_mem_lem_446, bot_le]
    refine le_sup_of_le_left (((submodule_abs_le_lem_32 _ (hB _) (hB _)).2 (v.IsPolynomialRingsExistsPred102.monotone (z.anti hc))).trans ?_)
    exact convex_measure_le_lem_3892 (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((submodule_abs_le_lem_32 _ (hB _) convex_measure_le_lem_1412).2 (matrix_le_lem_110 v _)).trans
      (convex_measure_le_lem_3892 (by linarith) convex_measure_le_lem_1412))

theorem core_arithmetic_le_lem_898 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.tensorPower c (v.val_fld_6074 z).pt.1 ≤ v.T.coreArithmeticDef_804 φ (v.IsPolynomialRingsExistsPred102 (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := convex_measure_le_lem_688 v hz (c - φ) c
  have hB := CoreArithmeticNs2964.convex_measure_le_lem_2116 v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.submodule_lt_lem_10 (-M) _ hB) (v.T.submodule_lt_lem_10 (-(c - φ)) _ convex_measure_le_lem_1412)
  have h1 := (submodule_abs_le_lem_32 c (core_arithmetic_le_lem_4640 v z) hs).2 hle
  rw [convex_measure_eq_lem_2176 c (v.T.submodule_lt_lem_10 _ _ hB) (v.T.submodule_lt_lem_10 _ _ convex_measure_le_lem_1412), ← core_arithmetic_eq_lem_15122 _ _ hB,
    ← core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_1412, show c + -(c - φ) = φ by ring] at h1
  have h2 := convex_measure_eq_lem_1074 (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, convex_measure_mem_lem_46 convex_measure_le_lem_1412, convex_measure_mem_lem_46 hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [Closed2.coreArithmeticDef_804, Closed2.matrix_mem_lem_262, ← h2, inf_sup_assoc_of_le _ (v.T.polynomial_rings_le_lem_388 φ hφ _ convex_measure_le_lem_1412)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem convex_measure_le_lem_3870 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.IsPolynomialRingsExistsPred102 (z.step c)) (v.T.coreArithmeticDef_804 φ (v.IsPolynomialRingsExistsPred102 (z'.step (c - φ))))).toReal
      ≤ dist (v.val_fld_6074 z) (v.val_fld_6074 z') := by
  have h1 := le_inf (core_arithmetic_le_lem_496 v hz c) (matrix_le_lem_110 v (z.step c))
  have h2 := inf_comm (v.T.tensorPower c (v.val_fld_6074 z').pt.1) v.T.o ▸ core_arithmetic_le_lem_898 v hz' c hφ
  refine (ENNReal.toReal_mono (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem _ _) ?_).trans (Closed2.convex_measure_le_lem_418 _ _)
  exact ((CoreArithmeticNs3730.convex_measure_le_lem_2076 _ h1 _).trans (CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ h2)).trans
    ((CoreArithmeticNs3730.convex_measure_le_lem_3536 _ _ _ _).trans (convex_measure_eq_lem_4098 c (core_arithmetic_le_lem_4640 v z) (core_arithmetic_le_lem_4640 v z')).le)

end PlacedTensorLiouville.Place.CoreArithmeticNs2964
