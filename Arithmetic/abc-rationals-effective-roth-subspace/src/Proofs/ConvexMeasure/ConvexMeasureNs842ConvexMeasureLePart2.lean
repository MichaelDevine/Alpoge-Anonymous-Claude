module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs842
open CoreArithmeticNs3666 ConvexMeasureNs262 CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem convex_measure_le_lem_1220 (w : ρ → K) (Z U : M.Sub Unit) : suppSumDef w (Z ⊓ U) ≤ Z.pow ρ ⊓ suppSumDef w U := by
  refine le_inf ?_ (abs_le_lem_1920 w inf_le_right)
  have h := sum_le_of_matrix_lem_28 (Matrix.of fun j (_ : Unit) => w j) Z
  rw [matrix_mem_lem_262] at h
  exact (abs_le_lem_1920 w inf_le_left).trans h

theorem card_le_lem_614 (z : M.F) : (convexMeasureDef_772 ρ z).integrable_integral_eq_of_tendsto_lem = Fintype.card ρ * z.integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integral_le_lem_112, FilteredRingGrading.integral_le_lem_112, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [convex_measure_eq_lem_3978, convex_measure_eq_lem_1920, card_eq_lem_550, ConvexMeasureNs826.card_lt_lem_30, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem convex_measure_le_lem_1642 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun i => z ⊞₂ y i) β).step b ≤ (convexMeasureDef_772 ρ z ⊞₂ convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b := by
  rw [FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun c hc => (convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (abs_le_lem_1920 _ split).trans ((ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12 _ _).trans_le (iSup_mono fun a => ?_))
  refine (convex_measure_le_lem_1220 _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).1 le_rfl i

omit [Fintype κ] in
theorem convex_measure_le_lem_3424 (d : ConvexMeasureNs2184 M M') (U : κ → M.Sub Unit) :
    matrixDef_148 v (fun i => d.matrixLinearDef_1292 Unit (U i)) ≤ d.matrixLinearDef_1292 ρ (matrixDef_148 v U) :=
  matrix_linear_le_of_matrix_lem_6 fun i => (d.map_le _ (U i)).trans ((d.matrixLinearDef_1292 ρ).mono (matrix_linear_le_of_matrix_lem_66 v U i))

omit [Fintype κ] in
theorem convex_measure_le_lem_2622 (d : ConvexMeasureNs2184 M M') (U : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 v fun i => d.matrixLinearDef_1292 Unit (U i)) ≤ matrixLinearDef_900 (matrixDef_148 v U) :=
  (core_arithmetic_le_lem_1328 (convex_measure_le_lem_3424 d U)).trans_eq (d.matrix_linear_eq_lem_8036 ρ _)

theorem convex_measure_le_of_matrix_lem {ι : Type} [Fintype ι] (C : M.ConvexMeasureClassesNs) {t : Matrix ρ ι K}
    (combinatorics_graph_eq_lem_462 : ∀ N : ConvexMeasureNs826.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.convexMeasureDef_832 ρ (S.map t) ≤ (C.convexMeasureDef_832 ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.convex_measure_eq_lem_6078
  rw [← hφ, ← hφ]
  refine (φ.mono ((CoreArithmeticNs170.matrix_linear_iff_lem_296.2 fun j => ?_).trans_eq (CoreArithmeticNs170.matrix_eq_lem_1476 t _))).trans_eq (φ.core_arithmetic_eq_lem_4674 t _)
  rcases h j.castSucc with hj | hj
  · have top : convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι S = ⊤ := by
      rw [← top_le_iff, ← convex_measure_eq_lem_5424 (C.submodule_le_of_witt_mvpoly_lem j) ι, convex_measure_iff_lem_56, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((combinatorics_graph_eq_lem_462 _).symm.trans (by rw [top]))
  · exact (convex_measure_eq_of_matrix_lem_30 _ t hj).le

theorem convex_measure_eq_lem_4184 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit (U i)) = matrixLinearDef_900 (matrixDef_148 v U) := by
  refine le_antisymm (convex_measure_le_lem_2622 C.core_arithmetic_le_of_poly_lem_2 U) ((C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ρ _).ge.trans (core_arithmetic_le_lem_1328 ?_))
  have image : ∀ {N : ConvexMeasureNs826.{u} K} (V : κ → N.Sub Unit),
      matrixDef_148 v V = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => matrix_eq_lem_654 (matrixMatrixDef_262 K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => c := fun c =>
    CoreArithmeticNs170.Sub.ext fun x => by
      rw [submodule_iff_lem_6, matrix_linear_iff_lem_6]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (convex_measure_le_of_matrix_lem C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6510 U))
  · rw [← matrix_linear_eq_lem_288, ← image]
    exact matrix_eq_lem_1822 core_arithmetic_eq_lem_15176
  · rw [pow]
    exact (h j).imp matrix_linear_le_lem_38 matrix_linear_le_lem_38

theorem card_le_lem_414 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit (U i)) ≤ Fintype.card κ * (matrixLinearDef_900 A - matrixLinearDef_900 B) := by
  have up : matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v fun _ => B) ≤ Fintype.card κ * (matrixLinearDef_900 A - matrixLinearDef_900 B) := by
    refine (sum_le_of_matrix_lem_12 v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (core_arithmetic_le_lem_1328 (hA i)) _
  have keep := convex_measure_eq_lem_4184 core_arithmetic_eq_lem_15176 C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : matrixLinearDef_900 (matrixDef_148 v fun _ => C.convexMeasureDef_832 Unit B) ≤ matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit (U i)) :=
    core_arithmetic_le_lem_1328 (matrix_mono_eq_lem_2 v fun i => (C.convexMeasureDef_832 Unit).mono (hB i))
  linarith

end PlacedTensorLiouville.ConvexMeasureNs842
