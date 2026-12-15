module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

section Elements
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem matrix_eq_lem_1254 {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.convex_measure_eq_lem_4092 B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122, core_arithmetic_eq_lem_248]
    refine Submodule.add_mem _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx.1, rfl⟩) ?_
    exact (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hB) hx.2
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro a ha
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248]
      ext k
      simp

theorem matrix_eq_lem_664 (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.convex_measure_eq_lem_4092 B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols G 1) ⊥ ⊓
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, Submodule.mem_bot,
    matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show arithmeticAction A.M.W G 0 + 0 = 0
    simp

theorem matrix_le_lem_56 {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.convex_measure_eq_lem_4092 (S'.map G) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro a ha
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨Sum.elim a (-(arithmeticAction A.M.W G a)), ?_, ?_⟩
  · simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10,
      Submodule.mem_bot, matrix_eq_lem_122, core_arithmetic_eq_lem_248]
    refine ⟨⟨(CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84]
    simp

end Elements

theorem log_card_le_of_matrix_inj_lem {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (h_le_hyp_7400 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ g) N) :
    d.deg S - d.deg S' - (ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 S') * Real.log N -
        3 * coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (MatrixLinearNs110.IsAbsExistsPred156 g S) - d.deg (MatrixLinearNs110.IsAbsExistsPred156 g S') := by
  classical
  set G : Matrix κ ι ℚ := matrixMatrixDef_262 ℚ g with h_step_hyp_17858
  set B : A.M.Sub κ := MatrixLinearNs110.IsAbsExistsPred156 g S' with h_step_hyp_21066
  set X : A.M.Sub (ι ⊕ κ) := MatrixLinearNs110.matrix_linear_prop_lem_1388 S B with h_step_hyp_53260
  have hB : A.ConvexMeasureNs104 B := MatrixLinearNs110.matrix_eq_lem_2464 _ hS'
  have hX : A.ConvexMeasureNs104 X := MatrixLinearNs110.convex_measure_eq_lem_7706 hS hB
  have h_eq_hyp_8844 : B ≤ S.map G := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hle
  have h_step_hyp_40990 : ConvexMeasureNs826.matrixLinearDef_900 B = ConvexMeasureNs826.matrixLinearDef_900 S' := CoreArithmeticNs3200.matrix_linear_eq_of_matrix_inj_lem hg S'
  have h_le_hyp_10438 : ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.IsAbsExistsPred156 g S) = ConvexMeasureNs826.matrixLinearDef_900 S := CoreArithmeticNs3200.matrix_linear_eq_of_matrix_inj_lem hg S
  have val_fld_4070 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.matrix_eq_lem_1224 hS hB G (1 : Matrix κ κ ℚ) val_fld_4070
  set core_arithmetic_eq_lem_25240 : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with h_eq_hyp_1834
  have hnorm : IsAbsMatrixLePred core_arithmetic_eq_lem_25240 N := by
    intro k j
    cases j with
    | inl i => simpa [h_eq_hyp_1834] using h_le_hyp_7400 k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [h_eq_hyp_1834]
      · simp [h_eq_hyp_1834, Matrix.one_apply_ne hk]
  have h_step_hyp_55810 : X.map core_arithmetic_eq_lem_25240 ≤ S.map G := by
    rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [h_step_hyp_53260, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, h_eq_hyp_1834, matrix_eq_lem_122, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
    refine Submodule.add_mem _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h_eq_hyp_8844) hx.2
  have h_step_hyp_6798 : ConvexMeasureNs826.matrixLinearDef_900 (X.map core_arithmetic_eq_lem_25240) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := (ConvexMeasureNs826.core_arithmetic_le_lem_1328 h_step_hyp_55810).trans_eq h_le_hyp_10438
  have bN := d.matrix_linear_le_of_matrix_lem_64 hX h_le_hyp_1950 hnorm
  have wittSumDef_2 := d.matrix_card_le_lem_20 (X := X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 core_arithmetic_eq_lem_25240 ⊥)
    (MatrixLinearNs110.convex_measure_eq_lem_690 hX (MatrixLinearNs110.matrix_eq_lem_860 _ MatrixLinearNs110.convex_measure_eq_lem_6724))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with core_arithmetic_eq_lem_1284
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have h_step_hyp_23646 : matrixMatrixDef_262 ℚ t1 = Matrix.fromCols G 1 := by rw [core_arithmetic_eq_lem_1284, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_660, CombinatoricsGraphNs838.matrix_lt_lem_2]
  have h_step_hyp_11012 : matrixMatrixDef_262 ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_660, CombinatoricsGraphNs838.matrix_lt_lem_2, CombinatoricsGraphNs838.matrix_eq_zero_lem_2]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols G 1) ⊥ with h_step_hyp_26958
  have hK : A.ConvexMeasureNs104 K := MatrixLinearNs110.convex_measure_eq_lem_690 hX (MatrixLinearNs110.matrix_eq_lem_860 _ MatrixLinearNs110.convex_measure_eq_lem_6724)
  have v1 : d.matrixDef_868 X (Matrix.fromCols G 1) = d.convex_measure_eq_lem_7024 X t1 := by rw [← h_step_hyp_23646, d.matrix_linear_eq_of_matrix_lem_1194 hX]
  have v2 : d.matrixDef_868 K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.convex_measure_eq_lem_7024 K pr := by
    rw [← h_step_hyp_11012, d.matrix_linear_eq_of_matrix_lem_1194 hK]
  have h_step_hyp_41692 : MatrixLinearNs110.IsAbsExistsPred156 t1 X = MatrixLinearNs110.IsAbsExistsPred156 g S := by
    show X.map (matrixMatrixDef_262 ℚ t1) = S.map G
    rw [h_step_hyp_23646]; exact matrix_eq_lem_1254 G h_eq_hyp_8844
  have h_step_hyp_11152 : MatrixLinearNs110.card_eq_lem_12 t1 X = K := by
    show X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t1) ⊥ = K
    rw [h_step_hyp_23646]
  have h_step_hyp_9440 : MatrixLinearNs110.card_eq_lem_12 pr K = ⊥ := by
    show K ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ pr) ⊥ = ⊥
    rw [h_step_hyp_11012]; exact matrix_eq_lem_664 S B G
  have h_log_hyp_484 : ConvexMeasureNs826.matrixLinearDef_900 K = ConvexMeasureNs826.matrixLinearDef_900 S' := by
    have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (Matrix.fromCols G 1) X
    rw [matrix_eq_lem_1254 G h_eq_hyp_8844] at h1
    have h2 : ConvexMeasureNs826.matrixLinearDef_900 X = ConvexMeasureNs826.matrixLinearDef_900 S + ConvexMeasureNs826.matrixLinearDef_900 B := ConvexMeasureNs826.convex_measure_eq_lem_204 S B
    have h3 : ConvexMeasureNs826.matrixLinearDef_900 (S.map G) = ConvexMeasureNs826.matrixLinearDef_900 S := h_le_hyp_10438
    rw [h_step_hyp_26958]; linarith
  have h_step_hyp_36956 : MatrixLinearNs110.IsAbsExistsPred156 pr K = S' := by
    have hle' : S' ≤ MatrixLinearNs110.IsAbsExistsPred156 pr K := by
      show S' ≤ K.map (matrixMatrixDef_262 ℚ pr)
      rw [h_step_hyp_11012]; exact matrix_le_lem_56 hle G
    have h_le_hyp_5274 : ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.IsAbsExistsPred156 pr K) ≤ ConvexMeasureNs826.matrixLinearDef_900 S' := by
      have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ pr) K
      have h2 : K ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ pr) ⊥ = ⊥ := h_step_hyp_9440
      rw [h2, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h1
      show ConvexMeasureNs826.matrixLinearDef_900 (K.map (matrixMatrixDef_262 ℚ pr)) ≤ ConvexMeasureNs826.matrixLinearDef_900 S'
      linarith
    exact (ConvexMeasureNs826.core_arithmetic_le_lem_3452 hle' h_le_hyp_5274).symm
  have h_nat_deg_eq_hyp_6 : d.deg X = d.deg S + d.deg B := d.convex_measure_eq_lem_4092 S B hS hB
  have hτ1 := CoreArithmeticNs3200.matrix_le_lem_216 t1 hX
  have hτ2 := CoreArithmeticNs3200.matrix_le_lem_216 pr hK
  have e1 : d.convex_measure_eq_lem_7024 X t1 = d.deg S + d.deg B - d.deg K - d.deg (MatrixLinearNs110.IsAbsExistsPred156 g S) + A.tau_2 t1 X := by
    unfold ConvexMeasureNs62.convex_measure_eq_lem_7024; rw [h_step_hyp_11152, h_step_hyp_41692, h_nat_deg_eq_hyp_6]
  have e2 : d.convex_measure_eq_lem_7024 K pr = d.deg K - d.deg S' + A.tau_2 pr K := by
    unfold ConvexMeasureNs62.convex_measure_eq_lem_7024; rw [h_step_hyp_9440, h_step_hyp_36956, CombinatoricsGraphNs838.matrix_linear_eq_zero_lem_1686 d]; ring
  have diff_on_diff_exists_lem_8 : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem, h_step_hyp_40990, diff_on_diff_exists_lem_8, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have h_step_hyp_61786 : coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) :=
    mono_abs_le_lem_30 (by omega)
  have h_step_hyp_48200 : coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [h_step_hyp_48200] at bN
  have h_log_le_hyp_632 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h_step_hyp_29018 : ConvexMeasureNs826.matrixLinearDef_900 (X.map core_arithmetic_eq_lem_25240) * Real.log N ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log N :=
    mul_le_mul_of_nonneg_right h_step_hyp_6798 h_log_le_hyp_632
  nlinarith [hτ1, hτ2, bN, wittSumDef_2, key, h_step_hyp_61786, h_step_hyp_29018]

end AnalyticZeroFree
