module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_1122 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t := by
  ext i j
  simp [matrixMatrixDef_262, Matrix.mul_apply]

theorem matrix_eq_lem_2010 (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    matrixMatrixDef_262 R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [matrixMatrixDef_262, Matrix.one_apply, hij]

theorem matrix_linear_le_of_matrix_lem_78 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [matrix_sum_iff_lem_12, Finset.sum_apply]

theorem matrix_linear_le_of_matrix_lem_56 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (core_arithmetic_prop_lem_2 b n E S).map t ≤ core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (matrixMatrixDef_262 𝔽 t))).1.1
  refine (le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_left) (CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_right)).trans
    (inf_le_inf (matrix_linear_le_of_matrix_lem_78 t n) ?_)
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 (-E) t hB, Closed2.submodule_abs_le_lem_32 (-E) (T.matrix_mem_fld_2 t _ hB) hB']
  exact b.map t S

theorem matrix_linear_eq_of_matrix_lem_234 [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (core_arithmetic_prop_lem_2 b n E S).map t = core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t)) := by
  classical
  have hst : matrixMatrixDef_262 𝔽 s * matrixMatrixDef_262 𝔽 t = 1 := by rw [← matrix_linear_eq_of_matrix_lem_1122, h, matrix_eq_lem_2010]
  have h_step_hyp_16948 : (S.map (matrixMatrixDef_262 𝔽 t)).map (matrixMatrixDef_262 𝔽 s) = S := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hst, CoreArithmeticNs170.Sub.matrix_eq_lem]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have h_le_hyp_4098 : S.map (matrixMatrixDef_262 𝔽 t) ≤ (⊥ : M.Sub κ).tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 (1 - t * s)) := by
    rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_of_matrix_lem_1122, hz]
    simp [matrixMatrixDef_262]
  have h_step_hyp_40868 : b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 𝔽 t)) ≤ (⊥ : T.Sub κ).tensorLiouvilleDef_10 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (matrixMatrixDef_262 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr h_le_hyp_4098, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (matrixMatrixDef_262 𝔽 t))).1.1
  have h_eq_hyp_6708 : T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 𝔽 t))) ≤ (⊥ : T.Sub κ).tensorLiouvilleDef_10 (1 - t * s) := by
    have e := Closed2.convex_measure_eq_of_matrix_lem_60 (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr h_step_hyp_40868, Closed2.convex_measure_mem_lem_446] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (matrix_linear_le_of_matrix_lem_56 b hE hn t S)
  have hY : core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (inf_le_right.trans h_eq_hyp_6708) hy
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, matrix_eq_lem_788, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_24950,
      sub_eq_zero] at h0
    exact CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, by simp, h0.symm⟩
  calc core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t))
      = ((core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t))).tensorLiouvilleDef_10 t).map t := by
        rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_eq_right.mpr hY]
    _ ≤ (core_arithmetic_prop_lem_2 b n E S).map t := by
        apply CoreArithmeticNs170.Sub.matrix_le_lem_6 t
        calc (core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t))).tensorLiouvilleDef_10 t
            = (((core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t))).tensorLiouvilleDef_10 t).map t).map s := by
              rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_eq_lem]
          _ ≤ (core_arithmetic_prop_lem_2 b n E (S.map (matrixMatrixDef_262 𝔽 t))).map s :=
              CoreArithmeticNs170.Sub.matrix_le_lem_6 s (CoreArithmeticNs170.Sub.matrix_iff_lem_18.mpr le_rfl)
          _ ≤ core_arithmetic_prop_lem_2 b n E ((S.map (matrixMatrixDef_262 𝔽 t)).map (matrixMatrixDef_262 𝔽 s)) := matrix_linear_le_of_matrix_lem_56 b hE hn s _
          _ = core_arithmetic_prop_lem_2 b n E S := by rw [h_step_hyp_16948]

theorem matrix_linear_eq_of_matrix_lem_784 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    core_arithmetic_prop_lem_2 b n E S ⊓ (⊥ : T.Sub κ).tensorLiouvilleDef_10 t = core_arithmetic_prop_lem_2 b n E (S ⊓ (⊥ : M.Sub κ).tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold core_arithmetic_prop_lem_2
  rw [b.comap, b.bot, Closed2.convex_measure_eq_of_matrix_lem_60 (-E) t hB (T.bot_mem' κ), Closed2.convex_measure_mem_lem_446, inf_assoc]

end AnalyticZeroFree.Field.CoreArithmeticNs2854
