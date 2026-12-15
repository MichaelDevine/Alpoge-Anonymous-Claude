import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic1062

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace WittSubspaceNs156
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed2} (h : WittSubspaceNs156 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrixMatrixDef_52 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (lin_indep_eq_lem ω t))

theorem finrank_eq_of_matrix_lem (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrixMatrixDef_52 ω (matrixMatrixDef_262 (𝓞 𝔽) t) X = X.map t := by
  have hc : matrixMatrixDef_262 ℤ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) = matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrixMatrixDef_52, core_arithmetic_eq_of_matrix_lem_664, hc, ← h.map, OrderIso.symm_apply_apply]

theorem core_arithmetic_eq_of_matrix_lem_738 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixMatrixDef_52 ω (t * s) X = h.matrixMatrixDef_52 ω t (h.matrixMatrixDef_52 ω s X) := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, OrderIso.apply_symm_apply, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_768]

theorem core_arithmetic_eq_of_matrix_lem_820 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrixMatrixDef_52 ω t (X ⊔ X') = h.matrixMatrixDef_52 ω t X ⊔ h.matrixMatrixDef_52 ω t X' := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, (h.e ι).map_sup, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, (h.e κ).symm.map_sup]

theorem core_arithmetic_le_of_matrix_lem_6 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixMatrixDef_52 ω (t + t') X ≤ h.matrixMatrixDef_52 ω t X ⊔ h.matrixMatrixDef_52 ω t' X := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, core_arithmetic_eq_of_matrix_lem_192]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [matrix_eq_zero_lem_80]
  exact add_mem (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 le_sup_left (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))
    (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 le_sup_right (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))

end WittSubspaceNs156

namespace WittSubspaceNs622
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : WittSubspaceNs156 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_of_matrix_lem_10 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrixMatrixDef_52 ω t (E.coreArithmeticDef_1062 ℓ h ι S) ≤ E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixLinearDef_18 t)) := by
  change (h.e κ).symm ((h.e ι (E.coreArithmeticDef_1062 ℓ h ι S)).map (lin_indep_eq_lem ω t)) ≤
    (h.e κ).symm (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e κ (S.map (matrixLinearDef_18 t))))
  rw [core_arithmetic_eq_lem_11672, (h.e κ).symm.le_iff_le, E.st.map, core_arithmetic_eq_of_finrank_matrix_lem E.b_eq]
  exact A.convex_measure_eq_of_matrix_lem_88 ℓ _ _

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm
