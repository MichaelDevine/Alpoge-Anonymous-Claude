import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_242 (Hp : p → p → MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ) (J : AbelianHeightsNs14 g ℝ) :
    mvpolyPolyMatrixDef_12 (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => mvpolyPolyMatrixDef_12 Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [mvpolyPolyMatrixDef_12, blockDiagonal_apply]
  · simp [mvpolyPolyMatrixDef_12, blockDiagonal_apply, h]

private lemma matrix_linear_eq_of_matrix_lem_746 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    convexMeasureDef_96 ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => convexMeasureDef_96 ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [convexMeasureDef_96, blockDiagonal_apply]
  · simp [convexMeasureDef_96, blockDiagonal_apply, h]

private lemma matrix_eq_lem_2178 (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem matrix_linear_eq_lem_566 : IsMatrixExistsPred12 := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            matrix_fld_24 := { toFun := fun a => blockDiagonal fun _ : q => R.matrix_fld_24 a
                               map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                               map_smul' := fun c a => by
                                 simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.matrix_fld_24 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, deriv_sum_eq_of_coeff_lem := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v core_arithmetic_eq_lem_15176
    rw [matrix_linear_eq_of_mvpoly_poly_lem_242, matrix_eq_lem_2178]
    exact (R.pos v core_arithmetic_eq_lem_15176).kronecker PosDef.one
  · intro γ v core_arithmetic_eq_lem_15176
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_242, matrix_linear_eq_of_mvpoly_poly_lem_242, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v core_arithmetic_eq_lem_15176]
  · intro v core_arithmetic_eq_lem_15176 w
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_242, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matrix_linear_eq_of_matrix_lem_746, ← blockDiagonal_mul, R.deriv_sum_eq_of_coeff_lem v core_arithmetic_eq_lem_15176 w]

end MatrixLinearNs2372.MatrixLinearNs1428
