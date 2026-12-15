module
public import Proofs.PolynomialRings.BinaryValuesShift

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs784
open MvPolynomial

variable {K : Type*} [Field K]

def matrixLinearDef_1226 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def mvpolyPolyDef_990 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1144 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    matrixLinearDef_1226 α α' b b' (mvpolyPolyDef_990 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (matrixLinearDef_1226 α α' b b').comp (mvpolyPolyDef_990 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [matrixLinearDef_1226, mvpolyPolyDef_990]
      linear_combination X 0 * hinv
    · simp [matrixLinearDef_1226, mvpolyPolyDef_990]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem polynomial_rings_eq_of_mvpoly_poly_lem_722 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvpolyPolyDef_990 α α' b b' (matrixLinearDef_1226 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (mvpolyPolyDef_990 α α' b b').comp (matrixLinearDef_1226 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [matrixLinearDef_1226, mvpolyPolyDef_990]
      linear_combination (X 0 + C b) * hinv
    · simp [matrixLinearDef_1226, mvpolyPolyDef_990]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1316 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    matrixLinearDef_1226 α α' b b' (shift b b' G) = matrixLinearDef_1226 α α' 0 0 G := by
  have key : (matrixLinearDef_1226 α α' b b').comp (shift b b') = matrixLinearDef_1226 α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [matrixLinearDef_1226, shift]
  exact congrArg (fun φ => φ G) key

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1312 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    matrixLinearDef_1226 α α' b b' (rename (Equiv.swap 0 1) G) = matrixLinearDef_1226 α' α b' b G := by
  simp only [matrixLinearDef_1226, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_322 {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (matrixLinearDef_1226 α α' b b' G) = matrixLinearDef_1226 (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [matrixLinearDef_1226]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [matrixLinearDef_1226]

end PolynomialRingsNs784
end Arithmetic2.Deduction.BinaryValues
