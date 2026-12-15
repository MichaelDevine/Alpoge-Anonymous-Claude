import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial

theorem polynomial_rings_lt_lem_162 : MvpolyPolyStruct156 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvpolyPolyMvpolyDef_270, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
