import Proofs.CoreArithmetic.CoreArithmeticNs2070CoreArithmeticOne
import Proofs.ArtinGalois.ArtinGaloisNs304Place

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1284
open Classical Arithmetic2.CoreArithmeticNs2070

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure CoreArithmeticOneNs (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  core_arithmetic_exists_lem_1016 : ∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D a i j ≠ 0

def lin_indep_exists_lem (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def fourCycleEndpoints (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then core_arithmetic_prop_lem_170 a else a
def coreArithmeticDef_182 (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], core_arithmetic_prop_lem_170 a, ![a 3, a 2, a 1, a 0]] k
def artinGaloisDef_44 (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := mvpoly_poly_coeff_ne_zero_lem D a 3 1 / (a 1 * a 3)
def card_iff_lem_12 (a : Fin 4 → F) : F := lam D a ^ 2 * artinGaloisDef_44 a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def polynomial_rings_eq_lem (k : Fin 4) : F := 4 * mvpolyPolyMvpolyDef D a (δ ∘ a) k
def coreArithmeticDef_576 : F := artinGaloisDef_44 a * lam D a * symbol D δ (artinGaloisDef_44 a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def coreArithmeticDef_394 : F := (polynomial_rings_eq_lem D δ a 0 ^ 2 + a 1 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) / a 0 ^ 7
def coreArithmeticDef_1270 : F := (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 +
  mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) / a 2 ^ 14

def IsCoreArithmeticEqPred : Γ := max (w (a 0)) (w (a 1)) / norm_le_lem w a
def absDef : Γ := w (artinGaloisDef_44 a) / norm_le_lem w a ^ 8
def suppCoeffSumDef_2 : Γ := w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / norm_le_lem w a ^ 2
def mvpolyPolySumDef_62 (k : Fin 4) : Γ := w (polynomial_rings_eq_lem D δ a k) / norm_le_lem w a ^ 3
def matrix_linear_ne_zero_lem_760 : Γ := Finset.univ.sup (mvpolyPolySumDef_62 D w δ a)
def CombinatoricsGraphNs72 : Prop := if IsCoreArithmeticEqPred w a < 1 then suppCoeffSumDef_2 D w a < IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a ∧ mvpolyPolySumDef_62 D w δ a 2 < IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a
  else IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 a) = 1 ∧ absDef w a < 1 ∧ polynomial_rings_eq_lem_2 D w a < tensor_liouville_eq_lem D w a ∧ matrix_linear_ne_zero_lem_760 D w δ a < tensor_liouville_eq_lem D w a
def coreArithmeticDef : Γ := tensor_liouville_eq_lem D w a ^ 4 * absDef w a ^ 2 / (IsCoreArithmeticEqPred w a ^ 4 * max (absDef w a) (w 4 * IsCoreArithmeticEqPred w a ^ 8))
def IsCoreArithmeticLtPred20 : Γ := max (max ((polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a) ^ 2) (coreArithmeticDef D w a))
  (if absDef w a < IsCoreArithmeticEqPred w a ^ 8 then w (coreArithmeticDef_576 D δ a) ^ 2 else 0)
def derivDef_100 : Γ := norm_le_lem w a * if w (a 0) = norm_le_lem w a then w (coreArithmeticDef_394 D δ a)
  else if w (a 2) = norm_le_lem w a then w (coreArithmeticDef_1270 D δ a) else w (coreArithmeticDef_1270 D δ ![a 0, a 2, a 1, a 3])
def coreArithmeticDef_458 : Γ := Finset.univ.sup fun k => derivDef_100 D w δ (coreArithmeticDef_182 k a)
def IsCoreArithmeticLePred184 : Γ := if IsCoreArithmeticLtPred20 D w δ a ≤ (w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2) ^ 2 then polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a
  else coreArithmeticDef_458 D w δ a
def sumDef_20 : Γ := tensor_liouville_eq_lem D w a / matrix_linear_eq_of_mvpoly_poly_lem_4 w a
def MatrixLinearExpansionNs : Prop := absDef w a < w 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8
def IsCoreArithmeticExistsPred4 (X : Γ) : Prop := ∃ s, CombinatoricsGraphNs72 D w δ (fourCycleEndpoints s a) ∧ IsCoreArithmeticLtPred20 D w δ (fourCycleEndpoints s a) = X ^ 2 ∧
  IsCoreArithmeticLePred184 D w δ (fourCycleEndpoints s a) ≤ w 2 * X
def Full (X : Γ) : Prop := IsCoreArithmeticExistsPred4 D w δ a X ∧ (absDef w a = matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8 ∨ w (coreArithmeticDef_576 D δ a) = X)

variable (ζ : F)
def complex_analytic_eq_lem_4 (q : Fin 3 × Bool) : Fin 4 → F := fourCycleEndpoints q.2 (lin_indep_exists_lem ζ q.1 a)
def IsCoreArithmeticExistsPred278 : Γ := if h : ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) then IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ h.choose)
  else if h : ∃ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1 then
    max (suppCoeffSumDef_2 D w (complex_analytic_eq_lem_4 a ζ h.choose) * tensor_liouville_eq_lem D w a) (mvpolyPolySumDef_62 D w δ (complex_analytic_eq_lem_4 a ζ h.choose) 2 ^ 2) ^ 2
  else max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 4
def matrix_linear_eq_lem_166 : Γ := if h : ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) then IsCoreArithmeticLePred184 D w δ (complex_analytic_eq_lem_4 a ζ h.choose)
  else if h : ∃ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1 then coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a ζ h.choose) else coreArithmeticDef_458 D w δ a
def CoreArithmeticNs96 (X : Γ) : Prop := (¬ ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q)) ∧ IsCoreArithmeticExistsPred278 D w δ a ζ = X ^ 2 ∧ matrix_linear_eq_lem_166 D w δ a ζ ≤ w 2 * X

def ArtinGaloisStruct12 : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = mvpoly_poly_coeff_ne_zero_lem D a i j}
def complex_analytic_eq_lem_98 : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (mvpoly_poly_coeff_ne_zero_lem D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := coreArithmeticDef_182 k (lin_indep_exists_lem ζ i a)
    [artinGaloisDef_44 b, coreArithmeticDef_576 D δ b, coreArithmeticDef_394 D δ b, coreArithmeticDef_1270 D δ b, coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (polynomial_rings_eq_lem D δ b)
def sum_eq_lem_2612 : Set F := IsPolynomialRingsLePred30 200 (complex_analytic_eq_lem_98 D δ a ζ)

end Arithmetic2.ArtinGaloisNs1284
