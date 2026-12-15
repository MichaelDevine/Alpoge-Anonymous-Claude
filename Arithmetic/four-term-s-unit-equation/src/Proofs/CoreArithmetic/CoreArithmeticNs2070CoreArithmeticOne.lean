import Proofs.CoreArithmetic.CoreArithmeticNs2070MatrixLinear900

noncomputable section
namespace Arithmetic2.CoreArithmeticNs2070
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure CoreArithmeticOneNs (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  core_arithmetic_exists_lem_1016 : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def mvpoly_poly_coeff_ne_zero_lem (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def mvpolyPolyMvpolyDef (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def sumDef_250 (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def coreArithmeticDef_1776 (δ : F → F) (a : Fin 4 → F) : F :=
  sumDef_250 a * symbol D δ (sumDef_250 a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def polyProdMvpolyDef (a : Fin 4 → F) : F := mvpoly_poly_coeff_ne_zero_lem D a 2 3 ^ 5 * (mvpoly_poly_coeff_ne_zero_lem D a 1 2 ^ 7 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 7) / a 1 ^ 24
def coreArithmeticDef_2112 (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def core_arithmetic_prop_lem_170 (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def norm_le_lem : Γ := Finset.univ.sup fun i => w (a i)
def tensor_liouville_eq_lem : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) / norm_le_lem w a ^ 2
def polynomial_rings_eq_lem_2 : Γ := max (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) / norm_le_lem w a ^ 2
def matrix_linear_eq_of_mvpoly_poly_lem_4 : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / norm_le_lem w a
def tendstoDef_18 : Γ := (Finset.univ.sup fun k => w (mvpolyPolyMvpolyDef D a (δ ∘ a) k)) / norm_le_lem w a ^ 3
def prodDef_92 : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (coreArithmeticDef_1776 D δ a) * norm_le_lem w a ^ 3
  else w (mvpolyPolyMvpolyDef D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < norm_le_lem w a then 2 else 0)) / norm_le_lem w a ^ 3
def combinatoricsGraphDef_342 : Γ := max (max ((tensor_liouville_eq_lem D w a * polynomial_rings_eq_lem_2 D w a) ^ 12)
    ((w (sumDef_250 a) / norm_le_lem w a ^ 7 * tensor_liouville_eq_lem D w a ^ 2) ^ 12 / matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 59))
  (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 11 * tensor_liouville_eq_lem D w a ^ 10 * prodDef_92 D w δ a ^ 14) (matrix_linear_eq_of_mvpoly_poly_lem_4 w a * prodDef_92 D w δ a ^ 24))
def PolynomialRingsNs1248 : Γ :=
  if h : ∃ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i a) < tensor_liouville_eq_lem D w a then combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 h.choose a)
  else max (tensor_liouville_eq_lem D w a) (tendstoDef_18 D w δ a) ^ 24
def IsMvpolyPolyCoeffEventuallyPred : Γ := ((∏ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i a)) / tensor_liouville_eq_lem D w a) ^ 12

def ArtinGaloisStruct12 : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = mvpoly_poly_coeff_ne_zero_lem D a i j}
def complex_analytic_eq_lem_98 : List F := List.ofFn a ++ List.ofFn (mvpolyPolyMvpolyDef D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (mvpoly_poly_coeff_ne_zero_lem D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [sumDef_250 (coreArithmeticDef_2112 i a), coreArithmeticDef_1776 D δ (coreArithmeticDef_2112 i a), polyProdMvpolyDef D (coreArithmeticDef_2112 i a), polyProdMvpolyDef D (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 i a))]
def sum_eq_lem_2612 : Set F := IsPolynomialRingsLePred30 400 (complex_analytic_eq_lem_98 D δ a)

def coreArithmeticDef_1818 {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := coreArithmeticDef_1818 (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  mvpolyPolyMvpolyDef D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def matrixDef {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def InfPlaceIdealNormIdealStruct : Prop := ∀ k, w (a k) = norm_le_lem w a → ∀ i j,
  w ((matrixDef (sig D δ a k)).adjugate i j) < (tensor_liouville_eq_lem D w a * norm_le_lem w a) ^ 2

end Arithmetic2.CoreArithmeticNs2070
