module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

private structure PolynomialRingsNs1566 (ι B : Type u) [CommRing B] where
  polynomial_rings_eq_lem_4394 : ℕ
  det_ne_zero_of_lin_indep_lem : ℕ
  val_fld_3888 : Fin polynomial_rings_eq_lem_4394 → ℤ
  val_fld_4786 : Fin det_ne_zero_of_lin_indep_lem → ℤ
  mat : Matrix (Fin polynomial_rings_eq_lem_4394) (Fin det_ne_zero_of_lin_indep_lem) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = val_fld_4786 l - val_fld_3888 k ∧ (mat k l).IsHomogeneous n

namespace PolynomialRingsNs1566

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def IsMatrixExistsPred168 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) : ℕ :=
  (hS ι B M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.mat M.val_fld_3888 M.val_fld_4786 M.isHomogeneous).choose

private theorem matrix_exists_lem_62 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    ∃ (prod_eq_of_matrix_sum_lem : Fin (M.IsMatrixExistsPred168 hS) → ℤ) (D' : Matrix (Fin M.det_ne_zero_of_lin_indep_lem) (Fin (M.IsMatrixExistsPred168 hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = prod_eq_of_matrix_sum_lem l - M.val_fld_4786 k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.mat M.val_fld_3888 M.val_fld_4786 M.isHomogeneous).choose_spec

private def polynomialRingsDef_210 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    Fin (M.IsMatrixExistsPred168 hS) → ℤ :=
  (M.matrix_exists_lem_62 hS).choose

private def mvpolyPolyMatrixDef_144 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    Matrix (Fin M.det_ne_zero_of_lin_indep_lem) (Fin (M.IsMatrixExistsPred168 hS)) (MvPolynomial ι B) :=
  (M.matrix_exists_lem_62 hS).choose_spec.choose

private theorem polynomial_rings_exists_lem_602 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    (∀ k l, M.mvpolyPolyMatrixDef_144 hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.polynomialRingsDef_210 hS l - M.val_fld_4786 k ∧
      (M.mvpolyPolyMatrixDef_144 hS k l).IsHomogeneous n) ∧
    M.mat * M.mvpolyPolyMatrixDef_144 hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.mvpolyPolyMatrixDef_144 hS).mulVec u = v :=
  (M.matrix_exists_lem_62 hS).choose_spec.choose_spec

private def polynomialRingsDef_800 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    PolynomialRingsNs1566 ι B where
  polynomial_rings_eq_lem_4394 := M.det_ne_zero_of_lin_indep_lem
  det_ne_zero_of_lin_indep_lem := M.IsMatrixExistsPred168 hS
  val_fld_3888 := M.val_fld_4786
  val_fld_4786 := M.polynomialRingsDef_210 hS
  mat := M.mvpolyPolyMatrixDef_144 hS
  isHomogeneous := (M.polynomial_rings_exists_lem_602 hS).1

private def IsAbsAbsLePred2 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    ℕ → PolynomialRingsNs1566 ι B
  | 0 => M
  | j + 1 => (M.IsAbsAbsLePred2 hS j).polynomialRingsDef_800 hS

private def polynomialRingsDef_14 (hS : MvpolyPolyMatrixStruct50.{u}) (M : PolynomialRingsNs1566 ι B) :
    MatrixLinearNs2248 ι B where
  rank j := (M.IsAbsAbsLePred2 hS j).polynomial_rings_eq_lem_4394
  twist j := (M.IsAbsAbsLePred2 hS j).val_fld_3888
  diff j := (M.IsAbsAbsLePred2 hS j).mat
  homogeneous j := (M.IsAbsAbsLePred2 hS j).isHomogeneous
  diff_mul_diff j := ((M.IsAbsAbsLePred2 hS j).polynomial_rings_exists_lem_602 hS).2.1

end PolynomialRingsNs1566

theorem polynomial_rings_eq_lem_5474 : IsPolynomialRingsEqPred1138.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : PolynomialRingsNs1566 ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.polynomialRingsDef_14 hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ core_arithmetic_eq_lem_15176
  exact ((M.IsAbsAbsLePred2 hS j).polynomial_rings_exists_lem_602 hS).2.2 v core_arithmetic_eq_lem_15176

end Arithmetic2.AbelianHeights.MatrixLinearNs8
