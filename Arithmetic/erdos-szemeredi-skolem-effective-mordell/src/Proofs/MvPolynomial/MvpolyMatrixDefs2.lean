module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial

private structure AuxNs4551 (ι B : Type u) [CommRing B] where
  aux_sym_6674 : ℕ
  aux_sym_3327 : ℕ
  fld_1712 : Fin aux_sym_6674 → ℤ
  fld_2100 : Fin aux_sym_3327 → ℤ
  mat : Matrix (Fin aux_sym_6674) (Fin aux_sym_3327) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = fld_2100 l - fld_1712 k ∧ (mat k l).IsHomogeneous n

namespace AuxNs4551

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def auxDef_9277 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) : ℕ :=
  (hS ι B M.aux_sym_6674 M.aux_sym_3327 M.mat M.fld_1712 M.fld_2100 M.isHomogeneous).choose

private theorem matrix_ne_zero_lem_3 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    ∃ (aux_sym_6077 : Fin (M.auxDef_9277 hS) → ℤ) (D' : Matrix (Fin M.aux_sym_3327) (Fin (M.auxDef_9277 hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = aux_sym_6077 l - M.fld_2100 k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.aux_sym_6674 M.aux_sym_3327 M.mat M.fld_1712 M.fld_2100 M.isHomogeneous).choose_spec

private def auxDef_2169 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    Fin (M.auxDef_9277 hS) → ℤ :=
  (M.matrix_ne_zero_lem_3 hS).choose

private def mvpolyMatrixDef_25 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    Matrix (Fin M.aux_sym_3327) (Fin (M.auxDef_9277 hS)) (MvPolynomial ι B) :=
  (M.matrix_ne_zero_lem_3 hS).choose_spec.choose

private theorem matrix_ne_zero_lem_10 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    (∀ k l, M.mvpolyMatrixDef_25 hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.auxDef_2169 hS l - M.fld_2100 k ∧
      (M.mvpolyMatrixDef_25 hS k l).IsHomogeneous n) ∧
    M.mat * M.mvpolyMatrixDef_25 hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.mvpolyMatrixDef_25 hS).mulVec u = v :=
  (M.matrix_ne_zero_lem_3 hS).choose_spec.choose_spec

private def aux_sym_6839 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    AuxNs4551 ι B where
  aux_sym_6674 := M.aux_sym_3327
  aux_sym_3327 := M.auxDef_9277 hS
  fld_1712 := M.fld_2100
  fld_2100 := M.auxDef_2169 hS
  mat := M.mvpolyMatrixDef_25 hS
  isHomogeneous := (M.matrix_ne_zero_lem_10 hS).1

private def auxDef_225 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    ℕ → AuxNs4551 ι B
  | 0 => M
  | j + 1 => (M.auxDef_225 hS j).aux_sym_6839 hS

private def auxDef_91 (hS : mvpolyMatrixDef_17.{u}) (M : AuxNs4551 ι B) :
    AuxNs5437 ι B where
  rank j := (M.auxDef_225 hS j).aux_sym_6674
  twist j := (M.auxDef_225 hS j).fld_1712
  diff j := (M.auxDef_225 hS j).mat
  homogeneous j := (M.auxDef_225 hS j).isHomogeneous
  diff_mul_diff j := ((M.auxDef_225 hS j).matrix_ne_zero_lem_10 hS).2.1

end AuxNs4551

theorem aux_lem_24529 : auxDef_9691.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : AuxNs4551 ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.auxDef_91 hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ aux_sym_6589
  exact ((M.auxDef_225 hS j).matrix_ne_zero_lem_10 hS).2.2 v aux_sym_6589

end aux_sym_5167.aux_sym_6953.AuxNs41
