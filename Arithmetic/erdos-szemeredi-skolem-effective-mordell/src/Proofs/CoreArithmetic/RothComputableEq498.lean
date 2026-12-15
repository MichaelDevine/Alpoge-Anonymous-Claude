module
public import Proofs.PolynomialRings.RothPolynomialRingsLePart3
public import Proofs.CoreArithmetic.RothCoreArithmeticLePart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

theorem computable_eq_lem_498 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => polynomialRingsDef_190 (n a) (d a) (t a) := by
  have hr : Computable fun a => polynomialRingsDef_418 (n a) (d a) (t a) :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hn) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))
  have hν : Computable fun a => polynomialRingsDef_994 (d a) (t a) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 3) hd) (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))
  have norm_le_lem_480 : Computable fun a => polynomialRingsDef_418 (n a) (d a) (t a) ^ 2 := computable_eq_lem hr (computable_eq_lem_58 2)
  exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 norm_le_lem_480 (computable_eq_lem_58 1))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_522 hn hd ht)
        (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hd (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hν)) (computable_eq_lem_58 2)) (computable_eq_lem_58 8))) (computable_eq_lem_58 1)))
    (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) norm_le_lem_480)) (computable_eq_lem_58 7)

theorem computable_eq_lem_570 {α : Type} [Primcodable α] {B : ℕ → ℕ} (artinGaloisDef_92 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => polynomialRingsDef_814 B (n a) (d a) (t a) := by
  have hk := computable_eq_lem_498 hn hd ht
  have hB : Computable fun a => B (polynomialRingsDef_190 (n a) (d a) (t a)) := artinGaloisDef_92.comp hk
  have hL : Computable fun a =>
      polynomialRingsDef_388 (B (polynomialRingsDef_190 (n a) (d a) (t a))) (B (polynomialRingsDef_190 (n a) (d a) (t a)))
        (polynomialRingsDef_190 (n a) (d a) (t a)) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hB hB) (computable_eq_lem_58 1)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hk (computable_eq_lem_58 1)) (computable_eq_lem_58 2))
  exact matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hL (computable_eq_lem_58 1)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)) (computable_eq_lem_58 2))

theorem computable_eq_lem_1148 : IsComputableEqPred138 := by
  intro B artinGaloisDef_92
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_eq_lem_570 artinGaloisDef_92 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have has_deriv_eq_lem_62 : Computable fun a : ℕ × ℕ => a.1 + 2 := mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)
  have hN : Computable fun a : ℕ × ℕ => polynomialRingsDef_792 (a.1 + 2) a.2 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 12) (mvpoly_poly_deriv_exists_lem_52 (core_arithmetic_eq_lem_14626.to_comp.comp has_deriv_eq_lem_62) (computable_eq_lem_58 1)))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (computable_eq_lem_58 2)
  have hT : Computable fun a : ℕ × ℕ => polynomialRingsDef_224 a.2 := mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 12) ht) (computable_eq_lem_58 11)
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 6)) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_570 artinGaloisDef_92 hN has_deriv_eq_lem_62 hT)
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 4))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1)))))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))) hN)

end Arithmetic2.Roth
