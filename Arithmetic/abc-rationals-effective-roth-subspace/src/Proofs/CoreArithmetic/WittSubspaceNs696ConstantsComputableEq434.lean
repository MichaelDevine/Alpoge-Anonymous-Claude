import Proofs.CoreArithmetic.WittSubspaceNs696Kappa28
import Proofs.CoreArithmetic.WittSubspaceNs696ConstantsComputableEq478
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_eq_lem_434 (hd : Computable d) : Computable fun a => kappa3 (d a) :=
  (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1)) (computable_eq_lem_58 2))).of_eq fun _ => rfl

private theorem computable_eq_lem_694 (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24 (N a) (d a) :=
  have core_arithmetic_eq_lem_3242 := mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1)
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem core_arithmetic_eq_lem_3242 (computable_eq_lem_58 2))) (matrix_det_eq_zero_lem_2 core_arithmetic_eq_lem_3242 (computable_eq_lem hN (computable_eq_lem_58 2))))
    (matrix_det_eq_zero_lem_2 core_arithmetic_eq_lem_3242 hN)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hN)) hd) (computable_eq_lem_58 3)).of_eq fun _ => rfl

private theorem computable_eq_lem_1244 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25 (N a) (q a) (d a) (t a) (u a) :=
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_646 hN hq hd ht) (computable_eq_lem_58 1)))
    (computable_eq_lem_694 hN hd)).of_eq fun _ => rfl

private theorem computable_eq_lem_1042 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_eq_lem_86 hN hq ht
  have hg := computable_eq_lem_1014 hN hq ht
  have hr := computable_eq_lem_1204 hN ht
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_434 hd)
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 2) (matrix_det_eq_zero_lem_2 hn hd)) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)) hg)
        hn))
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hg hn) hd)) hn) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hr hn) hd)) (matrix_det_eq_zero_lem_2 hr hd))) hN) (computable_eq_lem_58
          1)).of_eq fun _ => rfl

private theorem computable_eq_lem_184 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => kappa27 (N a) (q a) (d a) (t a) (u a) :=
  (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_1294 hN))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 64) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1)) (computable_eq_lem_58 3))) (mvpoly_poly_deriv_exists_lem_52 hu (computable_eq_lem_58 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computable_eq_lem_1280 : IsComputableEqPred108 := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1014 hN hq ht) (computable_eq_lem_1204 hN ht))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_646 hN hq hd ht) hd)) hd) (computable_eq_lem_58 4))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1244 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_eq_lem_1042 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_eq_lem_184 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_eq_lem_58
          1))).of_eq
    fun _ => rfl

end ExplicitBounds.WittSubspaceNs696
