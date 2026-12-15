import Proofs.CoreArithmetic.DComputableEqPred84

namespace Arithmetic2.D

section
variable {α : Type} [Primcodable α]

theorem computable_eq_lem_268 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => polynomialRingsDef_92 (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computable_eq_lem_58 1)
  have hT : Computable fun x => MatrixLinearNs1090 (a x) (N x) := by
    unfold MatrixLinearNs1090
    exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) ha) (computable_eq_lem hN (computable_eq_lem_58 2))
  have core_arithmetic_le_lem_1142 : Computable fun x => polynomial_rings_ne_zero_lem_12 (a x) (N x) := by
    unfold polynomial_rings_ne_zero_lem_12
    exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hT (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 2))) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) ha) hN1)
  have hP : Computable fun x => polynomialRingsDef_192 (a x) (N x) := by
    unfold polynomialRingsDef_192
    exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 core_arithmetic_le_lem_1142 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem ha (computable_eq_lem_58 2))) (computable_eq_lem hN (computable_eq_lem_58 4)))) (computable_eq_lem_58 5)
  unfold polynomialRingsDef_92
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))) hP

theorem computable_eq_lem_500 {B blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable blockSize)
    (h_step_hyp_41072 : Computable (fun q : ℕ × ℕ × ℕ => cont_deriv_norm_eq_lem_4 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => ComplexAnalyticNs58 B blockSize cont_deriv_norm_eq_lem_4 (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSize (polynomialRingsDef_92 (a x) (N x) (d x)) := hO.comp (computable_eq_lem_268 ha hN hd)
  have hb : Computable fun x => B (blockSize (polynomialRingsDef_92 (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => cont_deriv_norm_eq_lem_4 (a x) (N x) (d x) := h_step_hyp_41072.comp (ha.pair (hN.pair hd))
  unfold ComplexAnalyticNs58
  exact matrix_det_eq_zero_lem_2 hc (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hb (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 1)) hs)) (computable_eq_lem_58 1))

end

theorem computable_eq_lem_1140 : IsComputableEqPred84 := fun _ _ _ hB hO h_step_hyp_41072 =>
  computable_eq_lem_500 hB hO h_step_hyp_41072 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end Arithmetic2.D
