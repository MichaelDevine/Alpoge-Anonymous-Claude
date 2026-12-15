module
public import Proofs.CoreArithmetic.Subspace2ComputableEqPred96
public import Proofs.CombinatoricsGraph.Subspace2CalculusComputableEq16

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

section Choose
variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_1052 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computable_eq_lem_46 (matrix_det_eq_zero_lem_2 hf (computable_eq_lem_16 hf (computable_eq_lem_58 1))) (computable_eq_lem_58 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem computable_eq_lem_928 : IsComputableEqPred92 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have core_arithmetic_eq_lem_15176 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1)).pair ((mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1)).pair (hd.pair (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) ht) (computable_eq_lem_58 1)))))
  exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) hd) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hn hd) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 3) hd)
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1)) core_arithmetic_eq_lem_15176) (matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 2)) core_arithmetic_eq_lem_15176)))))).of_eq fun _ => rfl

theorem computable_eq_lem_208 : IsComputableEqPred122 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have core_arithmetic_eq_lem_15176 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((mvpoly_poly_deriv_exists_lem_52 hk (computable_eq_lem_58 1)).pair (hd.pair ht))
  exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 core_arithmetic_eq_lem_15176 (mvpoly_poly_deriv_exists_lem_52 hk (computable_eq_lem_58 1))) (matrix_det_eq_zero_lem_2 hk hd))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hk) (mvpoly_poly_deriv_exists_lem_52 hk (computable_eq_lem_58 2)))) (computable_eq_lem_58 1)).of_eq fun _ => rfl

theorem computable_eq_lem_748 : IsComputableEqPred114 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have core_arithmetic_eq_lem_15176 : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1052 hn) (computable_eq_lem_58 1)))))
  exact (mvpoly_poly_deriv_exists_lem_52 core_arithmetic_eq_lem_15176 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hn) hn)).of_eq fun _ => rfl

theorem computable_eq_lem_886 : IsComputableEqPred98 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have core_arithmetic_eq_lem_15176 : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computable_eq_lem_58 0)))
    exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 core_arithmetic_eq_lem_15176 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1052 hn) (computable_eq_lem_58 1))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hn) (computable_eq_lem_58 1)))) hn) (computable_eq_lem_58 1)).of_eq fun _ => rfl
  · have core_arithmetic_eq_lem_15176 : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computable_eq_lem_58 1).pair (computable_eq_lem_58 0)))
    exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) core_arithmetic_eq_lem_15176) (computable_eq_lem_1052 Computable.id)) (computable_eq_lem_58 1)).of_eq fun _ => rfl

end Arithmetic2.Roth.Subspace2
