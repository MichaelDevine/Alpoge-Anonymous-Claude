import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234

namespace Arithmetic2.RelativeForm

theorem core_arithmetic_eq_lem_12180 : IsMatrixLePred4 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C diff_det_eq_of_matrix_lem_6 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C diff_det_eq_of_matrix_lem_6).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C diff_det_eq_of_matrix_lem_6).2 w fun a l => hw a (f l)

end Arithmetic2.RelativeForm
