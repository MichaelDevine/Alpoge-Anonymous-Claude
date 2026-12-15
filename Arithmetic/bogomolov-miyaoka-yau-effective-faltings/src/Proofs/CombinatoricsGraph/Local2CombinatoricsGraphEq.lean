import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_3002 : IsMatrixLinearEqPred606 := by
  intro G hS hG hD hV hL h_step_hyp_47186 L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.toCoreArithmeticNs1792 i
  refine ⟨hM.toCoreArithmeticNs1792, fun i => (g i).2.1, fun i => (G.matrix_linear_dvd_of_ideal_prime_lem L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * genus Ω F - 2 := h_step_hyp_47186 L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.sum_mem_lem_18,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold MatrixLinearNs2202.n
  omega

end Arithmetic2.CoreArithmeticNs3662.Local2
