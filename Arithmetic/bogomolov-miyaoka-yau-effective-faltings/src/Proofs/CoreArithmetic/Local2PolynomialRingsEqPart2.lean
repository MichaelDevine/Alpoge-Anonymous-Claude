import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem polynomial_rings_eq_lem_7026 : IsMatrixLinearEqPred1746 := by
  intro G h_eq_hyp_8192 h_step_hyp_9172 hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.CoreArithmeticNs3758, (∀ a ∈ M.CoreArithmeticNs16 γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ h_eq_hyp_3046 hx
    obtain ⟨-, -, h_eq_hyp_4736, -⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM γ
    obtain ⟨log_height_finrank_ne_zero_lem_6, -, -⟩ := h_step_hyp_9172 L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.combinatorics_graph_eq_lem_5522 G.polynomial_rings_mem_of_has_deriv_deriv_lem w h_eq_hyp_3046, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, h_eq_hyp_4736, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (log_height_finrank_ne_zero_lem_6 ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have h_mem_hyp_2612 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := by rw [← M.artin_galois_iff_lem_772 β]; exact (hM.par (S.matrix_linear_eq_lem_3368 β)).1
  by_cases hy : w (M.par (S.matrix_linear_eq_lem_3368 β)) = 1
  · refine Or.inr (Or.inl (key (S.matrix_linear_eq_lem_3368 β) ?_ hy))
    rw [M.artin_galois_iff_lem_772 β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ h_mem_hyp_2612) hy⟩)

end Arithmetic2.CoreArithmeticNs3662.Local2
