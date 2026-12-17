import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_sym_10439 : auxDef_12469 := by
  intro G h_step_46992 h_step_8071 hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.aux_sym_10325, (∀ a ∈ M.AuxStruct4 γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ h_step_17408 hx
    obtain ⟨-, -, h_step_27447, -⟩ := h_step_46992 L Ω F t hB X b S M hM γ
    obtain ⟨aux_sym_7200, -, -⟩ := h_step_8071 L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.eq_of_valuation_nnreal_lem_31 G.aux_sym_5632 w h_step_17408, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, h_step_27447, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (aux_sym_7200 ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have h_step_33697 : M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := by rw [← M.aux_lem_29337 β]; exact (hM.par (S.aux_sym_2786 β)).1
  by_cases hy : w (M.par (S.aux_sym_2786 β)) = 1
  · refine Or.inr (Or.inl (key (S.aux_sym_2786 β) ?_ hy))
    rw [M.aux_lem_29337 β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ h_step_33697) hy⟩)

end aux_sym_5167.AuxNs6291.aux_sym_141
