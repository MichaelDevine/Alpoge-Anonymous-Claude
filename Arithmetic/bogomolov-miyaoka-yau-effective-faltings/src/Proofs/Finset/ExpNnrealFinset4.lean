import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_1935 : auxDef_8544 := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.aux_sym_6199.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.aux_sym_6199.aux_sym_940 L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have aux_sym_6612 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : aux_sym_6360 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.aux_sym_2786 β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := aux_sym_3292.aux_lem_375 hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.aux_sym_2786 β).1
    (M.par β)) (s := S.aux_decl_114) one_pos).mpr fun β h => (iff_of_nnreal_lem_11 (x0 β)).mp ((co β).2.2.2 h).1)
    ((iff_of_nnreal_lem_11 aux_sym_6612).mp (r1 ▸ hη)))
  have aux_sym_3044 : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.aux_sym_2786 β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((iff_of_nnreal_lem_7 (x0 β) aux_sym_3044).mp h')
  obtain ⟨S₂, M₂, E, a3, aux_sym_6438⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, aux_sym_6438,
    r1 ▸ (iff_of_nnreal_lem_7 aux_sym_3044 aux_sym_6612).mpr ((le_max_right _ _).trans c1.le)⟩

end aux_sym_5167.AuxNs6225.Loc
