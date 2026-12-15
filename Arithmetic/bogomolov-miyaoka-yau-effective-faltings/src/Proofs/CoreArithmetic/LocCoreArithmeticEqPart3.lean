import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1364 : IsMatrixLinearEqPred1182 := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.matrix_linear_eq_lem_7804.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.matrix_linear_eq_lem_7804.schemes_curves_eq_lem_248 L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have abelianHeightsDef_526 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : matrixLinearDef_900 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.matrix_linear_eq_lem_3368 β).1
    (M.par β)) (s := S.convexMeasureDef_14) one_pos).mpr fun β h => (log_iff_lem_10 (x0 β)).mp ((co β).2.2.2 h).1)
    ((log_iff_lem_10 abelianHeightsDef_526).mp (r1 ▸ hη)))
  have IsCoreArithmeticLtPred24 : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((log_iff_lem_6 (x0 β) IsCoreArithmeticLtPred24).mp h')
  obtain ⟨S₂, M₂, E, a3, polynomial_rings_le_lem_1128⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, polynomial_rings_le_lem_1128,
    r1 ▸ (log_iff_lem_6 IsCoreArithmeticLtPred24 abelianHeightsDef_526).mpr ((le_max_right _ _).trans c1.le)⟩

end Arithmetic2.Parshin.Loc
