import Proofs.CoreArithmetic.CoreArithmeticUnitPart27

namespace Arithmetic2.AbelianHeights

open Complex Matrix

theorem norm_eq_lem_238 {t : ℂ} (ht : 0 < t.im) (a b : ℂ) : Summable fun n : ℤ =>
    ‖exp (Real.pi * I * ((n + a) * (t * (n + a))) + 2 * Real.pi * I * ((n + a) * b))‖ := by
  refine (((summable_jacobiTheta₂_term_iff (a * t + b) t).2 ht).mul_left
    (exp (Real.pi * I * (a * t * a + 2 * a * b)))).norm.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 2
  ring

theorem matrix_linear_lt_lem_382 : IsMatrixExistsPred28 := fun M τ _ hτ => by
  have ht : 0 < (τ 0 0).im := hτ.2.diag_pos (i := 0)
  refine ⟨⟨isSymm_diagonal _, ?_⟩, fun c => ?_⟩
  · rw [matrixMatrixDef_146, diagonal_map rfl]
    exact PosDef.diagonal fun _ => ht
  simp only [matrixDef_668, matrixDef_362, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
    ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, dotProduct, mulVec, Fin.sum_univ_one]
  refine Eq.trans (tsum_congr fun n => ?_)
    (tsum_mul_tsum_of_summable_norm (norm_eq_lem_238 ht _ _) (norm_eq_lem_238 ht _ _)).symm
  rw [← exp_add]
  simp [matrixMatrixDef_146, abelianHeightsDef_672]
  ring_nf

end Arithmetic2.AbelianHeights
