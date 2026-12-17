import Proofs.General.AuxModule36

namespace aux_sym_5167.aux_sym_6953

open Complex Matrix

theorem norm_lem_13 {t : ℂ} (ht : 0 < t.im) (a b : ℂ) : Summable fun n : ℤ =>
    ‖exp (Real.pi * I * ((n + a) * (t * (n + a))) + 2 * Real.pi * I * ((n + a) * b))‖ := by
  refine (((summable_jacobiTheta₂_term_iff (a * t + b) t).2 ht).mul_left
    (exp (Real.pi * I * (a * t * a + 2 * a * b)))).norm.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 2
  ring

theorem aux_lem_26708 : matrixComplexDef_21 := fun M τ _ hτ => by
  have ht : 0 < (τ 0 0).im := hτ.2.diag_pos (i := 0)
  refine ⟨⟨isSymm_diagonal _, ?_⟩, fun c => ?_⟩
  · rw [matrixComplexDef_90, diagonal_map rfl]
    exact PosDef.diagonal fun _ => ht
  simp only [matrixComplexDef_138, aux_sym_3667, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
    ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, dotProduct, mulVec, Fin.sum_univ_one]
  refine Eq.trans (tsum_congr fun n => ?_)
    (tsum_mul_tsum_of_summable_norm (norm_lem_13 ht _ _) (norm_lem_13 ht _ _)).symm
  rw [← exp_add]
  simp [matrixComplexDef_90, auxDef_11128]
  ring_nf

end aux_sym_5167.aux_sym_6953
