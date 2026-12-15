module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open Matrix

namespace MatrixLinearNs1278

variable {F : Type} [Field F]

def matrixDetDef_86 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![abelianHeightsDef_2 a b * c 0, abelianHeightsDef_2 b c * a 0; abelianHeightsDef_2 a b * c 1, abelianHeightsDef_2 b c * a 1]

theorem det_eq_lem_356 (a b c : Fin 2 → F) :
    (matrixDetDef_86 a b c).det = -(abelianHeightsDef_2 a b * abelianHeightsDef_2 b c * abelianHeightsDef_2 a c) := by
  simp only [matrixDetDef_86, Matrix.det_fin_two_of, abelianHeightsDef_2]
  ring

theorem matrix_linear_eq_lem_11134 (a b c : Fin 2 → F) :
    matrixDetDef_86 a b c *ᵥ ![1, 0] = abelianHeightsDef_2 a b • c := by
  ext i
  fin_cases i <;> simp [matrixDetDef_86, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_linear_eq_lem_10690 (a b c : Fin 2 → F) :
    matrixDetDef_86 a b c *ᵥ ![0, 1] = abelianHeightsDef_2 b c • a := by
  ext i
  fin_cases i <;> simp [matrixDetDef_86, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_linear_eq_lem_9384 (a b c : Fin 2 → F) :
    matrixDetDef_86 a b c *ᵥ ![1, 1] = abelianHeightsDef_2 a c • b := by
  ext i
  fin_cases i <;> simp [matrixDetDef_86, Matrix.mulVec, dotProduct, Fin.sum_univ_two, abelianHeightsDef_2] <;> ring

theorem schemes_curves_eq_of_matrix_det_lem (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end MatrixLinearNs1278

open MatrixLinearNs1278 in
theorem det_ne_zero_lem_16 : MatrixLinearNs1278 := by
  intro h_step_hyp_17296 core_arithmetic_eq_lem_17460 h_step_hyp_60222 F _ δ f a b c ha hb hc hab hac hbc
  have diff_det_eq_of_matrix_lem_6 : (matrixDetDef_86 a b c).det ≠ 0 := by
    rw [det_eq_lem_356]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (matrixDetDef_86 a b c) diff_det_eq_of_matrix_lem_6
  have h_step_hyp_5184 : (P : Matrix (Fin 2) (Fin 2) F) = matrixDetDef_86 a b c := rfl
  obtain ⟨g, hg⟩ := h_step_hyp_17296 F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → matrixDetDef_86 a b c *ᵥ v = s • x → f.IsAbelianHeightsExistsPred148 x →
      g.IsAbelianHeightsExistsPred148 v := by
    intro v x s hs core_arithmetic_eq_lem_15176 hx
    have h := (core_arithmetic_eq_lem_17460 F δ f g P⁻¹ hg (s • x)).2 ((h_step_hyp_60222 F δ f s x hs).2 hx)
    rwa [← core_arithmetic_eq_lem_15176, ← h_step_hyp_5184, schemes_curves_eq_of_matrix_det_lem] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (matrix_linear_eq_lem_10690 a b c) ha,
    key _ b _ hac (matrix_linear_eq_lem_9384 a b c) hb, key _ c _ hab (matrix_linear_eq_lem_11134 a b c) hc⟩

end Arithmetic2.PolynomialRingsNs518
