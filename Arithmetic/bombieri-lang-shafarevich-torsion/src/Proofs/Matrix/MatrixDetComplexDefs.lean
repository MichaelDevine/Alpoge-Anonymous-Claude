module
public import Proofs.Matrix.MatrixDetLinearMap2
public import Proofs.Matrix.MatrixComplexExp12
public import Proofs.Matrix.MatrixDetLinearMapEq6
public import Proofs.Matrix.MatrixDetComplex56
public import Proofs.Matrix.MatrixDetComplexEq
public import Proofs.Matrix.MatrixDetRingHomLe
public import Proofs.Matrix.MatrixDetComplex40

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

structure AuxNs4120 (g M : ℕ) extends AuxStruct158 g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  fld_1233 : matrix ∈ symplecticGroup (Fin g) ℤ
  aux_sym_4863 : ∀ τ, AuxNs1421 τ → act τ = matrixComplexDef_92 matrix τ

def AuxNs4120.aux_sym_169 (g M : ℕ) : AuxNs4120 g M :=
  { AuxStruct158.aux_sym_169 g M with
    matrix := 1
    fld_1233 := one_mem _
    aux_sym_4863 := fun τ _ => by
      show τ = _
      rw [matrixComplexDef_92, matrixComplexDef_177,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def AuxNs4120.comp {M : ℕ} (Γ₂ Γ₁ : AuxNs4120 g M) : AuxNs4120 g M :=
  { Γ₂.toAuxStruct158.comp Γ₁.toAuxStruct158 with
    matrix := Γ₂.matrix * Γ₁.matrix
    fld_1233 := mul_mem Γ₂.fld_1233 Γ₁.fld_1233
    aux_sym_4863 := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.aux_sym_4863 τ hτ, Γ₂.aux_sym_4863 _ (of_matrix_complex_lem_95 Γ₁.fld_1233 hτ), eq_of_matrix_complex_lem_216 Γ₁.fld_1233 _ hτ] }

theorem AuxNs4120.aux_eq_lem_6352 {M : ℕ} (Γ₂ Γ₁ : AuxNs4120 g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem AuxNs4120.of_matrix_complex_lem_58 {M : ℕ} (Γ : AuxNs4120 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : AuxNs1421 (Γ.act τ) := by
  rw [Γ.aux_sym_4863 τ hτ]
  exact of_matrix_complex_lem_95 Γ.fld_1233 hτ

theorem AuxNs1421.ne_zero_of_matrix_complex_lem_15 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem matrix_complex_eq_lem_44 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : AuxNs4120 (g + 1) M, ∀ τ, AuxNs1421 τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := matrix_complex_eq_lem_13 (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := matrixDef_323 g k
    fld_1233 := aux_mem_lem_984 k
    aux_sym_4863 := fun τ _ => by rw [hΘ, matrix_complex_eq_lem_22] }, fun τ _ => hΘ τ⟩

theorem complex_eq_of_matrix_det_lem_2 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : AuxNs4120 g M, ∀ τ, AuxNs1421 τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := complex_eq_of_matrix_det_lem_10 hM h4 hU
  exact ⟨{ Θ with
    matrix := matrixDef_100 U
    fld_1233 := mem_of_matrix_det_lem_2 hU
    aux_sym_4863 := fun τ _ => by rw [hΘ, complex_eq_of_matrix_det_lem_6 hU] }, fun τ _ => hΘ τ⟩

theorem det_complex_eq_lem_8 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : AuxNs4120 (g + 1) M, ∀ τ, AuxNs1421 τ → Γ.act τ = matrixComplexDef_99 τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := aux_eq_lem_14606 (g := g) hM h4
  refine ⟨{ Θ with
    matrix := matrixDef_251 g
    fld_1233 := aux_mem_lem_713
    aux_sym_4863 := fun τ hτ => by rw [hΘ, eq_of_matrix_complex_lem_295 hτ.ne_zero_of_matrix_complex_lem_15] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := det_complex_eq_of_matrix_lem_2 aux_mem_lem_713 hτ
  rw [det_eq_of_matrix_complex_lem_4, eq_of_matrix_complex_lem_295 hτ.ne_zero_of_matrix_complex_lem_15] at h
  rw [show Θ.act τ = matrixComplexDef_99 τ from hΘ τ]
  exact h

theorem AuxNs4120.det_complex_of_matrix_lem_9 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    BddAbove (Set.range fun Γ : AuxNs4120 g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := det_norm_le_of_matrix_lem_12 hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.fld_1233
  have hpos : 0 < ‖(matrixComplexDef_177 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := det_complex_eq_of_matrix_lem_2 Γ.fld_1233 hτ
  rw [← Γ.aux_sym_4863 τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end aux_sym_5167.aux_sym_6953
