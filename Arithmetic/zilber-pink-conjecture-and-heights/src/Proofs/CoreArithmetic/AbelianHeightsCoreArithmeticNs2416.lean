module
public import Proofs.MatrixLinear.AbelianHeightsCoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph482
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart9
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrixLinearEq
public import Proofs.CoreArithmetic.AbelianHeightsMatrixLinearEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearLePart2
public import Proofs.CoreArithmetic.AbelianHeightsMatrix842

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

structure CoreArithmeticNs2416 (g M : ℕ) extends MatrixLinearNs1210 g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  val_fld_2756 : matrix ∈ symplecticGroup (Fin g) ℤ
  matrix_linear_eq_lem_6006 : ∀ τ, Siegel τ → act τ = matrixMatrixDef_150 matrix τ

def CoreArithmeticNs2416.core_arithmetic_eq_lem_114 (g M : ℕ) : CoreArithmeticNs2416 g M :=
  { MatrixLinearNs1210.core_arithmetic_eq_lem_114 g M with
    matrix := 1
    val_fld_2756 := one_mem _
    matrix_linear_eq_lem_6006 := fun τ _ => by
      show τ = _
      rw [matrixMatrixDef_150, matrixMatrixDef_260,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def CoreArithmeticNs2416.comp {M : ℕ} (Γ₂ Γ₁ : CoreArithmeticNs2416 g M) : CoreArithmeticNs2416 g M :=
  { Γ₂.toMatrixLinearNs1210.comp Γ₁.toMatrixLinearNs1210 with
    matrix := Γ₂.matrix * Γ₁.matrix
    val_fld_2756 := mul_mem Γ₂.val_fld_2756 Γ₁.val_fld_2756
    matrix_linear_eq_lem_6006 := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.matrix_linear_eq_lem_6006 τ hτ, Γ₂.matrix_linear_eq_lem_6006 _ (matrix_linear_prop_of_matrix_lem_216 Γ₁.val_fld_2756 hτ), core_arithmetic_eq_of_matrix_lem_634 Γ₁.val_fld_2756 _ hτ] }

theorem CoreArithmeticNs2416.matrix_linear_eq_lem_5340 {M : ℕ} (Γ₂ Γ₁ : CoreArithmeticNs2416 g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem CoreArithmeticNs2416.matrix_linear_prop_of_matrix_lem_144 {M : ℕ} (Γ : CoreArithmeticNs2416 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : Siegel (Γ.act τ) := by
  rw [Γ.matrix_linear_eq_lem_6006 τ hτ]
  exact matrix_linear_prop_of_matrix_lem_216 Γ.val_fld_2756 hτ

theorem Siegel.core_arithmetic_ne_zero_of_matrix_lem_10 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem matrix_eq_lem_2558 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : CoreArithmeticNs2416 (g + 1) M, ∀ τ, Siegel τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := matrix_eq_lem_748 (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := matrixDef_842 g k
    val_fld_2756 := matrix_mem_lem_100 k
    matrix_linear_eq_lem_6006 := fun τ _ => by rw [hΘ, matrix_eq_lem_1196] }, fun τ _ => hΘ τ⟩

theorem core_arithmetic_eq_of_matrix_det_lem_6 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : CoreArithmeticNs2416 g M, ∀ τ, Siegel τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := matrix_linear_eq_of_matrix_det_lem_158 hM h4 hU
  exact ⟨{ Θ with
    matrix := matrixDetMatrixDef U
    val_fld_2756 := core_arithmetic_mem_of_matrix_det_lem hU
    matrix_linear_eq_lem_6006 := fun τ _ => by rw [hΘ, core_arithmetic_eq_of_matrix_det_lem_28 hU] }, fun τ _ => hΘ τ⟩

theorem det_norm_eq_lem_10 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : CoreArithmeticNs2416 (g + 1) M, ∀ τ, Siegel τ → Γ.act τ = matrixDetAbsDef τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := combinatorics_graph_eq_lem_5574 (g := g) hM h4
  refine ⟨{ Θ with
    matrix := matrixDef_656 g
    val_fld_2756 := matrix_det_mem_lem_12
    matrix_linear_eq_lem_6006 := fun τ hτ => by rw [hΘ, core_arithmetic_eq_of_matrix_lem_882 hτ.core_arithmetic_ne_zero_of_matrix_lem_10] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := det_norm_eq_of_matrix_lem_2 matrix_det_mem_lem_12 hτ
  rw [det_eq_of_matrix_lem_66, core_arithmetic_eq_of_matrix_lem_882 hτ.core_arithmetic_ne_zero_of_matrix_lem_10] at h
  rw [show Θ.act τ = matrixDetAbsDef τ from hΘ τ]
  exact h

theorem CoreArithmeticNs2416.det_eq_of_matrix_lem_128 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    BddAbove (Set.range fun Γ : CoreArithmeticNs2416 g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := det_norm_le_of_matrix_lem_10 hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.val_fld_2756
  have hpos : 0 < ‖(matrixMatrixDef_260 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := det_norm_eq_of_matrix_lem_2 Γ.val_fld_2756 hτ
  rw [← Γ.matrix_linear_eq_lem_6006 τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end Arithmetic2.AbelianHeights
