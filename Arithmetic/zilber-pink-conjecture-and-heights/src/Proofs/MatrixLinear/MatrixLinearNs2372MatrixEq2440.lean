import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix

variable {g : ℕ}

private lemma matrix_eq_lem_2440 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    matrixMatrixDef_80 (A * B) = matrixMatrixDef_80 A * matrixMatrixDef_80 B := by
  unfold matrixMatrixDef_80
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma matrix_eq_lem_1262 {κ : Type} [DecidableEq κ] : matrixMatrixDef_80 (1 : Matrix κ κ ℤ) = 1 := by
  unfold matrixMatrixDef_80
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma matrix_eq_lem_2938 (γ : IsMultiplicativeSpectrumPoint g) :
    (matrixMatrixDef_80 γ.1)ᵀ * J (Fin g) ℝ * matrixMatrixDef_80 γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : AbelianHeightsNs14 g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [matrixMatrixDef_80] using h

private lemma matrix_linear_eq_lem_7458 (A : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 A) = matrixMatrixDef_80 A := by
  ext i j
  simp [toR, combinatoricsGraphDef_32, matrixMatrixDef_80]

theorem matrix_linear_eq_lem_5144 : ArtinGaloisNs2390 := by
  intro g c hc
  obtain ⟨c', hc', val_fld_1558⟩ := combinatorics_graph_eq_lem_1990 g c hc
  obtain ⟨C, hC⟩ := matrix_linear_eq_lem_1390 (artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : IsMultiplicativeSpectrumPoint g | ∃ τ, CombinatoricsGraphNs10 c τ ∧ CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, h_step_hyp_17702⟩ i j
    obtain ⟨hW, -⟩ := val_fld_1558 τ hτ
    obtain ⟨hW', -⟩ := val_fld_1558 _ h_step_hyp_17702
    have hP := ((core_arithmetic_eq_lem_17102 _ _ c' (matrixMatrixDef_250 τ) _ hc' hW).2 (matrixMatrixDef_250 (arithmeticAction γ.1 τ)) _ hW').2
    set G := matrixMatrixDef_80 γ.1 with hG
    set H := matrixMatrixDef_80 (γ⁻¹).1 with hH
    set K := artinGaloisDef_132 τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← matrix_eq_lem_2440, ← matrix_eq_lem_1262]
      exact congrArg (fun γ : IsMultiplicativeSpectrumPoint g => matrixMatrixDef_80 γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← matrix_eq_lem_2440, ← matrix_eq_lem_1262]
      exact congrArg (fun γ : IsMultiplicativeSpectrumPoint g => matrixMatrixDef_80 γ.1) (inv_mul_cancel γ)
    obtain ⟨h_step_hyp_54434, h_step_hyp_43454, -, h_step_hyp_1740⟩ := abelian_heights_eq_lem_1568 g
    have hcx : artinGaloisDef_132 (arithmeticAction γ.1 τ) = G * K * H := by
      rw [h_step_hyp_54434, (h_step_hyp_1740 _ (h_step_hyp_43454 γ).1).2 τ hτ.1 |>.2.1, matrix_linear_eq_lem_7458, inv_eq_right_inv hGH]
    have hS := matrix_eq_lem_2938 γ
    rw [← hG] at hS
    have h_le_hyp_15222 : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * matrixMatrixDef_250 (arithmeticAction γ.1 τ) = matrixMatrixDef_250 τ * H := by
      simp only [matrixMatrixDef_250, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * matrixMatrixDef_250 τ = matrixMatrixDef_250 (arithmeticAction γ.1 τ) * G := by
      simp only [matrixMatrixDef_250, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [h_le_hyp_15222, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g) (artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (matrixMatrixDef_250 τ) 0 0 (matrixMatrixDef_250 (arithmeticAction γ.1 τ)) with h_step_hyp_50862
    have hR : matrixMatrixDef_80 A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, matrixMatrixDef_80, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (matrixMatrixDef_80 A)ᵀ * P = P * matrixMatrixDef_80 A := by
      rw [hR, h_step_hyp_50862, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have h_eq_hyp_1778 : matrixMatrixDef_80 A * matrixMatrixDef_80 A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨val_fld_5668, -⟩ := matrix_linear_eq_lem_7998 g
    have diff_det_eq_of_matrix_lem_6 : IsUnit P.det := by
      rw [h_step_hyp_50862, det_fromBlocks_zero₂₁, (val_fld_5668 τ hτ.1).2.2.2.1, (val_fld_5668 _ h_step_hyp_17702.1).2.2.2.1, mul_one]
      exact isUnit_one
    have matrix_linear_mem_lem_1702 : ((matrixMatrixDef_80 A)ᵀ * P * matrixMatrixDef_80 A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, h_eq_hyp_1778, Matrix.mul_one, mul_nonsing_inv P diff_det_eq_of_matrix_lem_6, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have h_mem_hyp_2074 : P⁻¹ * (matrixMatrixDef_80 A)ᵀ * P ∈ Submodule.span ℝ (matrixMatrixDef_80 '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P diff_det_eq_of_matrix_lem_6, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact matrix_linear_mem_lem_1702) A rfl h_mem_hyp_2074 (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (artinGaloisDef_1040 g)).pi fun _ =>
      (Set.univ : Set (artinGaloisDef_1040 g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : IsMultiplicativeSpectrumPoint g => (γ.1 : artinGaloisDef_1040 g → artinGaloisDef_1040 g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end MatrixLinearNs2372
