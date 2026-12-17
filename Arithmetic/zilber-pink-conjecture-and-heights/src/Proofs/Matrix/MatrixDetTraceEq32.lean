import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixFinsetSumEq2
import Proofs.Matrix.MatrixComplexFinsetEq9
import Proofs.Matrix.MatrixTraceSubmoduleEq2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix

variable {g : ℕ}

private lemma aux_eq_lem_13430 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B := by
  unfold matrixDef_73
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma aux_eq_lem_6803 {κ : Type} [DecidableEq κ] : matrixDef_73 (1 : Matrix κ κ ℤ) = 1 := by
  unfold matrixDef_73
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma aux_eq_lem_16091 (γ : aux_sym_5458 g) :
    (matrixDef_73 γ.1)ᵀ * J (Fin g) ℝ * matrixDef_73 γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : AuxNs196 g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [matrixDef_73] using h

private lemma aux_eq_lem_8692 (A : AuxNs196 g ℤ) : toR (aux_sym_345 A) = matrixDef_73 A := by
  ext i j
  simp [toR, aux_sym_345, matrixDef_73]

theorem aux_lem_12285 : aux_sym_8303 := by
  intro g c hc
  obtain ⟨c', hc', aux_sym_2784⟩ := aux_lem_11003 g c hc
  obtain ⟨C, hC⟩ := aux_lem_3321 (aux_sym_6975 g ⊕ aux_sym_6975 g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : aux_sym_5458 g | ∃ τ, AuxNs143 c τ ∧ AuxNs143 c (aux_sym_47 γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, h_step_15608⟩ i j
    obtain ⟨hW, -⟩ := aux_sym_2784 τ hτ
    obtain ⟨hW', -⟩ := aux_sym_2784 _ h_step_15608
    have hP := ((aux_lem_22147 _ _ c' (aux_sym_9137 τ) _ hc' hW).2 (aux_sym_9137 (aux_sym_47 γ.1 τ)) _ hW').2
    set G := matrixDef_73 γ.1 with hG
    set H := matrixDef_73 (γ⁻¹).1 with hH
    set K := aux_sym_822 τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← aux_eq_lem_13430, ← aux_eq_lem_6803]
      exact congrArg (fun γ : aux_sym_5458 g => matrixDef_73 γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← aux_eq_lem_13430, ← aux_eq_lem_6803]
      exact congrArg (fun γ : aux_sym_5458 g => matrixDef_73 γ.1) (inv_mul_cancel γ)
    obtain ⟨h_step_48202, h_step_38378, -, h_step_1507⟩ := aux_lem_15994 g
    have hcx : aux_sym_822 (aux_sym_47 γ.1 τ) = G * K * H := by
      rw [h_step_48202, (h_step_1507 _ (h_step_38378 γ).1).2 τ hτ.1 |>.2.1, aux_eq_lem_8692, inv_eq_right_inv hGH]
    have hS := aux_eq_lem_16091 γ
    rw [← hG] at hS
    have h_step_55315 : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * aux_sym_9137 (aux_sym_47 γ.1 τ) = aux_sym_9137 τ * H := by
      simp only [aux_sym_9137, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * aux_sym_9137 τ = aux_sym_9137 (aux_sym_47 γ.1 τ) * G := by
      simp only [aux_sym_9137, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [h_step_55315, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (aux_sym_6975 g ⊕ aux_sym_6975 g) (aux_sym_6975 g ⊕ aux_sym_6975 g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (aux_sym_9137 τ) 0 0 (aux_sym_9137 (aux_sym_47 γ.1 τ)) with h_step_45036
    have hR : matrixDef_73 A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, matrixDef_73, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (matrixDef_73 A)ᵀ * P = P * matrixDef_73 A := by
      rw [hR, h_step_45036, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have h_step_10213 : matrixDef_73 A * matrixDef_73 A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨aux_sym_9303, -⟩ := aux_lem_18853 g
    have aux_sym_6395 : IsUnit P.det := by
      rw [h_step_45036, det_fromBlocks_zero₂₁, (aux_sym_9303 τ hτ.1).2.2.2.1, (aux_sym_9303 _ h_step_15608.1).2.2.2.1, mul_one]
      exact isUnit_one
    have aux_sym_6778 : ((matrixDef_73 A)ᵀ * P * matrixDef_73 A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, h_step_10213, Matrix.mul_one, mul_nonsing_inv P aux_sym_6395, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have h_step_26873 : P⁻¹ * (matrixDef_73 A)ᵀ * P ∈ Submodule.span ℝ (matrixDef_73 '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P aux_sym_6395, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact aux_sym_6778) A rfl h_step_26873 (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (aux_sym_6975 g)).pi fun _ =>
      (Set.univ : Set (aux_sym_6975 g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : aux_sym_5458 g => (γ.1 : aux_sym_6975 g → aux_sym_6975 g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end aux_sym_9078
