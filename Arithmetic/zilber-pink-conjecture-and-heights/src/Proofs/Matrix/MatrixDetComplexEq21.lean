import Proofs.NumberField.NumberFieldMvpolyMatrix67
import Proofs.Matrix.MatrixDetRingHom4
import Proofs.Matrix.MatrixDetComplexEq10
import Proofs.General.AuxLemmas559
import Proofs.Matrix.MatrixDetRingHom10
import Proofs.Matrix.MatrixFinsetCard2

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.N
open aux_sym_5167.aux_sym_6953 Matrix Complex

variable {g : ℕ}

theorem aux_sym_161 {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem aux_lem_3381 (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : aux_sym_3628 g, matrixComplexDef_22 γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19]

theorem aux_exists_lem_373 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) : ∃ γ : aux_sym_5458 g, matrixDef_295 (aux_sym_47 γ.1 τ) := by
  have hA := aux_lem_33507 g
  obtain ⟨γ₀, m₀, hmax⟩ := aux_lem_16631 g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, h_step_48002⟩ := AuxNs4386.AuxNs1531.aux_lem_5291 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := AuxNs4386.AuxNs1531.aux_lem_27382 g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := aux_lem_3381 (Matrix.of fun i j => -round (matrixComplexDef_22 (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ).map im = AuxNs4386.AuxNs1531.congr U ((matrixComplexDef_22 γ₀ τ).map im) := by
    have f₁ : matrixComplexDef_22 (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [AuxNs4386.AuxNs1531.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, fun i hi => ?_, i₂.trans h_step_48002⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := AuxNs4386.AuxNs1531.aux_lem_28431 g
  have h1 := det_complex_eq_of_matrix_lem_2 m₃ s₂
  rw [show (matrixComplexDef_177 γ₃ (matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((matrixComplexDef_22 γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, AuxNs4386.AuxNs1531.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (aux_sym_161 d aux_sym_7167 aux_sym_4350 rfl).symm.trans (congrFun (congrFun (i₂.trans h_step_48002) 0) 0).symm
  have aux_sym_10106 := abs_le.1 (r₂ 0 0)
  have h7 := aux_sym_5151 0
  rw [← h3] at h2
  change ((matrixComplexDef_92 γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (matrixComplexDef_22 (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 aux_sym_10106
  have h_step_21241 : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem aux_lem_11488 {τ : aux_sym_3628 g} (h : matrixDef_295 τ) : AuxNs143 (1 / aux_sym_27 g) τ := by
  obtain ⟨hs, hr, ν, d, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, aux_sym_3336, h_step_48002⟩ := h
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_5167.AuxStruct51.AuxNs4699.sum_le_of_matrix_lem_33 ⟨ν, d, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, h_step_48002⟩
  have e : 1 / (aux_sym_27 g : ℝ) = 1 / (aux_sym_5167.AuxStruct51.auxDef_2541 g : ℝ) / 2 := by
    rw [show aux_sym_27 g = 2 * aux_sym_5167.AuxStruct51.auxDef_2541 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (aux_sym_5167.AuxStruct51.auxDef_2541 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (aux_sym_5167.AuxStruct51.auxDef_2541 g : ℝ) = c at aux_sym_8407 aux_sym_6691 aux_sym_5404 hp
  simp only [Matrix.map_apply] at aux_sym_8407 aux_sym_6691 aux_sym_5404
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun h_step_48002 _) _).trans (aux_sym_161 d aux_sym_7167 aux_sym_4350 rfl)
    have := aux_sym_6691 ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [aux_sym_3336 ⟨0, i.pos⟩ rfl]
  · nlinarith [aux_sym_5404 i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [aux_sym_8407 m, mul_nonneg hp h0]

theorem aux_lem_17742 : aux_sym_7693 := fun _ => ⟨aux_exists_lem_373, fun _ => aux_lem_11488⟩

end aux_sym_9078.N
