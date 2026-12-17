import Proofs.MvPolynomial.MvpolyMatrixRingHom15
import Proofs.Matrix.MatrixComplex6

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304

variable {g : ℕ}

theorem complex_eq_of_matrix_lem_82 (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_5201 τ (a + (2 : ℝ) • aux_sym_5846 l) = aux_sym_5201 τ a + (2 : ℂ) • aux_sym_5167.aux_sym_6953.aux_sym_8733 τ l.1 l.2 := by
  funext i
  simp only [aux_sym_5201, aux_sym_822, aux_sym_5846, aux_sym_5167.aux_sym_6953.aux_sym_8733, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem aux_lem_25577 : matrixComplexDef_188 := by
  intro g τ z z' hτ h_step_1732
  have h : aux_sym_4990 τ := hτ
  obtain ⟨a, rfl⟩ := eq_of_complex_lem_956 h z
  obtain ⟨a', rfl⟩ := eq_of_complex_lem_956 h z'
  obtain ⟨κ, hκ, e⟩ := h_step_1732
  have aux_sym_8482 (b : V (Fin g)) : aux_sym_317 2 τ ((2 : ℝ)⁻¹ • b) = aux_sym_296 2 τ b := funext fun t => by
    rw [aux_eq_lem_13289 h, AuxNs2092.K.aux_sym_317, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : aux_sym_317 2 τ ((2 : ℝ)⁻¹ • a') = (ex (aux_sym_822 a'.1 ⬝ᵥ aux_sym_5201 τ a') * κ *
      (ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 τ a))⁻¹) • aux_sym_317 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [aux_sym_8482, aux_sym_8482]
    funext c
    have e' := congrFun e c
    simp only [aux_sym_5167.aux_sym_6953.matrixComplexDef_77, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [aux_lem_22775 h, aux_lem_22775 h, e', sub_eq_add_neg, sub_eq_add_neg, eq_of_complex_lem_376, eq_of_complex_lem_376]
    field_simp [ne_zero_of_complex_lem_37]
  obtain ⟨l, hl⟩ := h.aux_lem_494 key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • aux_sym_5846 l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', complex_eq_of_matrix_lem_82]

end aux_sym_5167.aux_sym_6953.AuxNs6580
