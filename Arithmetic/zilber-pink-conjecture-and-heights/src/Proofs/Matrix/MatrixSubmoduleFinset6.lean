import Proofs.Matrix.MatrixDetTraceLe9
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_6671.L
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker
variable {n : ℕ} {L : MatrixSumStruct n} {y z : aux_sym_3583 n ℝ}

theorem aux_lem_9510 (aux_sym_4813 : aux_sym_9078.aux_sym_7618) : auxDef_1901 := fun D P c hc => by
  obtain ⟨C, H⟩ := aux_sym_6198 aux_sym_4813 (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b aux_sym_8407 aux_sym_6691 using fun i => d.2 (Pi.single i 1)
  let v : aux_sym_5046 D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, aux_sym_7755 (v *ᵥ a) = ∑ i, (a i : ℚ) • aux_sym_7755 (b i) := fun a => by ext; simp [v, aux_sym_7755, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : aux_sym_3583 D.n ℤ, aux_sym_7755 a = ∑ i, (a i : ℚ) • aux_sym_7755 (Pi.single i 1) := fun a => by ext; simp [aux_sym_7755, Pi.single_apply]
  have r1 : ∀ x, matrixDef_73 v *ᵥ x ∈ aux_sym_4713 U := fun x => by
    rw [show matrixDef_73 v *ᵥ x = ∑ i, x i • aux_sym_8218 (aux_sym_7755 (b i)) by ext; simp [v, aux_sym_8218, aux_sym_7755, matrixDef_73, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (aux_sym_122.aux_lem_33201 (aux_sym_8407 i))
  have r2 : ∀ x ∈ aux_sym_4713 U, (((N : ℝ) • 1 - matrixDef_73 v)ᵀ * aux_sym_9261 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    aux_sym_122.aux_lem_7492 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := aux_sym_122.aux_eq_lem_5730 ((N : ℚ) • aux_sym_7755 (Pi.single i 1) - aux_sym_7755 (b i)) a
      rw [aux_sym_6691 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, aux_sym_8218, aux_sym_7755, matrixDef_73, h]) hx
  have aux_sym_1252 : ((N : ℝ) • 1 - matrixDef_73 v)ᵀ * D.aux_sym_6532 y * matrixDef_73 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (aux_sym_122.aux_mem_lem_1262 o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (aux_sym_9261 D.L ℝ)] at this
    rw [zero_mulVec, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have aux_sym_3759 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have aux_sym_4960 : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 hy).1
  have u := (aux_sym_122.aux_lem_24295 hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at aux_sym_1252
  have s : (matrixDef_73 v)ᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * matrixDef_73 v := smul_right_injective _ aux_sym_3759.ne' (by
    have := congrArg transpose aux_sym_1252
    simp only [transpose_smul, transpose_mul, aux_sym_4960, transpose_transpose, ← mul_assoc] at this
    exact this.trans aux_sym_1252.symm)
  have q : matrixDef_73 v * matrixDef_73 v = (N : ℝ) • matrixDef_73 v := by
    rw [← nonsing_inv_mul_cancel_left _ (matrixDef_73 v * matrixDef_73 v) u.isUnit, ← mul_assoc (D.aux_sym_6532 y), ← s, ← aux_sym_1252, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := trace_card_le_of_matrix_lem (e := (N : ℝ)⁻¹ • matrixDef_73 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ aux_sym_3759.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ aux_sym_3759.ne'] at aux_sym_5555
    have : (k : ℝ) ≤ D.n := by exact_mod_cast aux_sym_5336.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, aux_sym_5555, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos aux_sym_3759 aux_sym_3759])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (aux_sym_8407 i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, aux_sym_6691 i x hx, smul_zero]

end aux_sym_6671.R
