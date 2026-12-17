import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section

namespace aux_sym_9716.P.AuxNs2654
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma aux_sym_1428 {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : aux_sym_364 R (a * b) = aux_sym_364 R a * aux_sym_364 R b := by
  ext i k; simp [aux_sym_364, mul_apply]

lemma aux_eq_lem_14325 {R : Type} [Ring R] : aux_sym_364 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [aux_sym_364, one_apply, h]

lemma eq_of_matrix_lem_169 (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (aux_sym_364 ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((aux_sym_364 ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, aux_sym_364]

lemma complex_eq_of_matrix_lem_66 (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (aux_sym_364 ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, aux_sym_364]

lemma eq_of_matrix_lem_2 (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (aux_sym_364 ℝ a * b).map Complex.ofReal = aux_sym_364 ℂ a * b.map Complex.ofReal := by
  ext i k; simp [aux_sym_364, mul_apply]

lemma complex_eq_of_matrix_lem_16 (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * aux_sym_364 ℝ a).map Complex.ofReal = b.map Complex.ofReal * aux_sym_364 ℂ a := by
  ext i k; simp [aux_sym_364, mul_apply]

lemma aux_lem_472 (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => aux_sym_364 ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => aux_sym_364 ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← aux_sym_1428, Units.inv_mul, aux_eq_lem_14325, one_mulVec]
  · simp only [mulVec_mulVec, ← aux_sym_1428, Units.mul_inv, aux_eq_lem_14325, one_mulVec]

end aux_sym_9716.P.AuxNs2654

open aux_sym_9716.P.AuxNs2654 Matrix in
theorem aux_sym_9716.P.aux_decl_33 : aux_sym_9716.auxDef_3558 := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold aux_sym_9716.AuxNs146 at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * aux_sym_9716.aux_sym_364 ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => aux_sym_9716.aux_sym_364 ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, eq_of_matrix_lem_169]
    rw [e]; exact hb.comp (aux_lem_472 γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, complex_eq_of_matrix_lem_66, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, complex_eq_of_matrix_lem_66]⟩
  · rw [Matrix.mul_assoc, ← eq_of_matrix_lem_2, hc, complex_eq_of_matrix_lem_16, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
