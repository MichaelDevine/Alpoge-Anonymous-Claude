module
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe33

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs141

theorem aeval_ne_zero_lem_14 {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {aux_sym_533 : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : AuxNs4315 aux_sym_533 R)
    (h_step_52766 : ∃ k, aeval t (R.coeff k) ≠ 0) (h_step_52087 : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ aux_sym_533 ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := h_step_52766
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact h_step_52087

end AuxNs141

theorem intermediate_field_number_field_le_of_mvpoly_lem {G : ℕ → ℕ} (h_step_2868 : AuxNs5666.AuxNs1919 G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r aux_sym_533 : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, AuxNs4315 aux_sym_533 (R l))
    (h_step_52766 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (h_step_52087 : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * aux_sym_533 ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G aux_sym_533 * (1 + ∑ q, aux_sym_4157.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, aux_sym_8921⟩ := intermediate_field_number_field_le_of_poly_lem F₁ e (fun _ => aux_sym_533) fun l =>
    AuxNs141.aeval_ne_zero_lem_14 F₁ t (e l) (R l) (hRb l) (h_step_52766 l) (h_step_52087 l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have h_step_43670 : ∀ l, aux_sym_4157.ht (y l) ≤ G aux_sym_533 * (1 + ∑ q, aux_sym_4157.ht (t q)) := by
    intro l
    have h := h_step_2868 aux_sym_533 F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, AuxNs5908.alg_hom_eq_of_number_field_lem_2] using h
    · obtain ⟨k, hk⟩ := h_step_52766 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact h_step_52087 l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using aux_sym_8921
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, aux_sym_4157.ht (y l) := AuxNs5908.finrank_sum_le_of_number_field_lem_6 y
      _ ≤ finrank ℚ F' * ((r + 1) * (G aux_sym_533 * (1 + ∑ q, aux_sym_4157.ht (t q)))) := by
        gcongr
        calc ∑ l, aux_sym_4157.ht (y l) ≤ ∑ _l : Fin (r + 1), (G aux_sym_533 * (1 + ∑ q, aux_sym_4157.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => h_step_43670 l
          _ = _ := by simp

end AuxNs3019.AuxNs3294.AuxNs5236
