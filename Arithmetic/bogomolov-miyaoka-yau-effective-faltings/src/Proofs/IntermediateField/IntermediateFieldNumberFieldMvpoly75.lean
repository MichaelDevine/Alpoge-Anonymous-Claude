import Proofs.General.AuxLemmas779
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly86
import Proofs.NumberField.NumberFieldIdealLocalizationSurjective
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyExists3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq32

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

open AuxNs5195 AuxNs4536.AuxNs5806 AuxNs5806 in
theorem aux_lem_8940 : AuxNs5195 := by
  intro aux_sym_3943 aux_sym_3527 presentation aux_sym_7210 aux_sym_1024 aux_sym_7563 finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_step_26491⟩ := aux_sym_7563 K G
  have aux_sym_2075 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.AuxStruct13 aux_sym_335, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := aux_sym_1817 aux_sym_3943 aux_sym_3527 presentation aux_sym_7210 aux_sym_1024 K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := aux_exists_lem_78 aux_sym_1024 hρ H span closed aux_sym_2075
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_step_47735, hσ⟩ := h_step_26491 X hX
  obtain ⟨g, θ, h_step_15124, h_step_53332, h_step_34880⟩ := AuxNs4536.AuxNs5687.aux_lem_14694 ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) aux_sym_335
  refine ⟨g, (hfin.image (aux_decl_258 e)).toFinset, fun F _ h_step_19436 P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  have : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, h_step_47210, hQ', hPQ, hon, aux_sym_8921, h_step_43670⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    h_step_15124 h_step_53332 L o ζ hgen σ h_step_47735 h_step_34880 F aux_sym_335 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨aux_decl_258 e H', (Set.Finite.mem_toFinset _).2 ⟨H', h_step_47210, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [aux_iff_lem_1904, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((aux_iff_lem_1904 e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ aux_sym_8921
  · rw [← eq_of_number_field_lem_3 hΛ]
    exact h_step_43670

end AuxNs4536.AuxNs1624
