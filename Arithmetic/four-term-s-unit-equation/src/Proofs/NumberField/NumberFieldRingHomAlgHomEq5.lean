import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs1006

theorem eq_of_ring_hom_lem_140 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (auxDef_523 u) = auxDef_523 (f ∘ u) := by
  simp only [auxDef_523, aux_sym_3862, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem aux_le_lem_9325 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : aux_sym_142 S a) : numberFieldExpDef_8 a ≤ aux_decl_297 (· ∈ S) := by
  refine aux_sym_5167.aux_sym_6426.Field.aux_sym_9806.le_of_number_field_lem_3 _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra aux_sym_6589
  rcases hF v aux_sym_6589 j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end AuxNs1006

theorem AuxNs1006 : auxDef_8760 := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : auxDef_523 ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ aux_sym_71 j) =
        algebraMap F (AlgebraicClosure F) (auxDef_523 (a ∘ aux_sym_71 j)) := by
      rw [AuxNs1006.eq_of_ring_hom_lem_140]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := AuxNs1006.aux_le_lem_9325 S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end aux_sym_5167.AuxNs2095
