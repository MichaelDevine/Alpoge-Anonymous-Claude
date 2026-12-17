module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly113
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq34
public import Proofs.IntermediateField.IntermediateFieldKaehlerPolyEq2
public import Proofs.IntermediateField.IntermediateFieldValuationPoly40

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs6182

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem of_derivation_lem_252 (hK : AuxNs3019.AuxNs6255.AuxNs699 k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem eq_of_derivation_lem_654 [CharZero k] (hK : IntermediateFieldAlgHomStruct k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = auxDef_3016 k K w u * D w := by
  have := AuxNs4348.intermediate_field_lem_48 hK w hw
  obtain ⟨aux_sym_8036, -⟩ := aux_sym_7555.kaehler_ne_zero_lem_3 hw
  have h := congrArg D.liftKaehlerDifferential (aux_sym_7555.kaehler_eq_lem_7 hw aux_sym_8036 u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem aux_mem_lem_348 {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end AuxNs6182

open AuxNs6182 in
theorem aux_lem_21734 : AuxNs6182 := by
  intro hU h_step_26455 h_step_36402 hCF k K _ _ _ _ hK D t h_step_21322 A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := of_derivation_lem_252 hK h_step_21322
  have hfin := AuxNs4348.intermediate_field_lem_48 hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have h_step_35391 := AuxNs6054.aux_lem_15054 hV hπ
    have h_step_21017 : D π ≠ 0 := by
      intro h0
      have h := eq_of_derivation_lem_654 hCK h_step_35391 D t
      rw [h0, mul_zero, h_step_21322] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have h_step_5169 : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : kaehlerSubmoduleDef_2 k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (h_step_36402 h_step_26455 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [eq_of_derivation_lem_654 hCK ht D π, h_step_21322, mul_one]
    obtain ⟨c, h_step_5169, aux_sym_9897⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, h_step_5169, fun a => (div_mul_cancel₀ _ h_step_21017).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, aux_mem_lem_348 hlt, hu ▸ h_step_21017, fun a => ?_, ?_⟩
    · rw [hu, aux_sym_9897 a, mul_div_cancel_right₀ _ h_step_21017]
      exact h_step_5169 a
    · intro a b
      have he : ∀ a, auxDef_3016 k K π (c a) ∈ V := fun a => h_step_26455 k K t ht hfin V π hV hπ (c a) (h_step_5169 a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * auxDef_3016 k K π (c b) - c b * auxDef_3016 k K π (c a)) := by
        simp only [aux_sym_9897, Derivation.leibniz, smul_eq_mul, eq_of_derivation_lem_654 hCK h_step_35391 D (c a),
          eq_of_derivation_lem_654 hCK h_step_35391 D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_step_21017)]
      exact V.sub_mem (V.mul_mem _ _ (h_step_5169 a) (he b)) (V.mul_mem _ _ (h_step_5169 b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [h_step_21322]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end aux_sym_5167.aux_sym_9420
