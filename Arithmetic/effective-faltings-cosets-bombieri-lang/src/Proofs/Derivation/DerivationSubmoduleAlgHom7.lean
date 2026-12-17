module
public import Proofs.Submodule.SubmoduleAlgHomFinsetMem
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq45
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomNeZero3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open AuxNs1822 AuxNs5074

theorem aux_lem_33013 : AuxNs5074 := by
  intro hCK h_step_13802 h_step_22190 k _ _ r ι ρ hρ ω G hSp h_step_8071 hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_20122⟩ := hCK k r ι ρ hρ ω hSp h_step_8071 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have aux_sym_7719 : ∀ t, (∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ∧ derivationLinearMapFinsetDef_2 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, aux_sym_6910⟩ := aux_lem_5640 (K := K) e
  have h_step_51435 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ∧ derivationLinearMapFinsetDef_2 ω o ξ D = t :=
    fun t ht => (aux_sym_7719 t).2 ((aux_sym_6910 t).1 ht)
  by_cases aux_sym_3246 : ∀ D' : Derivation E C C, D' = 0
  · have h_step_12634 : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := alg_hom_eq_lem_324 (C := C)
        (IntermediateFieldDerivationNs38.of_derivation_lem_247 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [aux_sym_3246 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← aux_sym_7719 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_step_12634 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at aux_sym_3246
    obtain ⟨D', hD'⟩ := aux_sym_3246
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_step_20122 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← aux_sym_6589]
      exact hf v
    have h_step_35436 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a o ξ v = 0 := by
      intro v i
      have h_step_54789 : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (aux_sym_6910 _).2 ((aux_sym_7719 _).1 ⟨_, h_step_54789, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := h_step_13802 k r ι ρ hρ ω G h_step_8071 E C K o ξ h hξ hmax p lam h_step_35436
    obtain ⟨F', hF', hd'⟩ := intermediate_field_exists_lem ξ hξ y F hF hd
    refine (h_step_22190 k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => eq_zero_of_intermediate_field_derivation_lem_2 (w' := fun D i => ∑ a, lam i a • ω.aux_sym_42 a o' y D) hN' h_step_51435 hn hrel hSp h hξ hw)
      (fun _ hs => eq_zero_of_intermediate_field_derivation_lem_11 (w' := fun D i => ∑ a, lam i a • ω.aux_sym_42 a o' y D) hN' h_step_51435 hn hrel hSp
        h_step_8071 h hξ hs) F' hF' hd').elim

end AuxNs3019.AuxNs3294
