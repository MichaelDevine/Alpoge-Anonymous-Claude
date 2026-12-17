module
public import Proofs.Derivation.DerivationMvpolySubmoduleEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq29
public import Proofs.NumberField.NumberFieldDerivationMvpolyLe5
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs2895
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_15362 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : aux_sym_9536 g y a) : aux_sym_9536 g (y ∘ e) a := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_step_8519 ?_, h_step_53716.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end AuxNs2895

open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs2895 in
theorem aux_lem_4610 : AuxNs2895 := by
  intro h_step_36498 G G' hG hT h_step_52494 g k _ _ θ r ι _ ρ hρ ω AuxStruct114 hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := h_step_36498 k r ι ρ hρ ω AuxStruct114 hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := aux_eq_lem_5610 Φ₀
  obtain ⟨m, T, hgm, h_step_43070, h_step_44532, aux_sym_2965⟩ := finset_le_of_number_field_mvpoly_lem hG h_step_52494 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (aux_le_lem_5421 hG hi m).trans h_step_43070
  have h_step_47354 : g ≤ G' g := hgm.trans ((aux_sym_5016 hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have h_step_31574 : finsetDef_443 (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have h_step_47391 := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := aux_le_lem_3399 hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, aux_sym_388.mono h_step_47354 (aux_sym_388.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold AuxNs4389.aux_sym_9076
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [h_step_31574]
    exact h_step_44532.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (h_step_34433.rename _).mono h_step_47354, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact h_step_41775
  · rw [h_step_31574]
    exact aux_lem_15362 e ((aux_sym_2965 l).mono (by simpa using hmono 0 (by omega)))
  · rw [h_step_31574]
    exact aux_lem_15362 e ((aux_lem_30291 hG hT.1 hD Φ ha h_step_44532 hgm aux_sym_2965 i l).mono (hmono 10 (by omega)))

end AuxNs3019.AuxNs3294
