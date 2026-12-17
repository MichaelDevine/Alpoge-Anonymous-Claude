import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMatrixDetNeZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_28764 : auxDef_13418 := by
  intro sp aux_sym_1403 _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend aux_sym_7787 K).2 (γ : aux_sym_7787 →+* aux_sym_7787) (C.ρ γ) (C.aux_sym_1933 γ)
    obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 _ _ aux_sym_7787 K aux_sym_7787 _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.aux_sym_1088 _ _ aux_sym_7787 K aux_sym_7787 _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.aux_sym_5212 y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.aux_sym_4531 _ _ aux_sym_7787 K aux_sym_7787 _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (AuxNs146.aux_sym_208 h1 a)).exists
      refine ((aux_sym_1403 aux_sym_7787 K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (matrix_det_ne_zero_lem_12 h3)).2.2 _ h4 _
        (AuxNs146.aux_sym_208 h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.aux_sym_1287 _ _ aux_sym_7787 K aux_sym_7787 _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
