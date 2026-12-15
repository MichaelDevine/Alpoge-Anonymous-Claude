import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2MatrixDetNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem combinatorics_graph_le_lem_2680 : IsArtinGaloisEqPred2130 := by
  intro sp mvpolyPolyDef_182 _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend ArtinGaloisStruct462 K).2 (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) (C.ρ γ) (C.mvpoly_poly_eq_lem_416 γ)
    obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 _ _ ArtinGaloisStruct462 K ArtinGaloisStruct462 _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.val_fld_442 _ _ ArtinGaloisStruct462 K ArtinGaloisStruct462 _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.matrix_linear_ne_zero_lem_412 y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.forms _ _ ArtinGaloisStruct462 K ArtinGaloisStruct462 _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h1 a)).exists
      refine ((mvpolyPolyDef_182 ArtinGaloisStruct462 K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (matrix_det_ne_zero_lem_26 h3)).2.2 _ h4 _
        (LinearRecurrenceNs4.convex_measure_mem_lem_12 h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.card_prod_le_lem_2 _ _ ArtinGaloisStruct462 K ArtinGaloisStruct462 _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end Arithmetic2.Parshin.Data2
