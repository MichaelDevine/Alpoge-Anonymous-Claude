module
public import Proofs.General.AuxDefs20
public import Proofs.IntermediateField.IntermediateFieldValuationRingHom
public import Proofs.Valuation.ValuationMvpolyLocalRingEq
public import Proofs.Submodule.FinrankSubmoduleLinIndep3
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.Valuation.ValuationMvpolyPolyEq4
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom
public import Proofs.Valuation.ValuationLocalRingRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal

namespace AuxNs4065

theorem of_valuation_alg_hom_lem_13 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ]
    [Algebra aux_sym_7787 Ω] {g : ℕ} (i : F →ₐ[aux_sym_7787] Φ) (l : Φ →ₐ[aux_sym_7787] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : valuationRingHomAlgHomDef_2 i (aux_sym_6637 w l) x) : valuationRingHomAlgHomDef_2 (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem aux_lem_8113 {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end AuxNs4065

private theorem aux_lem_28135 (hC : AuxNs6310.AuxNs5716) (hX : AuxNs4065.intermediateFieldSubfieldDef)
    (hR : AuxNs4065.valuationRingHomSubfieldDef_2) : auxDef_3419 := by
  intro _ h_step_53714 aux_sym_2575 h_step_41516 F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u aux_sym_8200 aux_sym_2961 aux_sym_7560 h_step_24646 h_step_24844 h_step_31574 h_step_30816
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun aux_sym_2961 z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun aux_sym_7560 z
  have hwl : valuationAlgHomNnrealDef s (aux_sym_6637 w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨aux_sym_2849, h_step_44532⟩ := h_step_24646
  obtain ⟨aux_sym_3296, h_step_13241⟩ := h_step_24844
  have h_step_4260 : valuationRingHomAlgHomDef_2 e w (b ∘ aux_sym_2849) := (aux_sym_2575 F E Ω b e s w hw h_step_31574).2.1 g aux_sym_2849 h_step_44532.aux_sym_3533
  have h_step_47604 := (AuxNs6310.aux_lem_23158 E Ω (e : E →+* Ω) w g (b ∘ aux_sym_2849) fun j => h_step_44532.frame.mem j).1 h_step_4260
  have h_step_32086 : valuationRingHomAlgHomDef_2 i₁ (aux_sym_6637 w l) (c ∘ aux_sym_3296) :=
    (aux_sym_2575 F F Φ c i₁ s (aux_sym_6637 w l) hwl h_step_30816).2.1 g aux_sym_3296 h_step_13241.aux_sym_3533
  have h_step_26715 : valuationRingHomAlgHomDef_2 (e.comp u) w ((l.comp c) ∘ aux_sym_3296) := aux_sym_2961 ▸ AuxNs4065.of_valuation_alg_hom_lem_13 i₁ l w _ h_step_32086
  have h_step_13612 := (AuxNs6310.aux_lem_23158 F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ aux_sym_3296)
    fun j => h_step_13241.frame.mem j).1 h_step_26715
  have h_step_2452 : AuxNs6310.subfieldDef_10 w (Set.range ((e.comp u) : F →+* Ω)) ≤ AuxNs6310.subfieldDef_10 w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have h_step_26597 : aux_sym_311 s (aux_sym_6637 w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → aux_sym_7787, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := h_step_31574 n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have h_step_38865 : ringHomAlgHomDef_68 i₂ i₁ := Dual.AuxNs5058.aux_lem_31934 _ _ _ _ _ _ _ _ aux_sym_8200
  have h_step_28772 : valuationNnrealDef_12 s g (aux_sym_6637 (aux_sym_6637 w l) i₂) := by
    have e2 : aux_sym_6637 (aux_sym_6637 w l) i₂ = aux_sym_6637 w b := by
      rw [← aux_sym_7560]
      rfl
    rw [e2]
    exact ⟨aux_sym_2849, h_step_44532⟩
  have h_step_43002 := (h_step_41516 F F Φ i₂ i₁ s (aux_sym_6637 w l) hwl g h_step_38865 h_step_28772 h_step_26597).1
  set S : Set Φ := i₂ '' {x | aux_sym_6637 w l (i₂ x) ≤ 1} ∪ i₁ '' {x | aux_sym_6637 w l (i₁ x) ≤ 1}
  have h_step_420 : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set h_step_15821 : Subfield κ := AuxNs6310.subfieldDef_10 w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField h_step_15821 κ := IntermediateField.adjoin h_step_15821 (Set.range (AuxNs6310.aux_decl_974 w ∘ b ∘ aux_sym_2849))
  have h_step_1362 : (Subfield.closure (Set.range (AuxNs6310.aux_decl_974 w ∘ b ∘ aux_sym_2849)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin h_step_15821 _)
  have hsub : Subfield.closure (AuxNs6310.aux_decl_974 w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact AuxNs4065.aux_lem_8113 _ h_step_15821 M h_step_1362 (hC F Ω b s w g aux_sym_2849 h_step_44532 x ((h2 x) ▸ hx))
    · rw [h1]
      have h_step_2121 : AuxNs6310.aux_decl_974 w (e (u x)) ∈ h_step_15821 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have h_step_9341 : AuxNs6310.aux_decl_974 w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, h_step_2121⟩
      exact isAlgebraic_algebraMap (⟨_, h_step_9341⟩ : M)
  have h_step_18820 : ∀ j, IsAlgebraic M ((AuxNs6310.aux_decl_974 w ∘ (l.comp c) ∘ aux_sym_3296) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S h_step_420 h_step_43002 (c (aux_sym_3296 j)) (h_step_13241.frame.mem j)))
  have h_step_11480 := hX κ h_step_15821 (AuxNs6310.subfieldDef_10 w (Set.range (e : E →+* Ω))) g _ _ h_step_2452 h_step_13612 h_step_47604 h_step_18820
  have hG : valuationRingHomAlgHomDef_2 e w ((l.comp c) ∘ aux_sym_3296) :=
    (AuxNs6310.aux_lem_23158 E Ω (e : E →+* Ω) w g ((l.comp c) ∘ aux_sym_3296) fun j => h_step_13241.frame.mem j).2 h_step_11480
  exact h_step_53714 F E Ω (l.comp c) e s w hw g aux_sym_3296 ⟨aux_sym_3296, h_step_13241⟩ hG

public theorem aux_lem_13058 : auxDef_3419 :=
  aux_lem_28135 AuxNs6310.aux_lem_24843 AuxNs4065.aux_lem_5435 AuxNs4065.aux_lem_30836

end aux_sym_5167.aux_sym_6953.AuxNs4104
