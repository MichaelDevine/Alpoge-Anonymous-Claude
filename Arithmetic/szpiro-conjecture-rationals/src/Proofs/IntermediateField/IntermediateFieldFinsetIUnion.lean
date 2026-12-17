module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem AuxNs652.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : AuxNs652 O K₀ K₁) (h₁₂ : AuxNs652 O K₁ K₂)
    (hle : K₀ ≤ K₁) : AuxNs652 O K₀ K₂ := by
  intro Ξ h_step_53136
  obtain ⟨h_step_54160, h_step_8064, h₁⟩ := h₁₂ Ξ h_step_53136
  obtain ⟨h_step_25781, h_step_52352, h₀⟩ := h₀₁ h_step_54160 h_step_8064
  refine ⟨h_step_25781, h_step_52352, fun strict D hD => ?_⟩
  obtain ⟨D₁, h_step_41229, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, h_step_1551, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (h_step_1551 x (hle hx)).trans (h_step_41229 x hx), hb₂⟩

def intermediateFieldDef_52 (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem iff_of_intermediate_field_lem_2 {K : IntermediateField ℚ M} {x : M} : x ∈ intermediateFieldDef_52 K ↔ IsAlgebraic K x := by
  rw [intermediateFieldDef_52, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_of_intermediate_field_lem_5 (K : IntermediateField ℚ M) : K ≤ intermediateFieldDef_52 K := fun x hx =>
  iff_of_intermediate_field_lem_2.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem of_intermediate_field_lem_13 [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (intermediateFieldDef_52 K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem of_intermediate_field_lem_16 [IsAlgClosed M] (alg : intermediateFieldFinsetDef) (h_step_300 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : AuxNs652 O K (intermediateFieldDef_52 K) := by
  classical
  intro Ξ h_step_53136
  choose! h_step_25781 h_step_52352 h using fun x (hx : x ∈ Ξ) => alg M O h_step_300 K x (iff_of_intermediate_field_lem_2.1 (h_step_53136 x hx))
  refine ⟨Ξ.biUnion h_step_25781, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact h_step_52352 x hx g hg

theorem aux_lem_10224 : auxDef_5218 := by
  intro alg simple M _ _ _ O h_step_300 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ AuxNs652 O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨intermediateFieldDef_52 K₀, le_of_intermediate_field_lem_5 K₀, of_intermediate_field_lem_13 K₀, by simp,
        of_intermediate_field_lem_16 alg h_step_300 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, aux_sym_9549⟩ := ih
      have h_step_41376 : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨intermediateFieldDef_52 (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (h_step_41376.trans (le_of_intermediate_field_lem_5 _)), of_intermediate_field_lem_13 _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_of_intermediate_field_lem_5 _ hx
        · exact le_of_intermediate_field_lem_5 _ (h_step_41376 (hs y hy))
      · exact (aux_sym_9549.trans (simple M O L hL x) hKL).trans (of_intermediate_field_lem_16 alg h_step_300 _) (hKL.trans h_step_41376)
  intro Ξ _
  obtain ⟨L, -, -, hs, aux_sym_9549⟩ := key Ξ
  exact aux_sym_9549 Ξ hs

end aux_sym_5167.V.AuxNs289
