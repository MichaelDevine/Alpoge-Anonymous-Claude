import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44

noncomputable section
namespace aux_sym_5167.aux_sym_7037.IntermediateFieldPolyNs25
open AuxNs6291

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def aux_sym_362 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem alg_hom_eq_lem_397 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (aux_sym_362 h a) = algebraMap R₁ E a := (h a).choose_spec

theorem aux_lem_18200 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (aux_sym_362 h), (Polynomial.map_ne_zero_iff (aux_sym_362 h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (aux_sym_362 h) = algebraMap R₁ E := RingHom.ext fun a => alg_hom_eq_lem_397 h a
  rw [hc]
  exact he

theorem of_alg_hom_lem_222 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (aux_lem_18200 h ha)

end

end IntermediateFieldPolyNs25

open IntermediateFieldPolyNs25 in
theorem aux_sym_1809 : auxDef_11073 := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, h_step_10938, hB⟩ := exists_isTranscendenceBasis_superset hind
  have h_step_20181 : τ ∈ B := h_step_10938 rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, h_step_20181⟩ : B)}ᶜ with hS0
  have h_step_35349 : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, h_step_20181⟩ : B)).1 hB.1).2
  have h_step_9945 : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 h_step_35349
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have h_step_21389 : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have h_step_23551 : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have h_step_46296 : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have h_step_37980 : Transcendental K' τ := of_alg_hom_lem_222 (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), h_step_46296 a a.2⟩, rfl⟩) h_step_9945
  set h_step_43083 := algebraicClosure K' ℂ with h_step_14704
  have h_step_200 : Transcendental h_step_43083 τ := fun ha => h_step_37980 (ha.restrictScalars K')
  have h_step_49752 : ∀ x ∈ K', x ∈ h_step_43083 := fun x hx => h_step_43083.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := h_step_43083.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ h_step_43083 := fun x => Iff.rfl
  have h_step_16209 : IsAlgClosed h_step_43083 := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (h_step_49752 _ (h_step_21389 _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact h_step_16209
  · exact of_alg_hom_lem_222 (R₂ := h_step_43083) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) h_step_200
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => aux_lem_18200 (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (h_step_49752 _ (h_step_21389 _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (h_step_49752 _ (h_step_23551 _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end aux_sym_5167.aux_sym_7037
