import Proofs.General.AuxLemmas639

noncomputable section

namespace aux_sym_5167.AuxNs5216

namespace IntermediateFieldKaehlerNs

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem aux_le_lem_1629 {A B : Set L} (h : A ⊆ B) : submoduleDef_122 k O l A ≤ submoduleDef_122 k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem finset_mem_lem_24 {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ submoduleDef_122 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ submoduleDef_122 k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_step_18726⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, h_step_18726⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact aux_le_lem_1629 (by simp) hxS
    · exact aux_le_lem_1629 (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem finset_ne_zero_lem_11 {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ submoduleDef_122 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ submoduleDef_122 k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ submoduleDef_122 k O l S) := by
    intro z hz
    by_cases h_step_18726 : z = 0
    · exact ⟨∅, by simp, fun h => (h h_step_18726).elim⟩
    · obtain ⟨S, hS, hm⟩ := finset_mem_lem_24 (h z hz h_step_18726)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz h_step_18726 => aux_le_lem_1629 ?_ (hm z hz h_step_18726)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem aux_mem_lem_23 {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : linear_map_aux k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ submoduleDef_122 k O l T) :
    r x ∈ submoduleDef_122 k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_step_18726⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz h_step_18726
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem of_finset_lem_115 (h_step_11635 : algHomDef_132) (h_step_19766 : intermediateFieldAlgHomFinsetDef_2) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : auxDef_725 O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, linear_map_aux k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_step_18726 => aux_le_lem_1629 ?_ (h_step_11635 k L O l _ z hk hl h_step_18726 (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let aux_sym_10280 : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed aux_sym_10280 := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have h_step_43422 : ∀ x ∈ F', x ∈ aux_sym_10280 := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have h_step_26117 : ∀ y ∈ E, y ∈ aux_sym_10280 := fun y hy => h_step_43422 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have h_step_36488 : ∀ y ∈ s, y ∈ aux_sym_10280 := fun y hy => h_step_43422 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, h_step_41496, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ aux_sym_10280, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (aux_sym_7139 k z, (l z : L)) ∈ submoduleDef_122 k O l aux_sym_10280 := by
      by_cases htF : IsAlgebraic F' t
      · have h_step_14548 : t ∈ aux_sym_10280 := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ aux_sym_10280 := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_step_26117 x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact h_step_14548
            · exact h_step_36488 x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_step_18726 => ?_⟩
        exact h_step_11635 k L O l aux_sym_10280 z hk hl h_step_18726
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := aux_sym_10280.toSubalgebra) hle (hT z hz))
      · have aux_sym_6778 : Transcendental aux_sym_10280 t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin aux_sym_10280 {t}).restrictScalars k
        have h_step_4309 : ∀ y ∈ aux_sym_10280, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin aux_sym_10280 {t}) (⟨y, hy⟩ : aux_sym_10280)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_step_4309 x (h_step_26117 x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin aux_sym_10280 {x} (Set.mem_singleton x)
            · exact h_step_4309 x (h_step_36488 x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (aux_sym_7139 k z, (l z : L)) ∈ submoduleDef_122 k O l G := fun z hz h_step_18726 =>
          h_step_11635 k L O l G z hk hl h_step_18726
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, h_step_50900, hS⟩ := finset_ne_zero_lem_11 T (fun z => (aux_sym_7139 k z, (l z : L))) hG
        obtain ⟨r1, h_step_41496, hr1⟩ := h_step_19766 k L O l aux_sym_10280 t S hk hl aux_sym_6778 fun z hz => h_step_50900 hz
        exact ⟨r1, h_step_41496, fun z hz h_step_18726 => aux_mem_lem_23 (zero_mem aux_sym_10280) ⟨h_step_41496, hr1⟩ (hS z hz h_step_18726)⟩
    obtain ⟨S, h_step_12052, hS⟩ := finset_ne_zero_lem_11 T (fun z => r1 (aux_sym_7139 k z, (l z : L))) hr1
    obtain ⟨r2, h_step_32065, aux_sym_4352⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (h_step_12052 hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz h_step_18726 => aux_mem_lem_23 (zero_mem E) ⟨h_step_32065, aux_sym_4352⟩ (hS z hz h_step_18726)⟩
    rw [LinearMap.comp_apply, h_step_41496 y (h_step_26117 y hy), h_step_32065 y hy]

end IntermediateFieldKaehlerNs

open IntermediateFieldKaehlerNs in
theorem aux_lem_31209 : AuxNs828 := by
  intro h_step_11635 h_step_19766 k L _ _ _ _ _ O l E T hk hl
  exact of_finset_lem_115 h_step_11635 h_step_19766 E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end aux_sym_5167.AuxNs5216
