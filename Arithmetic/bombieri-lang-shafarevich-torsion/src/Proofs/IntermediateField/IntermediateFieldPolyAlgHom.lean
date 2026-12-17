module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom17

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs6179
open Cardinal Polynomial IntermediateField

variable [Algebra aux_sym_7787 ℂ]

def algHomDef_15 {X : Type} [Field X] [Algebra aux_sym_7787 X] (j : X →ₐ[aux_sym_7787] ℂ) : X ≃ₐ[aux_sym_7787] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem complex_eq_of_intermediate_field_lem_4 {A : IntermediateField aux_sym_7787 ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem aux_sym_383 (hX : intermediateFieldAlgHomComplexDef_2) (B : IntermediateField aux_sym_7787 ℂ) [Countable B] (j : B →ₐ[aux_sym_7787] ℂ) :
    ∃ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (algHomDef_15 j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((complex_eq_of_intermediate_field_lem_4 hs).trans (complex_eq_of_intermediate_field_lem_4 ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (algHomDef_15 j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem aux_sym_114 (hX : intermediateFieldAlgHomComplexDef_2) (E : Type) [Field E] [Algebra aux_sym_7787 E] [Countable E] (i i' : E →ₐ[aux_sym_7787] ℂ) :
    ∃ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (algHomDef_15 i).toEquiv
  obtain ⟨σ, hσ⟩ := aux_sym_383 hX i.fieldRange (i'.comp (algHomDef_15 i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (algHomDef_15 i y)
  rw [show ((algHomDef_15 i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem aux_mem_lem_2754 (hX : intermediateFieldAlgHomComplexDef_2) (E : Type) [Field E] [Algebra aux_sym_7787 E] [Countable E]
    (i : E →ₐ[aux_sym_7787] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (algHomDef_15 i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have aux_sym_8921 : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have h_step_40890 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := aux_sym_114 hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars aux_sym_7787) (j.restrictScalars aux_sym_7787)
    have h_step_35766 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (h_step_35766 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, aux_sym_8993⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, aux_sym_8036⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [complex_eq_of_intermediate_field_lem_4 aux_sym_8993, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_step_27709, h_step_19508⟩ := hX A A (AlgEquiv.refl) t t _ _ aux_sym_8993 aux_sym_8993
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have h_step_35766 : σ a = a₂ := by
      have h := h_step_19508 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine aux_sym_8036 (h_step_35766 ▸ ha σ fun y => ?_)
    exact h_step_27709 ⟨i y, hmem y⟩

theorem aux_lem_22711 (hX : intermediateFieldAlgHomComplexDef_2) : auxDef_14048 := by
  unfold auxDef_14048 AuxNs6179
  intro _ E _ _ _ i
  exact ⟨fun a ha => aux_mem_lem_2754 hX E i a ha, fun i' => aux_sym_114 hX E i i'⟩

end AuxNs6179

public theorem aux_lem_18116 : auxDef_14048 :=
  AuxNs6179.aux_lem_22711 AuxNs6179.aux_lem_31627

end aux_sym_5167.aux_sym_6953.Dual
