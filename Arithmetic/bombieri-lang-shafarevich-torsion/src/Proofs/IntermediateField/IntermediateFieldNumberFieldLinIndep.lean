module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank9
public import Proofs.IntermediateField.IntermediateFieldFinrankLinIndep

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs3762
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
  {a : L →+* aux_sym_7787} {ψ : K →+* F}

abbrev aux_sym_217 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* aux_sym_7787) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' Set.range a₃)

def ringHomAlgHomSubfieldDef_2 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* aux_sym_7787) : L₃ →+* aux_sym_217 ψ a₃ :=
  ((algebraMap aux_sym_7787 F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def auxDef_6836 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* aux_sym_7787) : K →+* aux_sym_217 ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem alg_hom_eq_of_ring_hom_lem {L₃ : Type} [Field L₃] (a₃ : L₃ →+* aux_sym_7787) (x : L₃) :
    (ringHomAlgHomSubfieldDef_2 ψ a₃ x : F) = algebraMap aux_sym_7787 F (a₃ x) := rfl

theorem alg_hom_of_ring_hom_lem_7 (hψ : AuxNs3603 a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* aux_sym_7787) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    IsCompositumInternal (algebraMap L L₃) (algebraMap L K) (ringHomAlgHomSubfieldDef_2 ψ a₃) (auxDef_6836 ψ a₃) := by
  refine AuxNs4886.AuxNs1945.AuxNs5624.alg_hom_of_ring_hom_subfield_lem _ _
    (aux_lem_1235 hψ) ?_ ?_
  · ext l
    change algebraMap aux_sym_7787 F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((subfield_eq_lem_6
      (Set.range ψ ∪ algebraMap aux_sym_7787 F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem ring_hom_alg_hom_eq_of_intermediate_field_lem_2 (hψ : AuxNs3603 a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* aux_sym_7787) (hab : a'.comp b = a)
    (h₁ : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* aux_sym_217 ψ (algebraMap M aux_sym_7787),
      f.comp (algebraMap K K') = auxDef_6836 ψ (algebraMap M aux_sym_7787) ∧
        IsCompositumInternal (a'.codRestrict M haM) (algebraMap L' K')
          (ringHomAlgHomSubfieldDef_2 ψ (algebraMap M aux_sym_7787)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    alg_hom_of_ring_hom_lem_7 hψ (algebraMap M aux_sym_7787) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine AuxNs4886.AuxNs4712.aux_lem_4996 (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem aux_lem_7612 (a' : L →+* aux_sym_7787) (T : Finset aux_sym_7787) :
    ∃ M : IntermediateField ℚ aux_sym_7787, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] aux_sym_7787 := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set aux_sym_7787)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set aux_sym_7787), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ aux_sym_7787) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ aux_sym_7787) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem lin_indep_of_number_field_ring_hom_lem (hψ : AuxNs3603 a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* aux_sym_7787)
    (hab : a'.comp b = a)
    (h₁ : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap aux_sym_7787 F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent aux_sym_7787 (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, h_step_56129⟩ := aux_lem_7612 a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := ring_hom_alg_hom_eq_of_intermediate_field_lem_2 hψ b a' hab h₁ M haM
  have h_step_29611 : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (aux_sym_217 ψ (algebraMap M aux_sym_7787)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : aux_sym_217 ψ (algebraMap M aux_sym_7787)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : aux_sym_217 ψ (algebraMap M aux_sym_7787)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (aux_sym_217 ψ (algebraMap M aux_sym_7787)) := (ringHomAlgHomSubfieldDef_2 ψ (algebraMap M aux_sym_7787)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap aux_sym_7787 F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, h_step_56129 _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      alg_hom_eq_of_ring_hom_lem, h_step_29611] using hg')) i
  exact congrArg Subtype.val h0

public theorem aux_lem_20207 : auxDef_3895 := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => intermediate_field_alg_hom_subset_of_finset_lem hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨aux_sym_217 ψ a', inferInstance, (ringHomAlgHomSubfieldDef_2 ψ a').toAlgebra, (auxDef_6836 ψ a').toAlgebra,
    alg_hom_of_ring_hom_lem_7 hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ aux_sym_7787 := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have h_step_29088 : Set.range (algebraMap M aux_sym_7787) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have h_step_29544 : aux_sym_217 ψ (algebraMap M aux_sym_7787) = aux_sym_217 ψ a' := by
    simp only [aux_sym_217, h_step_29088]
  obtain ⟨f, hfK, hf⟩ := ring_hom_alg_hom_eq_of_intermediate_field_lem_2 hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (aux_sym_217 ψ (algebraMap M aux_sym_7787)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap aux_sym_7787 F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ aux_sym_217 ψ (algebraMap M aux_sym_7787)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : aux_sym_217 ψ (algebraMap M aux_sym_7787)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (ringHomAlgHomSubfieldDef_2 ψ (algebraMap M aux_sym_7787)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap aux_sym_7787 F).toAlgebra = ‹Algebra aux_sym_7787 F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact lin_indep_of_number_field_ring_hom_lem hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' Set.range a') =
        aux_sym_217 ψ (algebraMap M aux_sym_7787) from h_step_29544.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end AuxNs3762
end aux_sym_5167.aux_sym_6953.Dual
