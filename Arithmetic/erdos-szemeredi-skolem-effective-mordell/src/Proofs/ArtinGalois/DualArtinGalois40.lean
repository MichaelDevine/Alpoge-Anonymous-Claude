module
public import Proofs.ArtinGalois.DualArtinGaloisEqPart8
public import Proofs.ArtinGalois.NeronArtinGalois180
public import Proofs.ArtinGalois.ArtinGaloisNs2570ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs1702
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
  {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F}

abbrev artinGaloisDef_40 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* ArtinGaloisStruct462) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' Set.range a₃)

def artinGaloisDef_1534 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* ArtinGaloisStruct462) : L₃ →+* artinGaloisDef_40 ψ a₃ :=
  ((algebraMap ArtinGaloisStruct462 F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def artinGaloisDef_804 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* ArtinGaloisStruct462) : K →+* artinGaloisDef_40 ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem artin_galois_eq_lem_602 {L₃ : Type} [Field L₃] (a₃ : L₃ →+* ArtinGaloisStruct462) (x : L₃) :
    (artinGaloisDef_1534 ψ a₃ x : F) = algebraMap ArtinGaloisStruct462 F (a₃ x) := rfl

theorem artin_galois_prop_lem_2434 (hψ : SchemesCurvesNs520 a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* ArtinGaloisStruct462) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    IsCompositum (algebraMap L L₃) (algebraMap L K) (artinGaloisDef_1534 ψ a₃) (artinGaloisDef_804 ψ a₃) := by
  refine Neron.AbelianHeightsNs164.ArtinGaloisNs2570.artin_galois_prop_lem_1260 _ _
    (artin_galois_mem_of_ideal_lem_2 hψ) ?_ ?_
  · ext l
    change algebraMap ArtinGaloisStruct462 F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((artin_galois_eq_lem_10234
      (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem artin_galois_eq_lem_5010 (hψ : SchemesCurvesNs520 a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* ArtinGaloisStruct462) (hab : a'.comp b = a)
    (h₁ : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ ArtinGaloisStruct462) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462),
      f.comp (algebraMap K K') = artinGaloisDef_804 ψ (algebraMap M ArtinGaloisStruct462) ∧
        IsCompositum (a'.codRestrict M haM) (algebraMap L' K')
          (artinGaloisDef_1534 ψ (algebraMap M ArtinGaloisStruct462)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    artin_galois_prop_lem_2434 hψ (algebraMap M ArtinGaloisStruct462) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine Neron.CoreArithmeticNs2758.schemes_curves_le_lem_68 (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem artin_galois_mem_lem_324 (a' : L →+* ArtinGaloisStruct462) (T : Finset ArtinGaloisStruct462) :
    ∃ M : IntermediateField ℚ ArtinGaloisStruct462, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] ArtinGaloisStruct462 := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set ArtinGaloisStruct462)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set ArtinGaloisStruct462), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ ArtinGaloisStruct462) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ ArtinGaloisStruct462) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem lin_indep_prop_lem_38 (hψ : SchemesCurvesNs520 a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* ArtinGaloisStruct462)
    (hab : a'.comp b = a)
    (h₁ : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap ArtinGaloisStruct462 F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent ArtinGaloisStruct462 (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, h_le_hyp_15442⟩ := artin_galois_mem_lem_324 a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := artin_galois_eq_lem_5010 hψ b a' hab h₁ M haM
  have h_step_hyp_33618 : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)) := (artinGaloisDef_1534 ψ (algebraMap M ArtinGaloisStruct462)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap ArtinGaloisStruct462 F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, h_le_hyp_15442 _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      artin_galois_eq_lem_602, h_step_hyp_33618] using hg')) i
  exact congrArg Subtype.val h0

public theorem artin_galois_eq_lem_6330 : IsCoreArithmeticEqPred812 := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => artin_galois_subset_lem_44 hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨artinGaloisDef_40 ψ a', inferInstance, (artinGaloisDef_1534 ψ a').toAlgebra, (artinGaloisDef_804 ψ a').toAlgebra,
    artin_galois_prop_lem_2434 hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ ArtinGaloisStruct462 := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have h_lt_hyp_1186 : Set.range (algebraMap M ArtinGaloisStruct462) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have h_step_hyp_33556 : artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462) = artinGaloisDef_40 ψ a' := by
    simp only [artinGaloisDef_40, h_lt_hyp_1186]
  obtain ⟨f, hfK, hf⟩ := artin_galois_eq_lem_5010 hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap ArtinGaloisStruct462 F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (artinGaloisDef_1534 ψ (algebraMap M ArtinGaloisStruct462)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap ArtinGaloisStruct462 F).toAlgebra = ‹Algebra ArtinGaloisStruct462 F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact lin_indep_prop_lem_38 hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' Set.range a') =
        artinGaloisDef_40 ψ (algebraMap M ArtinGaloisStruct462) from h_step_hyp_33556.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end ArtinGaloisNs1702
end Arithmetic2.AbelianHeights.Dual
