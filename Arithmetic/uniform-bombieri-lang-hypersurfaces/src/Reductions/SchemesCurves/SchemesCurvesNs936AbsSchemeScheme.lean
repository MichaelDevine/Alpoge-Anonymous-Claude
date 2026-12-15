import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SchemesCurvesNs936

private def IsAbsSchemeSchemeEqPred (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def absSchemeDef {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, IsAbsSchemeSchemeEqPred X₁ X₂ i ⟶ IsAbsSchemeSchemeEqPred Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def absSchemeDef_6 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, IsAbsSchemeSchemeEqPred X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def schemeSchemeDef_44 (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ IsAbsSchemeSchemeEqPred X₁ X₂ :=
  Limits.Sigma.ι (IsAbsSchemeSchemeEqPred X₁ X₂) ⟨true⟩

private noncomputable def schemeSchemeDef_18 (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ IsAbsSchemeSchemeEqPred X₁ X₂ :=
  Limits.Sigma.ι (IsAbsSchemeSchemeEqPred X₁ X₂) ⟨false⟩

private theorem schemes_curves_eq_of_scheme_lem_76 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    schemeSchemeDef_44 X₁ X₂ ≫ Limits.Sigma.desc (absSchemeDef_6 f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (absSchemeDef_6 f₁ f₂) ⟨true⟩

private theorem schemes_curves_eq_of_scheme_lem_58 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    schemeSchemeDef_18 X₁ X₂ ≫ Limits.Sigma.desc (absSchemeDef_6 f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (absSchemeDef_6 f₁ f₂) ⟨false⟩

private theorem schemes_curves_eq_of_scheme_lem_1104 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    schemeSchemeDef_44 P₁ P₂ ≫ Limits.Sigma.map (absSchemeDef a₁ a₂) = a₁ ≫ schemeSchemeDef_44 X₁ X₂ :=
  Limits.Sigma.ι_map (absSchemeDef a₁ a₂) ⟨true⟩

private theorem schemes_curves_eq_of_scheme_lem_1120 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    schemeSchemeDef_18 P₁ P₂ ≫ Limits.Sigma.map (absSchemeDef a₁ a₂) = a₂ ≫ schemeSchemeDef_18 X₁ X₂ :=
  Limits.Sigma.ι_map (absSchemeDef a₁ a₂) ⟨false⟩

private theorem schemes_curves_eq_of_scheme_lem_68 {X₁ X₂ Z : Scheme.{u}} (f g : (∐ IsAbsSchemeSchemeEqPred X₁ X₂) ⟶ Z)
    (ht : schemeSchemeDef_44 X₁ X₂ ≫ f = schemeSchemeDef_44 X₁ X₂ ≫ g)
    (hf : schemeSchemeDef_18 X₁ X₂ ≫ f = schemeSchemeDef_18 X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def schemeDef_72 (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ IsAbsSchemeSchemeEqPred X₁ X₂ where
  hom := coprod.desc (schemeSchemeDef_44 X₁ X₂) (schemeSchemeDef_18 X₁ X₂)
  inv := Limits.Sigma.desc (absSchemeDef_6 (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, schemes_curves_eq_of_scheme_lem_76, Category.comp_id]
    · rw [coprod.inr_desc_assoc, schemes_curves_eq_of_scheme_lem_58, Category.comp_id]
  inv_hom_id := by
    apply schemes_curves_eq_of_scheme_lem_68
    · rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_76, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_58, coprod.inr_desc, Category.comp_id]

private theorem schemes_curves_eq_of_scheme_lem_178 (X₁ X₂ : Scheme.{u}) :
    (schemeDef_72 X₁ X₂).hom = coprod.desc (schemeSchemeDef_44 X₁ X₂) (schemeSchemeDef_18 X₁ X₂) := rfl

private noncomputable def schemeSchemeDef_58 (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem scheme_eq_lem_352 (P : Scheme.{u}) :
    (schemeSchemeDef_58 P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def schemeSchemeDef_30 (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem scheme_eq_lem_60 (P : Scheme.{u}) :
    (schemeSchemeDef_30 P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def schemeDef_100 {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem schemes_curves_prop_of_scheme_lem_534 {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {h_step_hyp_51272 : P' ⟶ X'} {h_step_hyp_38558 : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (coreArithmeticDef_660 : P' ≅ P) (zmodDef_180 : X' ≅ X)
    (h1 : h_step_hyp_51272 ≫ zmodDef_180.hom = coreArithmeticDef_660.hom ≫ fst) (h2 : zmodDef_180.hom ≫ f = f')
    (h3 : coreArithmeticDef_660.hom ≫ snd = h_step_hyp_38558) : IsPullback h_step_hyp_51272 h_step_hyp_38558 f' g := by
  have norm_sum_le_lem_24 : CommSq zmodDef_180.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback zmodDef_180.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso norm_sum_le_lem_24
  have core_arithmetic_prop_lem_2390 := h.paste_horiz hX
  have card_abs_le_lem_130 : CommSq coreArithmeticDef_660.hom (coreArithmeticDef_660.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback coreArithmeticDef_660.hom (coreArithmeticDef_660.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso card_abs_le_lem_130
  have core_arithmetic_prop_lem_2588 := hP.paste_horiz core_arithmetic_prop_lem_2390
  have hfst : h_step_hyp_51272 = coreArithmeticDef_660.hom ≫ fst ≫ zmodDef_180.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using core_arithmetic_prop_lem_2588

theorem schemes_curves_prop_of_scheme_lem_32 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (absSchemeDef a₁ a₂ i) (absSchemeDef_6 b₁ b₂ i) (absSchemeDef_6 f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := schemes_curves_prop_of_scheme_lem_164 u (IsAbsSchemeSchemeEqPred X₁ X₂) (IsAbsSchemeSchemeEqPred P₁ P₂)
      (absSchemeDef a₁ a₂) (absSchemeDef_6 b₁ b₂) (absSchemeDef_6 f₁ f₂) hsq
  have CoreArithmeticNs3744 : coprod.map a₁ a₂ ≫ (schemeDef_72 X₁ X₂).hom
      = (schemeDef_72 P₁ P₂).hom ≫ Limits.Sigma.map (absSchemeDef a₁ a₂) := by
    simp only [schemes_curves_eq_of_scheme_lem_178]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, schemes_curves_eq_of_scheme_lem_1104]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, schemes_curves_eq_of_scheme_lem_1120]
  have E2 : (schemeDef_72 X₁ X₂).hom ≫ Limits.Sigma.desc (absSchemeDef_6 f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [schemes_curves_eq_of_scheme_lem_178]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, schemes_curves_eq_of_scheme_lem_76, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, schemes_curves_eq_of_scheme_lem_58, coprod.inr_desc]
  have PolynomialRingsNs606 : (schemeDef_72 P₁ P₂).hom ≫ Limits.Sigma.desc (absSchemeDef_6 b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [schemes_curves_eq_of_scheme_lem_178]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, schemes_curves_eq_of_scheme_lem_76, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, schemes_curves_eq_of_scheme_lem_58, coprod.inr_desc]
  exact schemes_curves_prop_of_scheme_lem_534 key (schemeDef_72 P₁ P₂) (schemeDef_72 X₁ X₂) CoreArithmeticNs3744 E2 PolynomialRingsNs606

theorem schemes_curves_prop_of_scheme_lem_182 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (schemes_curves_prop_of_scheme_lem_32 a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem schemes_curves_prop_of_scheme_lem_140 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have h_eq_zero_hyp_48 : IsInitial s.pt := schemeDef_100 (h s.pt s.fst s.snd s.condition)
  refine ⟨h_eq_zero_hyp_48.to _, h_eq_zero_hyp_48.hom_ext _ _, h_eq_zero_hyp_48.hom_ext _ _, ?_⟩
  intro m _ _
  exact h_eq_zero_hyp_48.hom_ext _ _

theorem schemes_curves_prop_of_scheme_lem_546 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have h_step_hyp_45312 : IsPullback (initial.to F) (initial.to Y') r u :=
    schemes_curves_prop_of_scheme_lem_140 r u hF
  have key := schemes_curves_prop_of_scheme_lem_32 a (initial.to F) b (initial.to Y') q r u hsq h_step_hyp_45312
  have CoreArithmeticNs3744 : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (schemeSchemeDef_58 P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, scheme_eq_lem_352, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have PolynomialRingsNs606 : (schemeSchemeDef_58 P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [scheme_eq_lem_352, coprod.inl_desc]
  exact schemes_curves_prop_of_scheme_lem_534 key (schemeSchemeDef_58 P) (Iso.refl (X ⨿ F)) CoreArithmeticNs3744 E2 PolynomialRingsNs606

theorem schemes_curves_prop_of_scheme_lem_522 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have h_step_hyp_45312 : IsPullback (initial.to F) (initial.to Y') r u :=
    schemes_curves_prop_of_scheme_lem_140 r u hF
  have key := schemes_curves_prop_of_scheme_lem_32 (initial.to F) a (initial.to Y') b r q u h_step_hyp_45312 hsq
  have CoreArithmeticNs3744 : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (schemeSchemeDef_30 P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, scheme_eq_lem_60, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have PolynomialRingsNs606 : (schemeSchemeDef_30 P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [scheme_eq_lem_60, coprod.inr_desc]
  exact schemes_curves_prop_of_scheme_lem_534 key (schemeSchemeDef_30 P) (Iso.refl (F ⨿ X)) CoreArithmeticNs3744 E2 PolynomialRingsNs606

end SchemesCurvesNs936
