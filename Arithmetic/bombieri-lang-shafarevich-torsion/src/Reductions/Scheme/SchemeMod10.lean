import Mathlib
import Reductions.Scheme.SchemeMod2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AuxNs6572

private def schemeDef_97 (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def auxDef_4935 {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, schemeDef_97 X₁ X₂ i ⟶ schemeDef_97 Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def schemeDef_263 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, schemeDef_97 X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def schemeDef_234 (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ schemeDef_97 X₁ X₂ :=
  Limits.Sigma.ι (schemeDef_97 X₁ X₂) ⟨true⟩

private noncomputable def schemeDef_91 (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ schemeDef_97 X₁ X₂ :=
  Limits.Sigma.ι (schemeDef_97 X₁ X₂) ⟨false⟩

private theorem eq_of_scheme_lem_42 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    schemeDef_234 X₁ X₂ ≫ Limits.Sigma.desc (schemeDef_263 f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (schemeDef_263 f₁ f₂) ⟨true⟩

private theorem eq_of_scheme_lem_33 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    schemeDef_91 X₁ X₂ ≫ Limits.Sigma.desc (schemeDef_263 f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (schemeDef_263 f₁ f₂) ⟨false⟩

private theorem eq_of_scheme_lem_494 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    schemeDef_234 P₁ P₂ ≫ Limits.Sigma.map (auxDef_4935 a₁ a₂) = a₁ ≫ schemeDef_234 X₁ X₂ :=
  Limits.Sigma.ι_map (auxDef_4935 a₁ a₂) ⟨true⟩

private theorem eq_of_scheme_lem_503 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    schemeDef_91 P₁ P₂ ≫ Limits.Sigma.map (auxDef_4935 a₁ a₂) = a₂ ≫ schemeDef_91 X₁ X₂ :=
  Limits.Sigma.ι_map (auxDef_4935 a₁ a₂) ⟨false⟩

private theorem eq_of_scheme_lem_37 {X₁ X₂ Z : Scheme.{u}} (f g : (∐ schemeDef_97 X₁ X₂) ⟶ Z)
    (ht : schemeDef_234 X₁ X₂ ≫ f = schemeDef_234 X₁ X₂ ≫ g)
    (hf : schemeDef_91 X₁ X₂ ≫ f = schemeDef_91 X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def schemeDef_79 (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ schemeDef_97 X₁ X₂ where
  hom := coprod.desc (schemeDef_234 X₁ X₂) (schemeDef_91 X₁ X₂)
  inv := Limits.Sigma.desc (schemeDef_263 (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, eq_of_scheme_lem_42, Category.comp_id]
    · rw [coprod.inr_desc_assoc, eq_of_scheme_lem_33, Category.comp_id]
  inv_hom_id := by
    apply eq_of_scheme_lem_37
    · rw [← Category.assoc, eq_of_scheme_lem_42, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, eq_of_scheme_lem_33, coprod.inr_desc, Category.comp_id]

private theorem eq_of_scheme_lem_90 (X₁ X₂ : Scheme.{u}) :
    (schemeDef_79 X₁ X₂).hom = coprod.desc (schemeDef_234 X₁ X₂) (schemeDef_91 X₁ X₂) := rfl

private noncomputable def schemeDef_279 (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem scheme_eq_lem_99 (P : Scheme.{u}) :
    (schemeDef_279 P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def schemeDef_124 (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem scheme_eq_lem_10 (P : Scheme.{u}) :
    (schemeDef_124 P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def schemeDef_109 {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem of_scheme_lem_323 {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {h_step_45401 : P' ⟶ X'} {h_step_34040 : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (aux_sym_2418 : P' ≅ P) (aux_sym_4936 : X' ≅ X)
    (h1 : h_step_45401 ≫ aux_sym_4936.hom = aux_sym_2418.hom ≫ fst) (h2 : aux_sym_4936.hom ≫ f = f')
    (h3 : aux_sym_2418.hom ≫ snd = h_step_34040) : IsPullback h_step_45401 h_step_34040 f' g := by
  have aux_sym_1410 : CommSq aux_sym_4936.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback aux_sym_4936.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso aux_sym_1410
  have aux_sym_6716 := h.paste_horiz hX
  have aux_sym_10582 : CommSq aux_sym_2418.hom (aux_sym_2418.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback aux_sym_2418.hom (aux_sym_2418.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso aux_sym_10582
  have aux_sym_7381 := hP.paste_horiz aux_sym_6716
  have hfst : h_step_45401 = aux_sym_2418.hom ≫ fst ≫ aux_sym_4936.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using aux_sym_7381

theorem of_scheme_lem_19 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (auxDef_4935 a₁ a₂ i) (schemeDef_263 b₁ b₂ i) (schemeDef_263 f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := of_scheme_lem_97 u (schemeDef_97 X₁ X₂) (schemeDef_97 P₁ P₂)
      (auxDef_4935 a₁ a₂) (schemeDef_263 b₁ b₂) (schemeDef_263 f₁ f₂) hsq
  have aux_sym_10280 : coprod.map a₁ a₂ ≫ (schemeDef_79 X₁ X₂).hom
      = (schemeDef_79 P₁ P₂).hom ≫ Limits.Sigma.map (auxDef_4935 a₁ a₂) := by
    simp only [eq_of_scheme_lem_90]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, eq_of_scheme_lem_494]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, eq_of_scheme_lem_503]
  have E2 : (schemeDef_79 X₁ X₂).hom ≫ Limits.Sigma.desc (schemeDef_263 f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [eq_of_scheme_lem_90]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, eq_of_scheme_lem_42, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, eq_of_scheme_lem_33, coprod.inr_desc]
  have aux_sym_2639 : (schemeDef_79 P₁ P₂).hom ≫ Limits.Sigma.desc (schemeDef_263 b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [eq_of_scheme_lem_90]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, eq_of_scheme_lem_42, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, eq_of_scheme_lem_33, coprod.inr_desc]
  exact of_scheme_lem_323 key (schemeDef_79 P₁ P₂) (schemeDef_79 X₁ X₂) aux_sym_10280 E2 aux_sym_2639

theorem of_scheme_lem_113 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (of_scheme_lem_19 a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem of_scheme_lem_78 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have h_step_18679 : IsInitial s.pt := schemeDef_109 (h s.pt s.fst s.snd s.condition)
  refine ⟨h_step_18679.to _, h_step_18679.hom_ext _ _, h_step_18679.hom_ext _ _, ?_⟩
  intro m _ _
  exact h_step_18679.hom_ext _ _

theorem of_scheme_lem_331 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have h_step_40001 : IsPullback (initial.to F) (initial.to Y') r u :=
    of_scheme_lem_78 r u hF
  have key := of_scheme_lem_19 a (initial.to F) b (initial.to Y') q r u hsq h_step_40001
  have aux_sym_10280 : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (schemeDef_279 P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, scheme_eq_lem_99, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have aux_sym_2639 : (schemeDef_279 P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [scheme_eq_lem_99, coprod.inl_desc]
  exact of_scheme_lem_323 key (schemeDef_279 P) (Iso.refl (X ⨿ F)) aux_sym_10280 E2 aux_sym_2639

theorem of_scheme_lem_313 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have h_step_40001 : IsPullback (initial.to F) (initial.to Y') r u :=
    of_scheme_lem_78 r u hF
  have key := of_scheme_lem_19 (initial.to F) a (initial.to Y') b r q u h_step_40001 hsq
  have aux_sym_10280 : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (schemeDef_124 P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, scheme_eq_lem_10, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have aux_sym_2639 : (schemeDef_124 P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [scheme_eq_lem_10, coprod.inr_desc]
  exact of_scheme_lem_323 key (schemeDef_124 P) (Iso.refl (F ⨿ X)) aux_sym_10280 E2 aux_sym_2639

end AuxNs6572
