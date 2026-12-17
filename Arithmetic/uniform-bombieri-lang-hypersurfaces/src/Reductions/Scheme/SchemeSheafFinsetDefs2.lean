import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafMvpoly2
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

universe u

structure AuxNs2135 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  fld_2425 : domain ≤ π ⁻¹ᵁ U
  aux_sym_7565 : AuxNs4495 (π ≫ p) domain m
  comm : aux_sym_7565.map ≫ schemeFinsetDef_3 k m S s = π.resLE U domain fld_2425 ≫ c.map

private theorem le_of_scheme_lem_50 {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (h_step_33867 : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have h_step_27260 : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
    rintro x ⟨y, rfl⟩
    have h1 : V.ι.base ((q ⁻¹ᵁ W).ι.base y) ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).toScheme ≅
      (q ⁻¹ᵁ W).toScheme,
      e.hom ≫ ((q ⁻¹ᵁ W).ι ≫ V.ι) = (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι :=
    ⟨IsOpenImmersion.isoOfRangeEq (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι
        ((q ⁻¹ᵁ W).ι ≫ V.ι) (Scheme.Opens.range_ι _),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), h_step_27260, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem mem_of_scheme_sheaf_lem_43 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    ∃ F : ∀ s : Fin m, s ∈ S → AuxNs2135 π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).aux_sym_7565.map
            (π.resLE U (F s hs).domain (F s hs).fld_2425)
            (schemeFinsetDef_3 k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.fld_2378
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (schemeSheafIdealDef k m S).comap c.map := by
    rw [← comap_eq_of_scheme_sheaf_lem_196, aux_sym_5944, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  have hres : AuxNs5124 (π ∣_ U) ((schemeSheafIdealDef k m S).comap c.map) := by
    have h1 := hπ.aux_decl_105 U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (of_finset_lem_140 k m S).eq_of_scheme_sheaf_lem_219 c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : AuxNs2135 π c S s,
      IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, h_step_41883, hmem⟩ :=
      le_of_scheme_lem_50 (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).ι.base
        = Set.range (schemeFinsetDef_2 k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs))
    obtain ⟨h_step_35953, h_step_39866⟩ : ∃ e : (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).toScheme ≅
        schemeDef_157 k m,
        e.hom ≫ schemeFinsetDef_3 k m S s =
          (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).ι ≫ finsetDef_437 k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).ι
          (schemeFinsetDef_2 k m S s hs) hrange ≪≫ schemeDef_151 k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).ι
        (schemeFinsetDef_2 k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← of_finset_lem_231,
        ← Category.assoc, hfac]
    have h_step_44084 : h_step_35953.inv ≫ (Scheme.Hom.opensRange (schemeFinsetDef_2 k m S s hs)).ι ≫
        finsetDef_437 k m S = schemeFinsetDef_3 k m S s := by
      rw [← h_step_39866, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, h_step_41883]
    have hsq : IsPullback (g ≫ h_step_35953.hom) (π.resLE U dom hle) (schemeFinsetDef_3 k m S s) c.map := by
      have h1 : IsPullback (g ≫ h_step_35953.hom) (𝟙 _) h_step_35953.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, h_step_44084] at h2
    have h_step_26414 : AlgebraicGeometry.Etale (g ≫ h_step_35953.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.fld_2378
    refine ⟨⟨dom, hle, ⟨g ≫ h_step_35953.hom, ?_, h_step_26414⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ h_step_35953.hom) ≫ schemeDef_107 k m
        = (g ≫ h_step_35953.hom) ≫ schemeFinsetDef_3 k m S s ≫ schemeDef_107 k m := by
          rw [eq_of_finset_lem_298]
      _ = ((g ≫ h_step_35953.hom) ≫ schemeFinsetDef_3 k m S s) ≫ schemeDef_107 k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ schemeDef_107 k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ schemeDef_107 k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.fld_2632]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F aux_sym_2568 aux_sym_4641 using key
  refine ⟨F, aux_sym_2568, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (schemeFinsetDef_2 k m S i.1 i.2)) := by
    rw [scheme_i_sup_eq_of_finset_lem k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, aux_sym_4641 i.1 i.2 y hi⟩

def schemeSheafFinsetDef_5 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (s : Fin m) (hs : s ∈ S) : AuxNs2135 π c S s :=
  (mem_of_scheme_sheaf_lem_43 π c S Z hπ aux_sym_5944).choose s hs

theorem of_scheme_sheaf_lem_167 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.map
      (π.resLE U (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain
        (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).fld_2425)
      (schemeFinsetDef_3 k m S s) c.map :=
  (mem_of_scheme_sheaf_lem_43 π c S Z hπ aux_sym_5944).choose_spec.1 s hs

theorem mem_of_scheme_sheaf_lem_11 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain :=
  (mem_of_scheme_sheaf_lem_43 π c S Z hπ aux_sym_5944).choose_spec.2 x hx

theorem AuxNs2135.of_scheme_finset_lem_3 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : AuxNs2135 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (schemeDef_157 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (schemeMvpolyDef_2 k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem AuxNs2135.scheme_of_finset_lem_5 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : AuxNs2135 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (schemeFinsetDef_3 k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.aux_sym_7565.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.fld_2425)) := by
  have : IsAffine (schemeDef_157 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (schemeMvpolyDef_2 k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end AuxNs6572

end
