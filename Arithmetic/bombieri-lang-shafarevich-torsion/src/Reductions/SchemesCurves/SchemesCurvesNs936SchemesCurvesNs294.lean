import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

universe u

structure SchemesCurvesNs294 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  prop_fld_1928 : domain ≤ π ⁻¹ᵁ U
  artin_galois_eq_lem_7100 : SchemesCurvesNs632 (π ≫ p) domain m
  comm : artin_galois_eq_lem_7100.map ≫ schemesCurvesDef_616 k m S s = π.resLE U domain prop_fld_1928 ≫ c.map

private theorem scheme_exists_lem_14 {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (h_le_hyp_9514 : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have h_le_hyp_7622 : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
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
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), h_le_hyp_7622, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem schemes_curves_mem_of_ideal_scheme_lem_68 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    ∃ F : ∀ s : Fin m, s ∈ S → SchemesCurvesNs294 π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).artin_galois_eq_lem_7100.map
            (π.resLE U (F s hs).domain (F s hs).prop_fld_1928)
            (schemesCurvesDef_616 k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (idealDef_246 k m S).comap c.map := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962, IsConvexMeasureExistsPred82, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  have hres : SchemesCurvesNs742 (π ∣_ U) ((idealDef_246 k m S).comap c.map) := by
    have h1 := hπ.core_arithmetic_prop_of_inj_lem U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (schemes_curves_prop_lem_572 k m S).schemes_curves_eq_of_ideal_scheme_lem_642 c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : SchemesCurvesNs294 π c S s,
      IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, h_eq_hyp_7306, hmem⟩ :=
      scheme_exists_lem_14 (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).ι.base
        = Set.range (schemesCurvesDef_614 k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs))
    obtain ⟨h_step_hyp_40694, h_step_hyp_45142⟩ : ∃ e : (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).toScheme ≅
        schemeDef_144 k m,
        e.hom ≫ schemesCurvesDef_616 k m S s =
          (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).ι ≫ schemesCurvesDef_842 k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).ι
          (schemesCurvesDef_614 k m S s hs) hrange ≪≫ schemeDef_134 k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).ι
        (schemesCurvesDef_614 k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← schemes_curves_eq_lem_2480,
        ← Category.assoc, hfac]
    have h_step_hyp_49798 : h_step_hyp_40694.inv ≫ (Scheme.Hom.opensRange (schemesCurvesDef_614 k m S s hs)).ι ≫
        schemesCurvesDef_842 k m S = schemesCurvesDef_616 k m S s := by
      rw [← h_step_hyp_45142, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, h_eq_hyp_7306]
    have hsq : IsPullback (g ≫ h_step_hyp_40694.hom) (π.resLE U dom hle) (schemesCurvesDef_616 k m S s) c.map := by
      have h1 : IsPullback (g ≫ h_step_hyp_40694.hom) (𝟙 _) h_step_hyp_40694.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, h_step_hyp_49798] at h2
    have h_step_hyp_29918 : AlgebraicGeometry.Etale (g ≫ h_step_hyp_40694.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.val_fld_5402
    refine ⟨⟨dom, hle, ⟨g ≫ h_step_hyp_40694.hom, ?_, h_step_hyp_29918⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ h_step_hyp_40694.hom) ≫ schemesCurvesDef_378 k m
        = (g ≫ h_step_hyp_40694.hom) ≫ schemesCurvesDef_616 k m S s ≫ schemesCurvesDef_378 k m := by
          rw [schemes_curves_eq_lem_2800]
      _ = ((g ≫ h_step_hyp_40694.hom) ≫ schemesCurvesDef_616 k m S s) ≫ schemesCurvesDef_378 k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ schemesCurvesDef_378 k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ schemesCurvesDef_378 k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.val_fld_5964]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F val_fld_1424 val_fld_2760 using key
  refine ⟨F, val_fld_1424, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (schemesCurvesDef_614 k m S i.1 i.2)) := by
    rw [scheme_eq_lem_274 k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, val_fld_2760 i.1 i.2 y hi⟩

def idealSchemeDef_106 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (s : Fin m) (hs : s ∈ S) : SchemesCurvesNs294 π c S s :=
  (schemes_curves_mem_of_ideal_scheme_lem_68 π c S Z hπ IsConvexMeasureExistsPred82).choose s hs

theorem schemes_curves_prop_of_ideal_scheme_lem_334 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.map
      (π.resLE U (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain
        (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).prop_fld_1928)
      (schemesCurvesDef_616 k m S s) c.map :=
  (schemes_curves_mem_of_ideal_scheme_lem_68 π c S Z hπ IsConvexMeasureExistsPred82).choose_spec.1 s hs

theorem schemes_curves_exists_of_ideal_scheme_lem_2 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain :=
  (schemes_curves_mem_of_ideal_scheme_lem_68 π c S Z hπ IsConvexMeasureExistsPred82).choose_spec.2 x hx

theorem SchemesCurvesNs294.scheme_prop_lem_18 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : SchemesCurvesNs294 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (schemeDef_144 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (mvpolyPolyDef_316 k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem SchemesCurvesNs294.scheme_prop_lem_38 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : SchemesCurvesNs294 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (schemesCurvesDef_616 k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.artin_galois_eq_lem_7100.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.prop_fld_1928)) := by
  have : IsAffine (schemeDef_144 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (mvpolyPolyDef_316 k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end SchemesCurvesNs936

end
