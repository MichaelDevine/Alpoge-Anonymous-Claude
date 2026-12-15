import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def cardDef_62 (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => cardDef_80 m {a} i ∈ S) Finset.univ

theorem schemes_curves_iff_of_card_lem_2 (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ cardDef_62 m S a ↔ cardDef_80 m {a} i ∈ S := by
  simp [cardDef_62]

theorem schemes_curves_mem_of_card_lem (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    {s : Fin m} (hs : s ∈ S) {i : Fin (m - ({a} : Finset (Fin m)).card)}
    (hi : cardDef_80 m {a} i = s) : i ∈ cardDef_62 m S a := by
  rw [schemes_curves_iff_of_card_lem_2, hi]
  exact hs

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem schemes_curves_eq_lem_2526 (B : SchemesCurvesNs294 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem hV).map ≫ schemesCurvesDef_616 k m S s =
      π.resLE U V (hV.trans B.prop_fld_1928) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.prop_fld_1928
      = π.resLE U V (hV.trans B.prop_fld_1928) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem, Category.assoc, B.comm, ← Category.assoc, key]

def SchemesCurvesNs294.submoduleSubmoduleDef (B : SchemesCurvesNs294 π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    SchemesCurvesNs294 π c S s where
  domain := V
  prop_fld_1928 := hV.trans B.prop_fld_1928
  artin_galois_eq_lem_7100 := B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem hV
  comm := schemes_curves_eq_lem_2526 B V hV

@[simp] theorem SchemesCurvesNs294.schemes_curves_eq_lem_3690 (B : SchemesCurvesNs294 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.submoduleSubmoduleDef V hV).domain = V := rfl

theorem SchemesCurvesNs294.schemes_curves_eq_lem_534 (B : SchemesCurvesNs294 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.submoduleSubmoduleDef V hV).artin_galois_eq_lem_7100 = B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem hV := rfl

theorem SchemesCurvesNs294.schemes_curves_le_lem_66 (B : SchemesCurvesNs294 π c S s) (x : X₁)
    (hx : x ∈ B.domain) :
    ∃ V : X₁.Opens, V ≤ B.domain ∧ IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens hx
  exact ⟨V, hVU, hV, hxV⟩

private theorem scheme_eq_lem_250 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl

private theorem ideal_scheme_eq_lem_22 {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : SchemesCurvesNs632 p' V n) (T : Finset (Fin n)) :
    (d.mvpolyPolyIdealDef_54 T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.artinGaloisDef_50 '' (T : Set (Fin n)))) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_418,
    ideal_scheme_eq_lem_48, Scheme.IdealSheafData.ideal_scheme_eq_lem_24, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem ideal_scheme_eq_lem_76 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← scheme_eq_lem_250 V]
  exact Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge

private theorem scheme_eq_lem_12 {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : SchemesCurvesNs632 p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.artinGaloisDef_50 j) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem schemes_curves_eq_of_scheme_lem_662 {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _

theorem schemes_curves_eq_of_ideal_lem_326 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a}) :
    idealSchemeIdealDef_4 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.cardIdealDef hU H {a} hH).mvpolyPolyIdealDef_54 (cardDef_62 m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := schemes_curves_prop_of_ideal_scheme_lem_30 H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.artinGaloisDef_50 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.ideal_eq_lem_158 hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have zmodDef_48 := congrArg (fun f => (CommRingCat.Hom.hom f) (c.artinGaloisDef_50 a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at zmodDef_48
    rw [Scheme.Hom.appLE_eq_app, zmodDef_48,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have h_mem_hyp_2074 : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.artinGaloisDef_50 '' (S : Set (Fin m))))
      = Ideal.span ((c.cardIdealDef hU H {a} hH).artinGaloisDef_50 ''
          ((cardDef_62 m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases h_ne_hyp_46 : j = a
      · subst h_ne_hyp_46
        rw [hφa]
        exact Ideal.zero_mem _
      · have h_step_hyp_48112 : j ∉ ({a} : Finset (Fin m)) := by simpa using h_ne_hyp_46
        obtain ⟨i, hi⟩ := card_eq_lem_482 m ({a} : Finset        (Fin m)) h_step_hyp_48112
        have h_mem_hyp_4128 : i ∈ cardDef_62 m S a :=
          schemes_curves_mem_of_card_lem m S a (Finset.mem_coe.mp               hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr  h_mem_hyp_4128, ?_⟩
        rw [c.schemes_curves_eq_of_ideal_card_lem hU H {a} hH i,                     hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.schemes_curves_eq_of_ideal_card_lem hU H {a} hH i]
      exact Ideal.subset_span ⟨c.artinGaloisDef_50 (cardDef_80 m {a} i),
        ⟨cardDef_80 m {a} i, Finset.mem_coe.mpr ((schemes_curves_iff_of_card_lem_2 m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have h_ideal_norm_ideal_le_hyp_10 : (idealSchemeIdealDef_4 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.cardIdealDef hU H {a} hH).mvpolyPolyIdealDef_54 (cardDef_62 m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, ideal_scheme_eq_lem_76 (Z.comap H.subschemeι) hW,
      ideal_scheme_eq_lem_22,
      Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.ideal_eq_lem_158 hU Z S IsConvexMeasureExistsPred82, Ideal.map_span, h_mem_hyp_2074]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective h_ideal_norm_ideal_le_hyp_10

private theorem schemes_curves_le_of_ideal_lem_122 (B : SchemesCurvesNs294 π c S s)
    (Z H : X.IdealSheafData)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    (idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((idealIdealSchemeDef_4 π Z H).subschemeι ≫ π).base y ∈ U := B.prop_fld_1928 hy
  rw [← hq] at h2
  exact h2

private theorem schemes_curves_prop_of_ideal_lem_220 (B : SchemesCurvesNs294 π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
        (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).map ≫
          schemesCurvesDef_378 k (m - ({a} : Finset (Fin m)).card) =
      ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
    (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).val_fld_5964
  rw [h, ← Category.assoc (idealIdealSchemeDef_4 π Z H).subschemeι π p, ← hq, Category.assoc]

private theorem schemes_curves_prop_of_ideal_card_lem_4 (B : SchemesCurvesNs294 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : cardDef_80 m {a} s' = s)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
        (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).map ≫
          schemesCurvesDef_616 k (m - ({a} : Finset (Fin m)).card) (cardDef_62 m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain)
          (schemes_curves_le_of_ideal_lem_122 B Z H q hq) ≫
        (c.cardIdealDef hU H {a} hH).map := by
  classical
  have hle := schemes_curves_le_of_ideal_lem_122 B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_2800,
      schemes_curves_prop_of_ideal_lem_220 B hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH q hq,
      (c.cardIdealDef hU H {a} hH).val_fld_5964]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
            (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((idealIdealSchemeDef_4 π Z H).subschemeι.appLE B.domain
                ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.artin_galois_eq_lem_7100.artinGaloisDef_50 (cardDef_80 m {a} j))) := by
      intro j
      rw [scheme_eq_lem_12, SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.cardIdealDef hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.artinGaloisDef_50 (cardDef_80 m {a} j))) := by
      intro j
      rw [scheme_eq_lem_12, SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem]
    have h_eq_hyp_322 : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.prop_fld_1928
          ≫ (idealIdealSchemeDef_4 π Z H).subschemeι.appLE B.domain
              ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (idealIdealSchemeDef_4 π Z H).subschemeι π U B.domain
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) B.prop_fld_1928 le_rfl]
      exact Scheme.Hom.schemes_curves_eq_of_scheme_lem_354 hq _ _ _ _
    have h_step_hyp_50366 : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((idealIdealSchemeDef_4 π Z H).subschemeι.appLE B.domain
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.prop_fld_1928).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) h_eq_hyp_322
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← scheme_eq_lem_250 (H.subschemeι ⁻¹ᵁ U),
        ← schemes_curves_eq_of_scheme_lem_662 (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← scheme_eq_lem_250
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.schemes_curves_eq_of_scheme_lem_354 hr _ _ _ _
    have h_eq_hyp_2502 : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have h_diff_on_diff_eventually_hyp : (cardDef_80 m {a} i₀ ∈ S ∧ cardDef_80 m {a} i₀ ≠ s)
        ↔ (i₀ ∈ cardDef_62 m S a ∧ i₀ ≠ s') := by
      rw [schemes_curves_iff_of_card_lem_2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((cardDef_80 m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [schemes_curves_ne_lem_12, hM i₀, h_eq_hyp_2502, h_step_hyp_50366,
      SchemesCurvesNs294.schemes_curves_ne_lem_62 B (cardDef_80 m {a} i₀)]
    by_cases hP : cardDef_80 m {a} i₀ ∈ S ∧ cardDef_80 m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (h_diff_on_diff_eventually_hyp.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (h_diff_on_diff_eventually_hyp.mpr hh))]
      exact hL i₀

def SchemesCurvesNs294.idealCardDef_2 (B : SchemesCurvesNs294 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : cardDef_80 m {a} s' = s)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    SchemesCurvesNs294 q (c.cardIdealDef hU H {a} hH) (cardDef_62 m S a) s' where
  domain := (idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain
  prop_fld_1928 := schemes_curves_le_of_ideal_lem_122 B Z H q hq
  artin_galois_eq_lem_7100 :=
    { map := (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
        (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).map
      val_fld_5964 :=
        schemes_curves_prop_of_ideal_lem_220 B hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH q hq
      val_fld_5402 := (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
        (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).val_fld_5402 }
  comm :=
    schemes_curves_prop_of_ideal_card_lem_4 B hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq

@[simp] theorem SchemesCurvesNs294.schemes_curves_prop_of_ideal_card_lem (B : SchemesCurvesNs294 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : cardDef_80 m {a} s' = s)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq).domain =
      (idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain := rfl

theorem SchemesCurvesNs294.schemes_curves_prop_of_ideal_card_lem_6 (B : SchemesCurvesNs294 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : cardDef_80 m {a} s' = s)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq).artin_galois_eq_lem_7100.map =
      (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a}
        (B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH)).map := rfl

theorem SchemesCurvesNs294.schemes_curves_eq_of_ideal_lem_74 (B : SchemesCurvesNs294 π c S s)
    (Z H : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {s}) :
    (idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain = ⊥ := by
  have htop : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain = ⊤ :=
    B.schemes_curves_eq_of_ideal_lem_218 Z H hs IsConvexMeasureExistsPred82 hH
  rw [eq_bot_iff]
  intro y hy
  have hxB : (idealIdealSchemeDef_4 π Z H).subschemeι.base y ∈ B.domain := hy
  have h_mem_hyp_1918 : (idealIdealSchemeDef_4 π Z H).subschemeι.base y ∈ (idealIdealSchemeDef_4 π Z H).support := by
    have hr : (idealIdealSchemeDef_4 π Z H).subschemeι.base y ∈
        Set.range (idealIdealSchemeDef_4 π Z H).subschemeι.base := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hr
  have h1 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((idealIdealSchemeDef_4 π Z H).comap B.domain.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h_mem_hyp_1918
  rw [← schemes_curves_eq_of_ideal_scheme_lem_962, htop, Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((⊥ : TopologicalSpace.Closeds ↥B.domain) : Set ↥B.domain) :=
    h1
  simp at h2

end SchemesCurvesNs936

end
