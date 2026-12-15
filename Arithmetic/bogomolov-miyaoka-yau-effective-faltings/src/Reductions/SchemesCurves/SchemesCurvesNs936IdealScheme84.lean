import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.AlgebraicGeometryBijScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart25
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def idealSchemeDef_84 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    ((D.comap π).subscheme).Opens :=
  (D.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl

theorem supp_eq_of_ideal_scheme_lem_42 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    ((idealSchemeDef_84 π Z D : ((D.comap π).subscheme).Opens) :
        Set ((D.comap π).subscheme)) =
      ⇑(D.comap π).subschemeι.base ⁻¹' ((Z.comap π).support.compl : Set X₁) := rfl

def schemeIdealSchemeDef_16 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (idealSchemeDef_84 π Z D).toScheme ⟶ X₁ :=
  Scheme.Opens.ι (idealSchemeDef_84 π Z D) ≫ (D.comap π).subschemeι

theorem scheme_eq_of_ideal_lem_6 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    schemeIdealSchemeDef_16 π Z D =
      Scheme.Opens.ι (idealSchemeDef_84 π Z D) ≫ (D.comap π).subschemeι := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_1146 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    schemeIdealSchemeDef_4 π Z D = schemeIdealSchemeDef_16 π Z D := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_648 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    idealIdealSchemeDef_4 π Z D = (schemeIdealSchemeDef_16 π Z D).ker := rfl

private theorem scheme_eq_lem_230 {W Z : Scheme.{u}} (g : W ⟶ Z) [QuasiCompact g]
    (U : Z.affineOpens) :
    (Scheme.Hom.ker g).ideal U = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_816 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g) = ⇑g '' Set.range ⇑f := by
  ext x
  simp [Set.range_comp]

private theorem schemes_curves_le_of_scheme_lem_38 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h; exact Scheme.Hom.le_ker_comp e g

theorem schemes_curves_eq_of_scheme_lem_814 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    [IsIso e] (h : e ≫ g = f) : f.ker = g.ker := by
  subst h; exact Scheme.Hom.ker_comp_of_isIso e g

private theorem scheme_eq_lem_28 {X : Scheme.{u}} (U O : X.Opens) (h : O ≤ U) :
    Scheme.Opens.ι U ''ᵁ (Scheme.Opens.ι U ⁻¹ᵁ O) = O := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨y, hy, rfl⟩
    exact hy
  · intro x hx
    exact ⟨⟨x, h hx⟩, hx, rfl⟩

theorem scheme_dvd_lem {W T : Scheme.{u}} (m : W ⟶ T) [QuasiCompact m]
    (V : T.Opens) :
    (Scheme.Hom.ker m).comap (Scheme.Opens.ι V) = Scheme.Hom.ker (m ∣_ V) := by
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have h_step_hyp_42234 : IsAffineOpen (Scheme.Opens.ι V ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι V)
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := hpre.ge
  have h_eq_hyp_7118 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have h_le_hyp_10380 : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le V P.1
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => h_le_hyp_10380 hx
  have h_step_hyp_6472 : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [h_eq_hyp_7118]
    exact scheme_eq_lem_28 (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := IsOpenImmersion.bij_scheme_prop_lem (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (IsOpenImmersion.bij_scheme_prop_lem (Scheme.Opens.ι (m ⁻¹ᵁ V))
    (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le h_step_hyp_6472).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl h_eq_hyp_7118.le]
    exact Scheme.Hom.schemes_curves_eq_of_scheme_lem_354 (morphismRestrict_ι m V) ..
  have h_step_hyp_18010 : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 _ (Scheme.Opens.ι V)
      ⟨Scheme.Opens.ι V ''ᵁ P.1, h_step_hyp_42234⟩ P e,
    scheme_eq_lem_230 m ⟨Scheme.Opens.ι V ''ᵁ P.1, h_step_hyp_42234⟩, scheme_eq_lem_230 (m ∣_ V) P]
  dsimp only
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, h_step_hyp_18010 x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← h_step_hyp_18010 x, hy, map_zero]

theorem scheme_eq_lem_146 {W T S : Scheme.{u}} (m : W ⟶ T) [QuasiCompact m]
    (V : T.Opens) (n : S ⟶ V.toScheme) (e : S ⟶ (m ⁻¹ᵁ V).toScheme) [IsIso e]
    (h : e ≫ (m ∣_ V) = n) :
    (Scheme.Hom.ker m).comap (Scheme.Opens.ι V) = Scheme.Hom.ker n := by
  rw [scheme_dvd_lem m V, schemes_curves_eq_of_scheme_lem_814 n (m ∣_ V) e h]

theorem supp_eq_of_ideal_scheme_lem_36 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] :
    ((idealIdealSchemeDef_4 π Z D).support : Set X₁) =
      closure (⇑π.base ⁻¹' ((D.support : Set X) \ (Z.support : Set X))) := by
  have h1 : (((Z.comap π).support.compl : X₁.Opens) : Set X₁) =
      (⇑π.base ⁻¹' (Z.support : Set X))ᶜ := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((D.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (D.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [schemes_curves_eq_of_ideal_scheme_lem_648, Scheme.Hom.support_ker]
  congr 1
  rw [scheme_eq_of_ideal_lem_6, schemes_curves_eq_of_scheme_lem_816, Scheme.Opens.range_ι,
    supp_eq_of_ideal_scheme_lem_42, Set.image_preimage_eq_inter_range,
    Scheme.IdealSheafData.range_subschemeι, h1, h2]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
  tauto

theorem supp_eq_of_ideal_scheme_lem_46 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) :
    Set.range ⇑(schemeIdealSchemeDef_4 f Z J).base =
      ⇑f.base ⁻¹' ((J.support : Set X) \ (Z.support : Set X)) := by
  have h1 : (((Z.comap f).support.compl : X₁.Opens) : Set X₁) =
      (⇑f.base ⁻¹' (Z.support : Set X))ᶜ := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((J.comap f).support : Closeds X₁) : Set X₁) =
      ⇑f.base ⁻¹' (J.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcoe : ((idealSchemeDef_30 f Z J : ((J.comap f).subscheme).Opens) :
        Set ((J.comap f).subscheme))
      = ⇑(J.comap f).subschemeι.base ⁻¹' ((Z.comap f).support.compl : Set X₁) := rfl
  rw [schemes_curves_eq_of_ideal_scheme_lem_1100, schemes_curves_eq_of_scheme_lem_816, Scheme.Opens.range_ι, hcoe,
    Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι, h1, h2]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
  tauto

theorem supp_subset_of_ideal_scheme_lem_32 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) :
    Set.range ⇑(schemeIdealSchemeDef_4 f Z J).base ⊆ (((Z.comap f).support : Set X₁))ᶜ := by
  have h2 : (((Z.comap f).support : Closeds X₁) : Set X₁) =
      ⇑f.base ⁻¹' (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [supp_eq_of_ideal_scheme_lem_46, h2]
  intro x hx
  exact hx.2

theorem supp_subset_of_ideal_scheme_lem_16 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 f Z J)] :
    ((idealIdealSchemeDef_4 f Z J).support : Set X₁) ⊆
      closure (Set.range ⇑(schemeIdealSchemeDef_4 f Z J).base) := by
  rw [supp_eq_of_ideal_scheme_lem_46]
  exact (supp_eq_of_ideal_scheme_lem_36 f Z J).le

theorem supp_eq_of_ideal_scheme_lem_6 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] :
    ((idealIdealSchemeDef_4 π Z D).support : Set X₁) =
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) := by
  have h1 : (((Z.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((D.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (D.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [supp_eq_of_ideal_scheme_lem_36 π Z D, h1, h2, Set.preimage_sdiff]

theorem supp_subset_of_ideal_scheme_lem_24 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] :
    ((idealIdealSchemeDef_4 π Z D).support : Set X₁) ⊆
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) :=
  (supp_eq_of_ideal_scheme_lem_6 π Z D).le

theorem supp_subset_of_ideal_scheme_lem_42 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] :
    Set.range ⇑(idealIdealSchemeDef_4 π Z D).subschemeι.base ⊆
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact supp_subset_of_ideal_scheme_lem_24 π Z D

theorem schemes_curves_le_of_ideal_scheme_lem_156 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    D.comap π ≤ idealIdealSchemeDef_4 π Z D := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_648, scheme_eq_of_ideal_lem_6]
  calc D.comap π = (D.comap π).subschemeι.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

theorem ideal_eq_of_scheme_lem_102 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    idealIdealSchemeDef_4 f Z (⊤ : X.IdealSheafData) = ⊤ := by
  have h := schemes_curves_le_of_ideal_scheme_lem_156 f Z ⊤
  rw [Scheme.IdealSheafData.comap_top] at h
  exact le_antisymm le_top h

theorem schemes_curves_eq_of_ideal_scheme_lem_318 {A B : Scheme.{u}} (K : A.IdealSheafData) (f : A ⟶ B)
    [IsOpenImmersion f] [QuasiCompact K.subschemeι] [QuasiCompact (K.subschemeι ≫ f)] :
    (K.subschemeι ≫ f).ker.comap f = K := by
  rw [schemes_curves_eq_of_scheme_lem_478, Scheme.IdealSheafData.ker_subschemeι]

private theorem scheme_dvd_of_ideal_lem_8 {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    (K.subschemeι ∣_ V).ker = K.comap (Scheme.Opens.ι V) := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  show (K.subschemeι ∣_ V).ker = (Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι).ker
  rw [← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem scheme_dvd_of_ideal_lem_6 {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    ∃ e : (K.subschemeι ⁻¹ᵁ V).toScheme ⟶ (K.comap (Scheme.Opens.ι V)).subscheme,
      IsIso e ∧ e ≫ (K.comap (Scheme.Opens.ι V)).subschemeι = K.subschemeι ∣_ V := by
  have hk : (K.subschemeι ∣_ V).ker = (K.comap (Scheme.Opens.ι V)).subschemeι.ker := by
    rw [scheme_dvd_of_ideal_lem_8, Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨IsClosedImmersion.lift (K.comap (Scheme.Opens.ι V)).subschemeι
      (K.subschemeι ∣_ V) (le_of_eq hk.symm), ?_, IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (K.subschemeι ∣_ V)
    (K.comap (Scheme.Opens.ι V)).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) hk

theorem scheme_eq_of_ideal_lem_26 {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    (Scheme.Opens.ι (K.subschemeι ⁻¹ᵁ V) ≫ K.subschemeι).ker =
      ((K.comap (Scheme.Opens.ι V)).subschemeι ≫ Scheme.Opens.ι V).ker := by
  obtain ⟨e, he, hfac⟩ := scheme_dvd_of_ideal_lem_6 K V
  have := he
  rw [← morphismRestrict_ι K.subschemeι V, ← hfac, Category.assoc]
  exact Scheme.Hom.ker_comp_of_isIso e _

theorem schemes_curves_prop_of_ideal_scheme_lem_354 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (h : SchemesCurvesNs742 π Z) [IsReduced D.subscheme]
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] :
    IsReduced (idealIdealSchemeDef_4 π Z D).subscheme := by
  have h1 := h.core_arithmetic_prop_of_inj_lem Z.support.compl
  rw [supp_scheme_eq_of_ideal_lem Z] at h1
  have : IsIso (π ∣_ Z.support.compl) := h1.schemes_curves_prop_of_ideal_scheme_lem_276
  have hsupp : (Z.comap π).support.compl = π ⁻¹ᵁ Z.support.compl := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcc : (D.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  obtain ⟨e₁, he₁, -⟩ := scheme_dvd_of_ideal_lem_6 (D.comap π) (π ⁻¹ᵁ Z.support.compl)
  obtain ⟨e₂, he₂, -⟩ :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_348 (π ∣_ Z.support.compl)
      (D.comap (Scheme.Opens.ι Z.support.compl))
  obtain ⟨e₃, h_le_hyp_8948, -⟩ := scheme_dvd_of_ideal_lem_6 D Z.support.compl
  have := he₁
  have := he₂
  have := h_le_hyp_8948
  have : IsReduced (D.subschemeι ⁻¹ᵁ Z.support.compl).toScheme :=
    isReduced_of_isOpenImmersion (Scheme.Opens.ι (D.subschemeι ⁻¹ᵁ Z.support.compl))
  have : IsReduced (D.comap (Scheme.Opens.ι Z.support.compl)).subscheme :=
    isReduced_of_isOpenImmersion (inv e₃)
  have : IsReduced
      ((D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl)).subscheme :=
    isReduced_of_isOpenImmersion e₂
  have : IsReduced ((D.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))).subscheme := by
    rw [hcc]; infer_instance
  have : IsReduced (idealSchemeDef_84 π Z D).toScheme := by
    have hrw : idealSchemeDef_84 π Z D
        = (D.comap π).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl) := by
      show (D.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl
          = (D.comap π).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)
      rw [hsupp]
    rw [hrw]
    exact isReduced_of_isOpenImmersion e₁
  rw [schemes_curves_eq_of_ideal_scheme_lem_648]
  exact scheme_prop_lem _

theorem supp_scheme_dvd_of_ideal_lem_4 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (W D₁ : X.IdealSheafData) :
    idealIdealSchemeDef_4 f W D₁ =
      (((D₁.comap (Scheme.Opens.ι W.support.compl)).comap
            (f ∣_ W.support.compl)).subschemeι ≫
          Scheme.Opens.ι (f ⁻¹ᵁ W.support.compl)).ker := by
  have hUV : (W.comap f).support.compl = f ⁻¹ᵁ W.support.compl := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcomap : (D₁.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W.support.compl))
      = (D₁.comap (Scheme.Opens.ι W.support.compl)).comap (f ∣_ W.support.compl) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  rw [schemes_curves_eq_of_ideal_scheme_lem_648, scheme_eq_of_ideal_lem_6]
  show (Scheme.Opens.ι ((D₁.comap f).subschemeι ⁻¹ᵁ (W.comap f).support.compl) ≫
      (D₁.comap f).subschemeι).ker = _
  rw [hUV, scheme_eq_of_ideal_lem_26, hcomap]

theorem schemes_curves_eq_of_ideal_supp_lem_10 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (W D₁ D₂ : X.IdealSheafData)
    (h : D₁.comap (Scheme.Opens.ι W.support.compl) =
      D₂.comap (Scheme.Opens.ι W.support.compl)) :
    idealIdealSchemeDef_4 f W D₁ = idealIdealSchemeDef_4 f W D₂ := by
  rw [supp_scheme_dvd_of_ideal_lem_4 f W D₁, supp_scheme_dvd_of_ideal_lem_4 f W D₂, h]

theorem schemes_curves_prop_of_ideal_scheme_lem_88 {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X) (e : A ⟶ B)
    [IsIso e] (hfac : e ≫ g = f) (I : X.IdealSheafData) (hg : SchemesCurvesNs742 g I) :
    SchemesCurvesNs742 f I := by
  obtain ⟨h_step_hyp_53988, huniv⟩ := hg
  have h1 : I.comap f = (I.comap g).comap e := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact h_step_hyp_53988.schemes_curves_prop_of_ideal_scheme_lem_424 e
  · intro Y q hq
    obtain ⟨t, ht, huniq⟩ := huniv Y q hq
    have ht' : t ≫ g = q := ht
    refine ⟨t ≫ inv e, ?_, ?_⟩
    · show (t ≫ inv e) ≫ f = q
      rw [← hfac, Category.assoc, IsIso.inv_hom_id_assoc]
      exact ht'
    · intro y hy
      have hy' : y ≫ f = q := hy
      have h_step_hyp_28484 : y ≫ e = t := by
        refine huniq _ ?_
        show (y ≫ e) ≫ g = q
        rw [Category.assoc, hfac]
        exact hy'
      rw [← h_step_hyp_28484, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem scheme_prop_of_ideal_lem_4 {X X' : Scheme.{u}} {π : X' ⟶ X} {Z : X.IdealSheafData}
    (h : SchemesCurvesNs742 π Z) (U : X.Opens) :
    SchemesCurvesNs742 (Limits.pullback.snd π (Scheme.Opens.ι U)) (Z.comap (Scheme.Opens.ι U)) := by
  have hp := (isPullback_morphismRestrict π U).flip
  have hsnd : hp.isoPullback.hom ≫ Limits.pullback.snd π (Scheme.Opens.ι U) = π ∣_ U :=
    hp.isoPullback_hom_snd
  have hfac : inv hp.isoPullback.hom ≫ (π ∣_ U) = Limits.pullback.snd π (Scheme.Opens.ι U) := by
    rw [IsIso.inv_comp_eq]
    exact hsnd.symm
  exact schemes_curves_prop_of_ideal_scheme_lem_88 _ (π ∣_ U) (inv hp.isoPullback.hom) hfac _ (h.core_arithmetic_prop_of_inj_lem U)

private theorem compact_prop_lem {α : Type u} [TopologicalSpace α] (s : Set α)
    [NoetherianSpace s] (t : Set α) (ht : t ⊆ s) : IsCompact t := by
  have h1 : IsCompact ((Subtype.val : s → α) ⁻¹' t) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have h3 : (Subtype.val : s → α) '' ((Subtype.val : s → α) ⁻¹' t) = t := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      exact ⟨⟨x, ht hx⟩, hx, rfl⟩
  rwa [h3] at h2

private theorem compact_prop_of_scheme_lem {B : Scheme.{u}} [IsLocallyNoetherian B]
    {U : Set B} (hc : IsCompact U) {T : Set B} (hT : T ⊆ U) : IsCompact T := by
  have hcov : U ⊆ ⋃ W : B.affineOpens, (W.1 : Set B) := by
    intro x _
    have hx : x ∈ (⊤ : B.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top B] at hx
    obtain ⟨W, hW⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨W, hW⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun W : B.affineOpens => (W.1 : Set B)) (fun W => W.1.isOpen) hcov
  have h_step_hyp_61742 : T = ⋃ W ∈ (s : Set B.affineOpens), (T ∩ (W.1 : Set B)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨W, hWs, hxW⟩ := Set.mem_iUnion₂.mp (hs (hT hx))
      exact Set.mem_biUnion (show W ∈ (s : Set B.affineOpens) from hWs) ⟨hx, hxW⟩
    · intro x hx
      obtain ⟨W, -, hx'⟩ := Set.mem_iUnion₂.mp hx
      exact hx'.1
  rw [h_step_hyp_61742]
  refine (Finset.finite_toSet s).isCompact_biUnion ?_
  intro W _
  have : IsNoetherianRing (B.presheaf.obj (Opposite.op (W.1 : B.Opens))) :=
    IsLocallyNoetherian.component_noetherian W
  have : NoetherianSpace (W.1 : Set B) := noetherianSpace_of_isAffineOpen W.1 W.2
  exact compact_prop_lem (W.1 : Set B) (T ∩ (W.1 : Set B)) Set.inter_subset_right

private theorem schemes_curves_prop_of_scheme_lem_542 {A B : Scheme.{u}} [IsLocallyNoetherian B]
    (f : A ⟶ B) (hf : Topology.IsInducing ⇑f.base) : QuasiCompact f := by
  refine ⟨fun U _ hU' => ?_⟩
  refine hf.isCompact_iff.mpr ?_
  exact compact_prop_of_scheme_lem hU' (Set.image_preimage_subset _ _)

theorem schemes_curves_le_of_ideal_scheme_lem_130 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    {D D' : X.IdealSheafData} (h : D ≤ D') :
    idealIdealSchemeDef_4 π Z D ≤ idealIdealSchemeDef_4 π Z D' := by
  have hcomap : D.comap π ≤ D'.comap π := Scheme.IdealSheafData.comap_mono π h
  have det_exists_lem_30 : (D.comap π).subschemeι.ker ≤ (D'.comap π).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact hcomap
  obtain ⟨j, hfac⟩ : ∃ j : (D'.comap π).subscheme ⟶ (D.comap π).subscheme,
      j ≫ (D.comap π).subschemeι = (D'.comap π).subschemeι :=
    ⟨IsClosedImmersion.lift (D.comap π).subschemeι (D'.comap π).subschemeι det_exists_lem_30,
      IsClosedImmersion.lift_fac _ _ _⟩
  have hle : idealSchemeDef_84 π Z D' ≤ j ⁻¹ᵁ idealSchemeDef_84 π Z D := by
    refine le_of_eq ?_
    show (D'.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl
        = (j ≫ (D.comap π).subschemeι) ⁻¹ᵁ (Z.comap π).support.compl
    rw [hfac]
  rw [schemes_curves_eq_of_ideal_scheme_lem_648 π Z D, schemes_curves_eq_of_ideal_scheme_lem_648 π Z D']
  refine schemes_curves_le_of_scheme_lem_38 (schemeIdealSchemeDef_16 π Z D') (schemeIdealSchemeDef_16 π Z D)
    (j.resLE (idealSchemeDef_84 π Z D) (idealSchemeDef_84 π Z D') hle) ?_
  rw [scheme_eq_of_ideal_lem_6 π Z D, scheme_eq_of_ideal_lem_6 π Z D', ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, hfac]

theorem schemes_curves_prop_of_ideal_scheme_lem_256 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [IsLocallyNoetherian X₁] :
    QuasiCompact (schemeIdealSchemeDef_16 π Z D) := by
  refine schemes_curves_prop_of_scheme_lem_542 _ ?_
  have h1 : Topology.IsInducing ⇑(Scheme.Opens.ι (idealSchemeDef_84 π Z D)).base :=
    (Scheme.Opens.ι (idealSchemeDef_84 π Z D)).isEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑(D.comap π).subschemeι.base :=
    (D.comap π).subschemeι.isEmbedding.toIsInducing
  have heq : ⇑(schemeIdealSchemeDef_16 π Z D).base
      = ⇑(D.comap π).subschemeι.base ∘
        ⇑(Scheme.Opens.ι (idealSchemeDef_84 π Z D)).base := rfl
  rw [heq]
  exact h2.comp h1

instance h_step_hyp_41804 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [IsLocallyNoetherian X₁] :
    QuasiCompact (schemeIdealSchemeDef_16 π Z D) :=
  schemes_curves_prop_of_ideal_scheme_lem_256 π Z D

end SchemesCurvesNs936
