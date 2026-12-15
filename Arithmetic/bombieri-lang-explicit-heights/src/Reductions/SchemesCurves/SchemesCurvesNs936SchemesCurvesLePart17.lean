import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_le_of_scheme_lem_38 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem schemes_curves_eq_of_ideal_scheme_lem_62 {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (h_step_hyp_61436 : SchemesCurvesNs714 (Z.comap π))
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    [QuasiCompact (schemeIdealSchemeDef_16 (f.hom ≫ π) Z D)] :
    (idealIdealSchemeDef_4 π Z D).comap f.hom = idealIdealSchemeDef_4 (f.hom ≫ π) Z D := by
  have h_step_hyp_38058 : idealIdealSchemeDef_4 (f.hom ≫ π) Z D
      = idealIdealSchemeDef_4 f.hom (Z.comap π) (D.comap π) :=
    schemes_curves_eq_of_ideal_scheme_lem_256 (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_348 f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ idealSchemeDef_84 π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : idealSchemeDef_84 f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ idealSchemeDef_84 π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have h_step_hyp_18948 : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h_step_hyp_36706 : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, h_step_hyp_18948]
  have h_step_hyp_46980 : idealSchemeDef_84 π Z D
      ≤ inv m₀ ⁻¹ᵁ idealSchemeDef_84 f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ idealSchemeDef_84 π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ idealSchemeDef_84 π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have h_step_hyp_42144 : (Scheme.Hom.resLE m₀ (idealSchemeDef_84 π Z D)
        (idealSchemeDef_84 f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (schemeIdealSchemeDef_16 π Z D ≫ inv f.hom)
      = schemeIdealSchemeDef_16 f.hom (Z.comap π) (D.comap π) := by
    rw [scheme_eq_of_ideal_lem_6 π Z D,
      scheme_eq_of_ideal_lem_6 f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, h_step_hyp_18948]
  have h_mem_hyp_894 : (Scheme.Hom.resLE (inv m₀)
        (idealSchemeDef_84 f.hom (Z.comap π) (D.comap π))
        (idealSchemeDef_84 π Z D) h_step_hyp_46980)
      ≫ schemeIdealSchemeDef_16 f.hom (Z.comap π) (D.comap π)
      = schemeIdealSchemeDef_16 π Z D ≫ inv f.hom := by
    rw [scheme_eq_of_ideal_lem_6 f.hom (Z.comap π) (D.comap π),
      scheme_eq_of_ideal_lem_6 π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, h_step_hyp_36706, Category.assoc]
  have hcomp : (schemeIdealSchemeDef_16 π Z D ≫ inv f.hom) ≫ f.hom
      = schemeIdealSchemeDef_16 π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (schemeIdealSchemeDef_16 π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((schemeIdealSchemeDef_16 π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := schemes_curves_eq_of_scheme_lem_478
    (schemeIdealSchemeDef_16 π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [h_step_hyp_38058, schemes_curves_eq_of_ideal_scheme_lem_648 π Z D, hL,
    schemes_curves_eq_of_ideal_scheme_lem_648 f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (schemes_curves_le_of_scheme_lem_38 _ _ _ h_step_hyp_42144) (schemes_curves_le_of_scheme_lem_38 _ _ _ h_mem_hyp_894)

theorem scheme_exists_of_ideal_closed_lem_2 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (det_exists_lem_30 : Scheme.Hom.ker ι₁ = idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ idealSchemeDef_38 π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have h_le_hyp_1824 : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h_mem_hyp_2636 : (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_le_hyp_1824) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_le_hyp_1824)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu h_le_hyp_1824.symm
  have hu₁ : IsClosedImmersion.lift (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (h_mem_hyp_2636.trans det_exists_lem_30.symm)) ≫
      (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_mem_hyp_2636.trans det_exists_lem_30.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (det_exists_lem_30.trans h_mem_hyp_2636.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_le_hyp_1824)),
    asIso (IsClosedImmersion.lift (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_mem_hyp_2636.trans det_exists_lem_30.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    schemes_curves_eq_of_ideal_scheme_lem_574 π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem schemes_curves_prop_of_ideal_closed_lem_24 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (det_exists_lem_30 : Scheme.Hom.ker ι₁ = idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (Scheme.Hom.ker ι :: E))
    (h_mem_hyp_2262 : Scheme.Hom.ker ι ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (idealIdealSchemeDef_4 π Z D).comap ι₁ =
      idealIdealSchemeDef_4 ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    scheme_exists_of_ideal_closed_lem_2 π Z ι ι₁ ρ hsq det_exists_lem_30
  have : IsLocallyNoetherian (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subscheme :=
    schemes_curves_prop_of_ideal_scheme_lem_434 _
  have hq := schemes_curves_prop_of_ideal_scheme_lem_378 π Z (Scheme.Hom.ker ι) hπ
  have h_card_le_hyp_212 : (e₁.hom ≫ idealSchemeDef_38 π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_574, ← Category.assoc, he₁, hsq]
  have h_eq_hyp_1326 := schemes_curves_eq_of_ideal_scheme_lem_464 p π Z (Scheme.Hom.ker ι) E h_step_hyp_59650 h_mem_hyp_2262 hπ D hD
  have h1 : (idealIdealSchemeDef_4 π Z D).comap ι₁
      = ((idealIdealSchemeDef_4 π Z D).comap
          (idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, h_eq_hyp_1326, schemes_curves_eq_of_ideal_scheme_lem_62
    (idealSchemeDef_38 π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine schemes_curves_eq_of_ideal_scheme_lem_256 _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_card_le_hyp_212]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_card_le_hyp_212]

theorem schemes_curves_eq_of_ideal_scheme_lem_190 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (idealIdealSchemeDef_24 π Z).comap ι₁ = idealIdealSchemeDef_24 ρ (Z.comap ι) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem schemes_curves_prop_of_ideal_closed_lem_18 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (det_exists_lem_30 : Scheme.Hom.ker ι₁ = idealIdealSchemeDef_4 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (Scheme.Hom.ker ι :: E))
    (h_mem_hyp_2262 : Scheme.Hom.ker ι ≤ Z) (hπ : SchemesCurvesNs742 π Z) :
    (List.map (idealIdealSchemeDef_4 π Z) E ++ [idealIdealSchemeDef_24 π Z]).map
        (fun A => A.comap ι₁) =
      List.map (idealIdealSchemeDef_4 ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [idealIdealSchemeDef_24 ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact schemes_curves_prop_of_ideal_closed_lem_24 p π Z ι ι₁ ρ hsq det_exists_lem_30 E h_step_hyp_59650 h_mem_hyp_2262 hπ D hD
  · rw [schemes_curves_eq_of_ideal_scheme_lem_190 π ι ι₁ ρ hsq Z]

end SchemesCurvesNs936

end
