import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem scheme_eq_of_ideal_lem_36 {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (val_fld_4140 : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [val_fld_4140, Category.id_comp]
  obtain ⟨e, h_eq_hyp_8572, h_step_hyp_38354⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have h_step_hyp_20320 : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, val_fld_4140, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, h_step_hyp_38354, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h_eq_hyp_8572, h_step_hyp_20320, Category.id_comp]
    · rw [Category.assoc, h_step_hyp_38354, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (schemes_curves_eq_of_scheme_lem_814 lam (Limits.pullback.fst j I.subschemeι) e h_eq_hyp_8572).symm

theorem scheme_eq_of_ideal_lem_12 {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem scheme_eq_of_ideal_closed_lem_12 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    scheme_eq_of_ideal_lem_36 j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem schemes_curves_eq_of_ideal_closed_lem_24 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [scheme_eq_of_ideal_lem_12 j (L.comap j),
    scheme_eq_of_ideal_closed_lem_12 j L hL (L.comap j) rfl]

theorem schemes_curves_eq_of_ideal_closed_lem_18 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [scheme_eq_of_ideal_lem_12 j K, scheme_eq_of_ideal_closed_lem_12 j L hL K hK]

theorem scheme_eq_of_ideal_lem_50 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    idealIdealSchemeDef_4 π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z))).subschemeι ≫
          Scheme.Opens.ι (idealSuppSchemeDef π Z)) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_1100, supp_eq_of_ideal_scheme_lem_14,
    ← supp_eq_of_ideal_scheme_lem_10]
  exact scheme_eq_of_ideal_lem_26 (D.comap π) (idealSuppSchemeDef π Z)

theorem scheme_eq_of_ideal_closed_lem_4 {A A' A₁ h_scheme_hyp_44 : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_scheme_hyp_44 ⟶ A') (j₁ : A₁ ⟶ h_scheme_hyp_44)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      idealSuppSchemeDef π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← scheme_eq_of_ideal_lem_12, schemes_curves_eq_of_ideal_closed_lem_22]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_scheme_hyp_44)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_scheme_hyp_44)ᶜ := rfl
  rw [h1, supp_eq_of_ideal_scheme_lem_24, h2, Set.preimage_compl]

private theorem scheme_eq_of_ideal_closed_lem_2 {A A' A₁ h_scheme_hyp_44 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_scheme_hyp_44 ⟶ A') (j₁ : A₁ ⟶ h_scheme_hyp_44) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : h_scheme_hyp_44.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (h_scheme_hyp_48 : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have h_step_hyp_55336 :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← scheme_eq_of_ideal_lem_12 j D, schemes_curves_eq_of_ideal_closed_lem_22 j D]
  have h_eq_hyp_5218 : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, h_eq_hyp_5218,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    scheme_eq_of_ideal_closed_lem_12 (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) h_scheme_hyp_48
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) h_step_hyp_55336.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem scheme_eq_of_ideal_closed_lem_6 {A A' A₁ h_scheme_hyp_44 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_scheme_hyp_44 ⟶ A') (j₁ : A₁ ⟶ h_scheme_hyp_44)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_scheme_hyp_44]
    (hsq : j₁ ≫ π' = π ≫ j)
    (det_exists_lem_30 : Scheme.Hom.ker j₁ =
      idealIdealSchemeDef_4 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((idealIdealSchemeDef_4 π Z D).subschemeι ≫ j₁) =
      idealIdealSchemeDef_4 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have h_prod_le_hyp_10 : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have h_eq_hyp_3798 : j₁ ⁻¹ᵁ idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = idealSuppSchemeDef π Z := scheme_eq_of_ideal_closed_lem_4 j Z π π' j₁ hsq
  have h_scheme_hyp_48 : Scheme.Hom.ker (j₁ ∣_ idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← scheme_dvd_lem j₁
        (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), det_exists_lem_30,
      scheme_eq_of_ideal_lem_38 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' h_prod_le_hyp_10)
  have h_step_hyp_60786 : Scheme.Hom.ker ((idealIdealSchemeDef_4 π Z D).subschemeι ≫ j₁)
      = (idealIdealSchemeDef_4 π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [h_step_hyp_60786, scheme_eq_of_ideal_lem_50 π Z D, ← h_eq_hyp_3798,
    scheme_eq_of_ideal_closed_lem_2 j D π π' j₁ hsq
      (idealSuppSchemeDef π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) h_scheme_hyp_48]
  exact (scheme_eq_of_ideal_lem_50 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem schemes_curves_eq_of_ideal_closed_lem_32 {A A' A₁ h_scheme_hyp_44 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_scheme_hyp_44 ⟶ A') (j₁ : A₁ ⟶ h_scheme_hyp_44)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_scheme_hyp_44]
    (hsq : j₁ ≫ π' = π ≫ j)
    (det_exists_lem_30 : Scheme.Hom.ker j₁ = idealIdealSchemeDef_4 π' (Z.map j) (Scheme.Hom.ker j)) :
    (idealIdealSchemeDef_4 π Z D).map j₁ = idealIdealSchemeDef_4 π' (Z.map j) (D.map j) := by
  have IsConvexMeasureExistsPred82 : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := scheme_eq_of_ideal_lem_12 j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := scheme_eq_of_ideal_lem_12 j D
  have hT : (idealIdealSchemeDef_4 π Z D).map j₁
      = Scheme.Hom.ker ((idealIdealSchemeDef_4 π Z D).subschemeι ≫ j₁) :=
    scheme_eq_of_ideal_lem_12 j₁ (idealIdealSchemeDef_4 π Z D)
  rw [hT, hD, IsConvexMeasureExistsPred82]
  exact scheme_eq_of_ideal_closed_lem_6 j Z D π π' j₁ hsq (by rw [det_exists_lem_30, IsConvexMeasureExistsPred82])

end SchemesCurvesNs936
