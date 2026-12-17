import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem le_of_scheme_lem_25 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem comap_eq_of_scheme_sheaf_lem_12 {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (h_step_54361 : AuxNs5008 (Z.comap π))
    [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    [QuasiCompact (schemeSheafComapDef_18 (f.hom ≫ π) Z D)] :
    (schemeSheafDef_9 π Z D).comap f.hom = schemeSheafDef_9 (f.hom ≫ π) Z D := by
  have h_step_33604 : schemeSheafDef_9 (f.hom ≫ π) Z D
      = schemeSheafDef_9 f.hom (Z.comap π) (D.comap π) :=
    eq_of_scheme_sheaf_lem_88 (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.comap_eq_of_scheme_sheaf_lem_62 f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ schemeSheafComapDef_24 π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : schemeSheafComapDef_24 f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ schemeSheafComapDef_24 π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have h_step_16744 : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h_step_32401 : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, h_step_16744]
  have h_step_41507 : schemeSheafComapDef_24 π Z D
      ≤ inv m₀ ⁻¹ᵁ schemeSheafComapDef_24 f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ schemeSheafComapDef_24 π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ schemeSheafComapDef_24 π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have h_step_37172 : (Scheme.Hom.resLE m₀ (schemeSheafComapDef_24 π Z D)
        (schemeSheafComapDef_24 f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (schemeSheafComapDef_18 π Z D ≫ inv f.hom)
      = schemeSheafComapDef_18 f.hom (Z.comap π) (D.comap π) := by
    rw [scheme_comap_of_sheaf_lem_3 π Z D,
      scheme_comap_of_sheaf_lem_3 f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, h_step_16744]
  have h_step_11026 : (Scheme.Hom.resLE (inv m₀)
        (schemeSheafComapDef_24 f.hom (Z.comap π) (D.comap π))
        (schemeSheafComapDef_24 π Z D) h_step_41507)
      ≫ schemeSheafComapDef_18 f.hom (Z.comap π) (D.comap π)
      = schemeSheafComapDef_18 π Z D ≫ inv f.hom := by
    rw [scheme_comap_of_sheaf_lem_3 f.hom (Z.comap π) (D.comap π),
      scheme_comap_of_sheaf_lem_3 π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, h_step_32401, Category.assoc]
  have hcomp : (schemeSheafComapDef_18 π Z D ≫ inv f.hom) ≫ f.hom
      = schemeSheafComapDef_18 π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (schemeSheafComapDef_18 π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((schemeSheafComapDef_18 π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := comap_eq_of_scheme_lem_22
    (schemeSheafComapDef_18 π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [h_step_33604, eq_of_scheme_sheaf_lem_222 π Z D, hL,
    eq_of_scheme_sheaf_lem_222 f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (le_of_scheme_lem_25 _ _ _ h_step_37172) (le_of_scheme_lem_25 _ _ _ h_step_11026)

theorem scheme_eq_of_sheaf_lem_11 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (aux_sym_5181 : Scheme.Hom.ker ι₁ = schemeSheafDef_9 π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ schemeSheafDef_25 π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have h_step_6777 : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h_step_33949 : (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = schemeSheafDef_9 π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_step_6777) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_step_6777)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu h_step_6777.symm
  have hu₁ : IsClosedImmersion.lift (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (h_step_33949.trans aux_sym_5181.symm)) ≫
      (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_step_33949.trans aux_sym_5181.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (aux_sym_5181.trans h_step_33949.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_step_6777)),
    asIso (IsClosedImmersion.lift (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_step_33949.trans aux_sym_5181.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    eq_of_scheme_sheaf_lem_196 π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem comap_of_scheme_sheaf_lem_41 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (aux_sym_5181 : Scheme.Hom.ker ι₁ = schemeSheafDef_9 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (Scheme.Hom.ker ι :: E))
    (h_step_29535 : Scheme.Hom.ker ι ≤ Z) (hπ : AuxNs5124 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (schemeSheafDef_9 π Z D).comap ι₁ =
      schemeSheafDef_9 ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    scheme_eq_of_sheaf_lem_11 π Z ι ι₁ ρ hsq aux_sym_5181
  have : IsLocallyNoetherian (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subscheme :=
    of_scheme_sheaf_lem_210 _
  have hq := comap_of_scheme_sheaf_lem_68 π Z (Scheme.Hom.ker ι) hπ
  have h_step_26588 : (e₁.hom ≫ schemeSheafDef_25 π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, eq_of_scheme_sheaf_lem_196, ← Category.assoc, he₁, hsq]
  have h_step_7688 := comap_of_scheme_sheaf_lem_43 p π Z (Scheme.Hom.ker ι) E h_step_52795 h_step_29535 hπ D hD
  have h1 : (schemeSheafDef_9 π Z D).comap ι₁
      = ((schemeSheafDef_9 π Z D).comap
          (schemeSheafDef_9 π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, h_step_7688, comap_eq_of_scheme_sheaf_lem_12
    (schemeSheafDef_25 π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine eq_of_scheme_sheaf_lem_88 _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_step_26588]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_step_26588]

theorem comap_eq_of_scheme_sheaf_lem_37 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (schemeSheafComapDef_21 π Z).comap ι₁ = schemeSheafComapDef_21 ρ (Z.comap ι) := by
  rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem list_comap_of_scheme_lem_8 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (aux_sym_5181 : Scheme.Hom.ker ι₁ = schemeSheafDef_9 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (Scheme.Hom.ker ι :: E))
    (h_step_29535 : Scheme.Hom.ker ι ≤ Z) (hπ : AuxNs5124 π Z) :
    (List.map (schemeSheafDef_9 π Z) E ++ [schemeSheafComapDef_21 π Z]).map
        (fun A => A.comap ι₁) =
      List.map (schemeSheafDef_9 ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [schemeSheafComapDef_21 ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact comap_of_scheme_sheaf_lem_41 p π Z ι ι₁ ρ hsq aux_sym_5181 E h_step_52795 h_step_29535 hπ D hD
  · rw [comap_eq_of_scheme_sheaf_lem_37 π ι ι₁ ρ hsq Z]

end AuxNs6572

end
