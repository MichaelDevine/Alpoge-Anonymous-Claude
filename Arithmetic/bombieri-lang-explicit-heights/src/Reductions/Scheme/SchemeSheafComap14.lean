import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeSheafComapDef_12 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem comap_eq_of_scheme_sheaf_lem_29 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    schemeSheafComapDef_12 π Z = (Z.comap π).support.compl := rfl

theorem comap_eq_of_scheme_sheaf_lem_109 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((schemeSheafComapDef_12 π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem scheme_comap_of_sheaf_lem_19 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (schemeSheafDef_9 π Z D).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) := by
  have h_step_37796 : QuasiCompact (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) := inferInstance
  have aux_sym_1386 : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z))).subschemeι) := inferInstance
  have aux_sym_5010 : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z))).subschemeι) ≫
        Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) := inferInstance
  have h1 : schemeSheafDef_9 π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z))).subschemeι) ≫
        Scheme.Opens.ι (schemeSheafComapDef_12 π Z)).ker :=
    scheme_comap_of_sheaf_lem_12 (D.comap π) (schemeSheafComapDef_12 π Z)
  rw [h1]
  exact comap_eq_of_scheme_sheaf_lem_60
    ((D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)))
    (Scheme.Opens.ι (schemeSheafComapDef_12 π Z))

theorem comap_eq_of_scheme_sheaf_lem_194 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((schemeSheafComapDef_12 π Z : X₁.Opens) : Set X₁)) :
    (schemeSheafDef_9 π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (schemeSheafComapDef_12 π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    scheme_comap_of_sheaf_lem_19]

theorem scheme_comap_of_sheaf_lem_14 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ schemeSheafComapDef_12 π Z) :
    (schemeSheafDef_9 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine comap_eq_of_scheme_sheaf_lem_194 π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem scheme_comap_of_sheaf_lem_6 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (schemeSheafDef_9 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine scheme_comap_of_sheaf_lem_14 π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem comap_eq_of_scheme_sheaf_lem_157 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (schemeSheafDef_9 π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((schemeSheafComapDef_12 π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [comap_eq_of_scheme_sheaf_lem_109]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (schemeSheafComapDef_12 π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((schemeSheafComapDef_12 π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    scheme_comap_of_sheaf_lem_19]

end AuxNs6572
