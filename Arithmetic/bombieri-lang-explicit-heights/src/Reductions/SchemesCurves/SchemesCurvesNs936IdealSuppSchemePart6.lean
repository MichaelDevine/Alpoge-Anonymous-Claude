import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def idealSuppSchemeDef {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem supp_eq_of_ideal_scheme_lem_10 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    idealSuppSchemeDef π Z = (Z.comap π).support.compl := rfl

theorem supp_eq_of_ideal_scheme_lem_24 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((idealSuppSchemeDef π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem scheme_eq_of_ideal_lem_38 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (idealIdealSchemeDef_4 π Z D).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z)) := by
  have h_step_hyp_42810 : QuasiCompact (Scheme.Opens.ι (idealSuppSchemeDef π Z)) := inferInstance
  have polynomial_rings_eq_lem_774 : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z))).subschemeι) := inferInstance
  have norm_le_lem_540 : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z))).subschemeι) ≫
        Scheme.Opens.ι (idealSuppSchemeDef π Z)) := inferInstance
  have h1 : idealIdealSchemeDef_4 π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z))).subschemeι) ≫
        Scheme.Opens.ι (idealSuppSchemeDef π Z)).ker :=
    scheme_eq_of_ideal_lem_26 (D.comap π) (idealSuppSchemeDef π Z)
  rw [h1]
  exact schemes_curves_eq_of_ideal_scheme_lem_318
    ((D.comap π).comap (Scheme.Opens.ι (idealSuppSchemeDef π Z)))
    (Scheme.Opens.ι (idealSuppSchemeDef π Z))

theorem schemes_curves_eq_of_ideal_scheme_lem_954 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((idealSuppSchemeDef π Z : X₁.Opens) : Set X₁)) :
    (idealIdealSchemeDef_4 π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (idealSuppSchemeDef π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (idealSuppSchemeDef π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    scheme_eq_of_ideal_lem_38]

theorem scheme_eq_of_ideal_lem_34 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ idealSuppSchemeDef π Z) :
    (idealIdealSchemeDef_4 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine schemes_curves_eq_of_ideal_scheme_lem_954 π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem scheme_eq_of_ideal_disjoint_lem {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (idealIdealSchemeDef_4 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine scheme_eq_of_ideal_lem_34 π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem schemes_curves_eq_of_ideal_scheme_lem_792 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (idealIdealSchemeDef_4 π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((idealSuppSchemeDef π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [supp_eq_of_ideal_scheme_lem_24]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (idealSuppSchemeDef π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((idealSuppSchemeDef π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (idealSuppSchemeDef π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    scheme_eq_of_ideal_lem_38]

end SchemesCurvesNs936
