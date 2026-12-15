import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

section MvpolyPolyCoeffStruct54

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def SchemesCurvesNs646 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (IsIdealAbsIdealIffPred2 A m) (U : Set ↥X) ∧ idealSchemeIdealDef_4 H U = ⊤) ∨
      (∃ (n : ℕ) (c : SchemesCurvesNs632 p U n) (j : Fin n),
        idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j} ∧ IsIdealSchemePropPred16 k p A m c j))

theorem disjoint_exists_of_ideal_lem (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    SchemesCurvesNs646 k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (IsIdealAbsIdealIffPred2 A m) (U : Set ↥X) ∧ idealSchemeIdealDef_4 H U = ⊤) ∨
          (∃ (n : ℕ) (c : SchemesCurvesNs632 p U n) (j : Fin n),
            idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j} ∧ IsIdealSchemePropPred16 k p A m c j)) :=
  Iff.rfl

end MvpolyPolyCoeffStruct54

section h_step_hyp_8626

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem SchemesCurvesNs646.supp_subset_of_ideal_lem {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : SchemesCurvesNs646 k p A m H) (hm : 1 ≤ m) :
    IsIdealAbsIdealIffPred2 A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := h x
  rcases h_mem_hyp_3830 with ⟨hdisj, -⟩ | ⟨n, c, j, hH, matrix_eq_lem_588⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p A m).ideal ⟨U, hU⟩ :=
      (schemes_curves_iff_of_ideal_lem_32 k p A m hU c j).mp matrix_eq_lem_588
    have h_step_hyp_16036 :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_lem_158 hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (idealIdealDef_2 k p A m).ideal ⟨U, hU⟩ := by
      rw [h_step_hyp_16036, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : IsIdealPrimeAbsExistsPred4 H x ≤ IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p A m) x := by
      rw [ideal_eq_lem_140 H x ⟨U, hU⟩ hxU,
        ideal_eq_lem_140 (idealIdealDef_2 k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (idealIdealDef_2 k p A m).support :=
      supp_mem_of_ideal_lem_2 k p A hm hx
    rw [ideal_supp_iff_lem] at hx'
    have hfin : x ∈ H.support := by
      rw [ideal_supp_iff_lem]
      exact hst.trans hx'
    exact hfin

end h_step_hyp_8626

section Center

theorem schemes_curves_le_of_ideal_supp_lem (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_hyp_16578 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_mem_hyp_714 : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ)
    (hH : SchemesCurvesNs646 k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (h_mem_hyp_714.trans (hH.supp_subset_of_ideal_lem hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [ideal_supp_scheme_eq_lem_10 p Z h_step_hyp_16578] at h3

end Center

end SchemesCurvesNs936
