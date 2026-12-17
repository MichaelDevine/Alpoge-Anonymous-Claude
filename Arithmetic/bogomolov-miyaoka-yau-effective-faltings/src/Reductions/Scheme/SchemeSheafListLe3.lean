import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem scheme_le_of_sheaf_lem {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev auxDef_12461 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' AuxNs6572.aux_sym_2398 T.ideal T.mult}

abbrev auxDef_10706 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (auxDef_12461 T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨auxDef_12461 T j hj, h⟩

theorem aux_le_lem_4728 (T : AuxNs6492.{u}) (hV : T.AuxNs91) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem comap_lem_54 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.AuxNs274) :
    schemeSheafDef_14 (s.schemeDef_142 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : schemeSheafDef_14 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩) :=
    ((iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).1 hV.aux_sym_2968).1 _ hmem
  rw [AuxNs4161.aux_eq_lem_2704]
  exact SchemeSheafNs16.comap_of_scheme_sheaf_lem_62 T.aux_sym_535 s.toAuxStruct71.isoZero _ hD

theorem scheme_lem_41 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (auxDef_12461 T j hj)) :
    schemeSheafDef_33 T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((auxDef_10706 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  scheme_subset_lem_2 T j hj h

theorem aux_eq_lem_6862 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (auxDef_12461 T j hj)) :
    schemeSheafDef_33 T j hj = ⊤ :=
  aux_eq_lem_8789 T j hj h

theorem aux_subset_lem_54 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (auxDef_12461 T j hj)
  · rw [scheme_lem_41 T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (scheme_le_of_sheaf_lem (T.boundary.get ⟨j, hj⟩) (auxDef_10706 T j hj h).ι))
  · rw [aux_eq_lem_6862 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def schemeDef_167 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (auxDef_12461 T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((auxDef_10706 T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      auxDef_12461 T j hj

theorem aux_lem_7305 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : schemeDef_167 T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (auxDef_12461 T j hj)
  · rw [scheme_lem_41 T j hj h, hc h]
    exact h
  · rw [aux_eq_lem_6862 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end aux_sym_694

end AuxNs6572

end
