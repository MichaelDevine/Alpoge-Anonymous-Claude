import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafList19

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

theorem scheme_comap_eq_of_sheaf_lem_6 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine comap_eq_of_scheme_sheaf_lem_177 _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem aux_lem_20851 : schemeSheafDef_52.{u} := by
  intro X X' π Z h
  have h1 := h.aux_decl_105 Z.support.compl
  rw [scheme_comap_eq_of_sheaf_lem_6 Z] at h1
  exact h1.of_scheme_sheaf_lem_145

end AuxNs6572
