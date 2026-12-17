import Mathlib
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafComapLe9
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafIdealLe2
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_103
    (T : AuxNs6492.{u}) (_hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : AuxNs5124 π Z)
    (x' : X') (hx' : x' ∉ (schemeSheafComapDef_21 π Z).support)
    (A : T.scheme.IdealSheafData) :
    aux_sym_9990 (A.comap π) x' = aux_sym_9990 A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hc
  have : IsIso (π.stalkMap x') := of_scheme_sheaf_lem_264 π Z hπ x' hx
  exact comap_eq_of_scheme_sheaf_lem_195 π A x'

end AuxNs6572
