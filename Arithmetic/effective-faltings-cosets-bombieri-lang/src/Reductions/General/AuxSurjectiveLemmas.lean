import Mathlib
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs3509

theorem aux_sym_3461 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h : ∃ D : AuxNs2495.AuxNs2538 T,
      AuxNs2495.SheafISupStruct T D aux_sym_6589.fld_2769 (auxDef_710 T aux_sym_6589) (auxDef_11811 T)) :
    Surjective (auxDef_11962 T aux_sym_6589) := by
  have hc := (aux_lem_25791 T aux_sym_6589 h).covers
  rw [aux_eq_lem_11321]
  exact surjective_of_scheme_i_sup_lem_2 T.scheme (auxDef_8956 T aux_sym_6589).fld_601 hc

end AuxNs3509

end AuxNs6572
