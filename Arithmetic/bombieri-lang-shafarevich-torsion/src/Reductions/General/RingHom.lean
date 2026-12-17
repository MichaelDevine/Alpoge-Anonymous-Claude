import Mathlib
import Reductions.Scheme.SchemeSheafIdeal22
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs6492

theorem of_ring_hom_lem_217 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.aux_sym_125 L f).AuxNs91 := by
  have := hV.smooth
  have := hV.fld_2769
  have := hV.fld_16
  have aux_sym_10493 : AlgebraicGeometry.Flat (schemeRingHomDef_25 T.base L f) :=
    h_step_36374 T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      fld_2769 := ?_
      fld_1223 := ?_
      one_le_mult := hV.one_le_mult
      fld_16 := ?_
      smooth := ?_
      aux_sym_2968 := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
  · exact hV.fld_1223.comap_of_scheme_sheaf_lem_103
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
  · exact scheme_lem_102 T.aux_sym_535 (CommRingCat.ofHom f)
  · exact scheme_comap_of_sheaf_lem_5 T.aux_sym_535 (CommRingCat.ofHom f) T.boundary hV.aux_sym_2968

end AuxNs6492

end AuxNs6572
