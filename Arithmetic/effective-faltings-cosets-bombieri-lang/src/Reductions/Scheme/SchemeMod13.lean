import Mathlib
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs6492

theorem of_scheme_lem_521 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.aux_sym_535 = q) :
    (T.aux_sym_1880 Y q h).AuxNs91 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.fld_2769
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.aux_sym_535) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.aux_sym_535)
    infer_instance
  · exact hV.fld_1223.comap_of_scheme_sheaf_lem_103 h
  · show AlgebraicGeometry.Smooth (h ≫ T.aux_sym_535)
    infer_instance
  · exact comap_of_scheme_sheaf_lem_19 T.aux_sym_535 h T.boundary hV.aux_sym_2968

end AuxNs6492

end AuxNs6572
