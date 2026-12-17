import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafFinsetEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs982

theorem AuxNs4614.of_scheme_sheaf_lem_4 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.aux_sym_4451 Y k' q g).AuxNs91)
    (h_step_26621 : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), aux_sym_9990 (A.comap g) y = aux_sym_9990 A (g y)) :
    AuxNs4614 T Y k' q g := by
  refine ⟨?_, ?_, ?_, h_step_26621⟩
  · exact fun J 𝒞 h𝒞 aux_sym_9255 => h_step_702.aux_sym_3365 T hT Y k' q g hT' J 𝒞 h𝒞 aux_sym_9255
  · exact fun J => h_step_702.aux_sym_9355 T hT Y k' q g hT' J
  · exact fun J => h_step_702.aux_sym_9783 T hT Y k' q g hT' J

theorem AuxNs4614.of_scheme_lem_48 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.aux_sym_535 = q)
    (hT' : (T.aux_sym_1880 Y q g).AuxNs91) :
    AuxNs4614 T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  have aux_sym_1515 : (T.aux_sym_4451 Y T.base q g).AuxNs91 := by
    rw [AuxNs6492.eq_of_scheme_lem_452]
    exact hT'
  refine AuxNs4614.of_scheme_sheaf_lem_4 h_step_702 T hT Y T.base q g aux_sym_1515 ?_
  intro A y
  exact aux_sym_7727 T.base T.aux_sym_535 g A y

theorem aux_lem_23153 (h_step_702 : AuxNs4130.{u}) :
    schemeComapDef_2.{u} := by
  refine of_scheme_lem_347 h_step_702 ?_
  intro T hT Y q h aux_sym_4595 hq hT'
  have : AlgebraicGeometry.Smooth h := aux_sym_4595
  exact AuxNs4614.of_scheme_lem_48 h_step_702 T hT.valid Y q h hq hT'.valid

theorem aux_lem_7559 (h_step_702 : AuxNs4130.{u}) :
    schemeComapDef_8.{u} :=
  aux_lem_7439 (aux_lem_23153 h_step_702)

end AuxNs982

end AuxNs6572

end
