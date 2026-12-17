module

public import Proofs.Measure.MeasurePrimeTendstoLe6
public import Proofs.Measure.MeasureEventuallyFilter33

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
@[reducible] def aux_decl_135 : AuxStruct239 R where
  X := S.X
  aux_sym_5795 g x y := Subtype.ext (S.aux_eq_lem_13997 g x.1 y.1)
  nnreal_fld_8 g t x := Subtype.ext (S.eq_of_nnreal_lem_501 g t x.1)
  aux_sym_5245 g x y := S.aux_eq_lem_15322 g x.1 y.1
  D := S.D
  aux_sym_3481 := S.aux_sym_3481
  aux_sym_2338 := S.aux_sym_2338
  aux_sym_1157 := S.aux_sym_1157
  aux_sym_5998 := S.aux_sym_5998
  bdd := S.aux_decl_379
  clip := S.aux_decl_133
  fld_612 a x := S.mem_of_nnreal_lem_6 a x.1 x.2
  aux_sym_1367 := S.aux_sym_1367
  aux_sym_5230 := S.aux_sym_5230
  aux_sym_5583 := S.aux_sym_5583
  bdd_smul _ t _ h := AuxNs1071.smul h t
  κ := S.κ
  fld_2002 := S.fld_2002
  K := S.K
  aux_sym_1980 := S.aux_sym_1980
  aux_sym_3356 := S.aux_sym_3356
  aux_sym_9002 := S.aux_sym_9002
  aux_sym_1419 := S.aux_sym_1419
  aux_sym_10435 := S.aux_sym_10435
  aux_sym_3358 := S.aux_sym_3358
  B 𝔭 := (S.aux_sym_195 𝔭).B
  ν 𝔭 := (S.aux_sym_195 𝔭).ν
  aux_sym_5047 𝔭 := (S.aux_sym_195 𝔭).aux_sym_5047
  fld_1903 _ g x h := (S.aux_sym_8186 h).fld_1903 g x
  dist_fld_9 _ x y h := (S.aux_sym_8186 h).dist_fld_9 x y
  dist_fld_11 _ x h := (S.aux_sym_8186 h).dist_fld_11 x
  aux_sym_1938 _ x h := (S.aux_sym_8186 h).aux_sym_1938 x
  aux_sym_5405 _ x h := (S.aux_sym_8186 h).aux_sym_5405 x
  aux_sym_1544 _ t x p h := (S.aux_sym_8186 h).aux_sym_1544 t x p
  fld_1775 _ g x p h := (S.aux_sym_8186 h).fld_1775 g x p
  aux_sym_2541 _ x y p q h := (S.aux_sym_8186 h).aux_sym_2541 x y p q
  aux_sym_10076 _ x z h := (S.aux_sym_8186 h).aux_sym_10076 x z
  dist_fld_8 _ x p h := (S.aux_sym_8186 h).dist_fld_8 x p
  col := S.sum_le_lem_315
  aux_sym_1373 := S.aux_sym_1373
end AuxStruct10

end aux_sym_4249.AuxNs1028
