import Proofs.General.Det3
import Proofs.General.AuxLemmas185
import Proofs.Matrix.MatrixComplexNormNeZero
import Proofs.Matrix.MatrixComplexFinsetEqZero
import Proofs.MvPolynomial.MvpolyComplexFinset2

set_option autoImplicit false
namespace aux_sym_3620.J
open aux_sym_9078 AuxNs4663

theorem aux_sym_7527 : P.convexComplexExpDef := P.M.aux_lem_27816 (aux_lem_33196 ⟨⟩)
theorem aux_sym_6055 (g M : ℕ) (hM : 0 < M) (T : Finset (aux_sym_6119 g M)) : T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T :=
  iff_of_finset_lem_5.trans (aux_sym_956.iff_of_finset_lem_7 hM T)
theorem aux_sym_1982 : auxDef_9219 := aux_lem_3264 aux_lem_1134.2.2.2.2.2.1 aux_sym_7320.aux_lem_13606

structure aux_sym_1782 : Prop where
  top : auxDef_6280
  good : auxDef_1748
  aux_sym_3890 : P.auxDef_13114
  aux_sym_1508 : P.auxDef_9676
  aux_sym_6176 : P.auxDef_7434
  aux_sym_1062 : P.auxDef_2619
  aux_sym_4293 : AuxNs539
  aux_sym_3550 : matrixDetTraceDef_7
  cut : Q.mvpolyComplexFinsetDef_13
  eqn : Q.aux_decl_514

theorem aux_lem_19710 (o : aux_sym_1782) : AuxNs2938 :=
  have c := P.aux_sym_1193 aux_sym_7527
  o.top o.good aux_lem_9256 aux_lem_31111
    (o.aux_sym_1062 aux_sym_7527 o.aux_sym_3890 (o.aux_sym_1508 aux_sym_7527 c o.aux_sym_3890 (P.aux_lem_32560 aux_sym_7527 c P.aux_sym_8610 o.aux_sym_3890)) (o.aux_sym_6176 aux_sym_7527 c o.aux_sym_3890)) aux_lem_8177 o.aux_sym_4293
    (aux_sym_7320.aux_lem_21747 aux_lem_28558 o.aux_sym_3550) (o.eqn (aux_lem_27176 ⟨⟩) o.cut) aux_sym_1982 (aux_sym_7320.aux_lem_30713 aux_lem_28558)

end aux_sym_3620.J
