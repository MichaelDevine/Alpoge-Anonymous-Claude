import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.General.AuxLemmas629
import Proofs.General.AuxLemmas216
import Proofs.General.AuxLemmas281
import Proofs.General.AuxLemmas268
import Proofs.General.AuxLemmas114

open aux_sym_9017.Top

namespace aux_sym_7646.B

theorem aux_lem_5864 : AlgHomStruct :=
  have o := aux_sym_6542
  have u := aux_lem_5789
  have q := aux_lem_1165
  have y := aux_lem_33190
  have z := aux_lem_16859
  have l := aux_lem_6384
  have w := W.aux_lem_12709
  have e := E.aux_lem_26699.fld_1204
  have h_step_54238 := y.resolve z
  have h_step_33201 := y.fld_2293 z o.aux_sym_7306
  have h_step_43122 := y.fld_2392 z (q.null o) (y.fld_1949 z)
  have h_step_16637 := y.fld_2488 (q.fld_2842 o) (q.fld_1663 o) (y.fld_1949 z)
    (y.fld_241 z (y.aux_sym_6131 z (y.fld_353 z) (y.fld_2389 z))) (y.fld_1898 z)
  have h_step_5241 := q.aux_sym_871 o
  have h_step_10243 := q.fld_1748 o u
  have h_step_11891 := q.fld_2946 o u h_step_10243
  have h_step_50921 := q.aux_sym_5811 o u h_step_5241 h_step_10243 h_step_11891
  have h_step_42898 := q.rings o
  have h_step_7042 := q.aux_sym_4895 o u
  have h_step_45056 := q.product o u h_step_7042
  have hRoot := q.root o u
  have h_step_22267 := q.fld_2570 o
  have h_step_10673 := q.fld_2549 o
  have h_step_47495 := q.fld_2260 o
  have h_step_8058 := q.aux_sym_597 o
  have h_step_28906 := q.aux_sym_8827 o
  have h_step_1423 := q.null o
  have h_step_347 := q.aux_sym_7738 o
  have h_step_10373 := q.fld_870 o h_step_347
  have h_step_7737 := q.fld_191 o h_step_28906 h_step_1423 h_step_10373
  have h_step_19566 := q.fld_2842 o
  have h_step_5926 := q.fld_1663 o
  have h_step_1657 := q.aux_sym_4492 o h_step_5926
  have h_step_2541 := q.aux_sym_811 o
  have h_step_16628 := q.connected o
  have h_step_35048 := q.bounded o h_step_19566 h_step_1657 h_step_2541 h_step_16628 h_step_43122
  have h_step_37612 := q.fld_1985 o h_step_2541
  have h_step_25175 := q.fld_2479 o h_step_19566 h_step_1657 h_step_2541
  have h_step_24006 := q.aux_sym_4501 o
  have h_step_55801 := q.fld_318 o
  have h_step_41511 := q.aux_sym_2343 o h_step_19566 h_step_5926 h_step_16637
  have h_step_49374 := q.line o h_step_19566 h_step_1657 h_step_5926 h_step_2541 h_step_16637
  have h_step_10346 := q.fld_2442 o h_step_2541
  have h_step_19394 := q.fld_1059 o h_step_42898 h_step_2541 h_step_41511 h_step_49374 h_step_10346 h_step_55801
  have h_step_43113 := q.fld_1463 o h_step_24006 h_step_55801 h_step_19394
  have h_step_1942 := q.aux_sym_3749 o u
  have h_step_8401 := q.fld_2023 o
  have h_step_33424 := q.aux_sym_2012 o
  have la := w.aux_sym_8186 o e
  have aux_sym_3555 := w.fld_1881 o e la (w.fld_1367 o e la (w.degBound o e) (w.aux_sym_10260 o e)
    (w.position o e (E.aux_lem_14743.fld_1722 o E.aux_lem_26699)) (w.aux_sym_6678 o e))
  have aux_sym_1945 := w.cut o e la (w.fld_946 o e)
  ⟨o, u, h_step_50921, h_step_42898, h_step_45056, hRoot, h_step_22267, h_step_10673, h_step_47495, h_step_54238, h_step_8058, h_step_7737,
    h_step_19566, h_step_1657, h_step_2541, h_step_35048, h_step_33201, h_step_37612, h_step_25175, h_step_43113, h_step_1942,
    h_step_5241, h_step_10243, h_step_11891, h_step_8401, h_step_33424,
    l.fld_2736 o.sat o.gen o.cramer o.radical o.fld_2043 o.aux_sym_8135 o.solutions o.reg
      (l.fld_571 o.gen o.radical o.aux_sym_9916 o.aux_sym_8135 o.solutions o.reg), aux_sym_4033.aux_lem_20444.glue, aux_sym_4033.aux_lem_10233, la,
    aux_sym_1945, aux_sym_3555, w.order o e, w.fld_2042 o e la aux_sym_3555 aux_sym_1945 (w.generator o e h_step_47495 (w.order o e)), aux_lem_6348, aux_lem_32684, aux_lem_1689, aux_lem_3098,
    aux_lem_6469, aux_lem_15284, aux_sym_10796, fun k K _ c _ _ _ g => aux_sym_9017.AuxNs1453.aux_sym_9166 aux_lem_1220 aux_lem_6469 aux_lem_7714 aux_lem_23243 aux_lem_15181 k K c g⟩

end aux_sym_7646.B
