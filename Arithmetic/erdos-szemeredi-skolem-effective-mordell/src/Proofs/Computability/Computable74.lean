import Proofs.Computability.Computable64
import Proofs.Finset.ExpFinsetLe
import Proofs.Finset.SqrtFinsetEq
import Proofs.Finset.FinsetSumLe11
import Proofs.General.AuxLemmas999
import Proofs.Measure.MeasureMvpolyPrime
import Proofs.Measure.MeasurableMeasureEnnreal2
import Proofs.Measure.MeasurableMeasureIntegral58
import Proofs.Convex.ConvexPolyDeriv

namespace aux_sym_5167.AuxNs191

theorem aux_lem_13790 : auxDef_5291 :=
  aux_lem_26171 aux_lem_20741 aux_lem_2779 aux_lem_1911 aux_lem_17635
    (aux_lem_12369 (aux_lem_1073 aux_lem_18014 aux_lem_33241)) aux_lem_7199 aux_lem_19471 aux_lem_26882 aux_lem_17772 aux_lem_17045
    aux_lem_17694 aux_lem_29176 aux_lem_11268 aux_lem_22093 aux_lem_7334 (aux_lem_13373 aux_lem_11268) aux_lem_24579

theorem aux_lem_22071 : mvpolyDef_40 ∧ mvpolyDef_346 ∧ mvpolyDef_353 ∧ auxDef_10240 ∧ auxDef_630 :=
  aux_lem_11079 aux_sym_7546 aux_sym_10514.aux_lem_5447 aux_lem_13790 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44) aux_lem_12127

theorem aux_lem_31012 {B : ℕ → ℕ} (hB : cardDef_25 B) :
    mvpolyDef_86 (auxDef_8970 B) ∧ mvpolyDef_65 (auxDef_8970 B) ∧ mvpolyDef_38 (auxDef_8970 B) ∧ RidoutWithInternal (auxDef_8614 (auxDef_8970 B)) ∧
      auxDef_11247 (auxDef_11950 (auxDef_8970 B)) :=
  aux_lem_4812 hB aux_lem_13790 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44) aux_lem_12127

theorem of_computable_lem_31 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B) : computableDef_174 ∧ computableDef_94 ∧ computableDef_137 :=
  of_computable_lem_55 hB aux_sym_519 aux_lem_28846 aux_lem_13790 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44) aux_lem_12127

theorem aux_lem_20324 :
    mvpolyDef_86 (auxDef_8970 E.aux_sym_9577) ∧ mvpolyDef_65 (auxDef_8970 E.aux_sym_9577) ∧ mvpolyDef_38 (auxDef_8970 E.aux_sym_9577) ∧ RidoutWithInternal (auxDef_8614 (auxDef_8970 E.aux_sym_9577)) ∧
      auxDef_11247 (auxDef_11950 (auxDef_8970 E.aux_sym_9577)) :=
  aux_lem_31012 aux_lem_1948

theorem aux_lem_24832 : computableDef_174 ∧ computableDef_94 ∧ computableDef_137 := of_computable_lem_31 aux_lem_1948 computable_lem_474

end aux_sym_5167.AuxNs191
