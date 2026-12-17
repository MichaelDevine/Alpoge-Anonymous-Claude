import Proofs.NumberField.NumberFieldRingHomZmod
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralLe35

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4662

theorem aux_lem_15357 {A : AuxStruct6} (π : A.aux_sym_7730) (s : A.AuxStruct4) : aux_sym_283 (auxDef_5373 (π.2 s)) = (Pair.aux_sym_81 π s, 1) := by
  simp [auxDef_5373, aux_sym_283, Pair.aux_sym_81, WittVector.constantCoeff_apply]

end AuxNs4662

open AuxNs4662 in
theorem aux_lem_17805 : AuxNs4662 := by
  intro A k R H N z C π E' s h_step_23599 hinj hoff
  have inj : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod π.1)) :=
    AuxNs1028.AuxNs2799.aux_injective_lem_13.comp hinj
  unfold aux_decl_254
  rw [aux_sym_1256.aux_eq_lem_16461 π.1 _ _ _ E' (fun v => algHomZmodDef_7 (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), aux_lem_15357, E'.aux_eq_lem_13012 hoff]
  · simp [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_23599.1 v, C.aux_sym_9587 v, aux_sym_9362, algHomZmodDef_7, aux_sym_283]
  · rw [inj.extend_apply, h_step_23599.2.1 v, C.aux_sym_5829 v]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
