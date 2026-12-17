import Proofs.Computability.Computable110
import Proofs.General.AuxLemmas1176
import Proofs.General.AuxLemmas255
import Proofs.General.AuxLemmas416
import Proofs.NumberField.NumberFieldPolyPrime2

namespace aux_sym_5167.AuxNs477.AuxNs306

theorem aux_lem_14389 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1))
      (auxDef_7021 auxDef_4765 E.aux_sym_9577 aux_sym_10515 (auxDef_10092 q) (auxDef_9730 q) (auxDef_9187 q) d q t) :=
  aux_lem_31073 aux_lem_1948 aux_lem_2367 (aux_lem_19435 q) hq d t

theorem aux_lem_10348 : AuxNs6011.auxDef_5948 := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, aux_lem_14389 hq 1 t⟩

theorem aux_lem_20644 : AuxNs3019.AuxNs2755.polyCoeffDef_28 := AuxNs6011.aux_lem_30182 aux_lem_10348

theorem aux_lem_24682 : AuxNs3019.auxDef_917 := AuxNs6011.aux_lem_27714 aux_lem_10348

theorem aux_lem_8089 : AuxNs3019.AuxNs2755.polyPrimeEvalDef_7 :=
  AuxNs6011.aux_lem_26745 aux_lem_10348

theorem aux_lem_23840 : AuxNs3019.AuxNs2755.polyDef_145 :=
  AuxNs6011.aux_lem_26289 aux_lem_10348

end aux_sym_5167.AuxNs477.AuxNs306
