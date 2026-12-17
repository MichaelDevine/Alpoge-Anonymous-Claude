import Proofs.General.AuxLemmas1191
import Proofs.NumberField.NumberFieldMod35
import Proofs.General.AuxLemmas1198
import Proofs.Computability.Computable85
import Proofs.NumberField.NumberFieldPolyLog6
import Proofs.NumberField.NumberFieldPolyComputableLe
import Proofs.NumberField.NumberFieldPolyComputable5

namespace aux_sym_5167.AuxNs2305.AuxNs4131

open aux_sym_4157 AuxNs3019 NumberFieldFinrankNs2

theorem aux_lem_30182 : polyCoeffDef_9 auxDef_9822 := fun f hf H n h2 hH =>
  AuxNs6011.AuxNs3439.aux_lem_12871 _ n f hf rfl H h2 hH

theorem aux_lem_8718 {M : ℕ → ℕ → ℕ} (hM : polyCoeffDef_9 M) : polyCoeffDef_33 (M 3 15) := by
  intro f hf h3 H h2 hH a b hab aux_sym_8036
  have h_step_8519 : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor h_step_8519, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab aux_sym_8036
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h_step_8519) _)
    (Nat.cast_nonneg _))

theorem aux_lem_6518 :
    auxDef_3362 (auxDef_13089 (AuxNs2861.integerConstant_2 49)
      (AuxNs482.auxDef_1773 AuxNs2861.auxDef_9218)) :=
  aux_lem_17263 _ _ AuxNs2094.aux_lem_20077 (AuxNs482.aux_lem_17103 AuxNs2861.aux_lem_12522)

theorem aux_lem_11031 :
    logFinsetSumDef_3 (auxDef_8342 (AuxNs2861.integerConstant_2 49)
      (AuxNs482.auxDef_9542 AuxNs2861.auxDef_9218 1 3)) :=
  aux_lem_18228 _ _ AuxNs2094.aux_lem_20077
    (AuxNs482.aux_lem_3364 AuxNs2861.aux_lem_12522 1 3 le_rfl)

theorem aux_lem_32963 :
    primeDef_110 (auxDef_10348 (AuxNs2861.integerConstant_2 49) (auxDef_9822 3 15)) :=
  aux_lem_32667 _ _ AuxNs2094.aux_lem_20077 (aux_lem_8718 aux_lem_30182)

theorem aux_lem_13300 :
    auxDef_1789 (max (AuxNs1893.auxDef_10037 NumberFieldNs2.auxDef_12372 2) 2) :=
  aux_lem_8607 _ NumberFieldNs2.aux_lem_12997

theorem aux_lem_23180 :
    auxDef_6546 (max (AuxNs1893.auxDef_10037 NumberFieldNs2.auxDef_12372 2) 2) :=
  aux_lem_33154 _ NumberFieldNs2.aux_lem_12997

theorem aux_lem_28100 :
    numberFieldFinrankDef_24 (auxDef_12674 AuxNs2861.auxDef_9218 AuxNs1607.AuxNs3439.auxDef_7437
      (finsetSumDef_8 auxDef_7222)) :=
  aux_lem_13377 _ _ AuxNs2861.aux_lem_12522 AuxNs1607.AuxNs3439.aux_lem_30325

theorem aux_lem_21255 :
    numberFieldFinrankDef_35 (auxDef_12674 AuxNs2861.auxDef_9218 AuxNs1607.AuxNs3439.auxDef_7437
      (finsetSumDef_8 auxDef_7222)) :=
  aux_lem_14197 _ _ AuxNs2861.aux_lem_12522 AuxNs1607.AuxNs3439.aux_lem_30325

theorem aux_lem_7416 :
    polyPrimeFinsetDef (auxDef_7969 auxDef_11287) fun d H => d * aux_sym_2973 d H :=
  aux_lem_9606 _ aux_lem_1837 AuxNs5030.aux_lem_31321

theorem aux_lem_14233 :
    auxDef_12138 (auxDef_978 auxDef_9822) (auxDef_13051 auxDef_9822) :=
  aux_lem_2948 aux_lem_30182

theorem aux_lem_12632 : polyCoeffDef_22 (auxDef_3981 auxDef_9822) :=
  aux_lem_31064 aux_lem_30182

theorem aux_lem_19813 : polyCoeffDef_43 (auxDef_8266 auxDef_9822) :=
  aux_lem_26339 aux_lem_30182

end aux_sym_5167.AuxNs2305.AuxNs4131
