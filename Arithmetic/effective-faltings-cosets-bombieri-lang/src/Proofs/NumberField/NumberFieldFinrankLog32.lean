import Proofs.Computability.Computable87
import Proofs.Polynomial.PolyPrimeComputable2
import Proofs.NumberField.NumberFieldPolyComputable4
import Proofs.NumberField.NumberFieldPlaceValuation17
import Proofs.Polynomial.PolyLocalizationAlgHom3
import Proofs.Polynomial.PolyPrimeComputable5
import Proofs.Polynomial.PolyRingHomSqrt
import Proofs.Polynomial.PolyComplexFinsetEq2
import Proofs.NumberField.NumberFieldPolyLogLe9
import Proofs.Computability.PrimeComputableFinset3
import Proofs.Polynomial.PolyComputableFinset2
import Proofs.General.AuxLemmas1130

namespace aux_sym_5167.AuxNs2305.NumberFieldFinrankNs2

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs5030 NumberField Module

def auxDef_9822 : ℕ → ℕ → ℕ := AuxNs6011.AuxNs3439.auxDef_6347 AuxNs3164.AuxNs3439.auxDef_10931

def auxDef_11287 (e H n : ℕ) : ℕ := (H + 2) ^ auxDef_9822 e n

def auxDef_1991 (e H n : ℕ) : ℕ := auxDef_11287 e H n + 1

def auxDef_921 (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_11952 auxDef_5491 auxDef_8750 fun n => AuxNs2861.auxDef_9218 d n * D

theorem finrank_of_number_field_lem_3 (F : Type) [Field F] [NumberField F] :
    auxDef_289 F fun n => AuxNs2861.auxDef_9218 (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have aux_sym_5417 : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (AuxNs2861.aux_lem_12522 _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem aux_sym_215 : polyCoeffDef_18 (auxDef_13606 auxDef_5491 auxDef_8750 AuxNs2861.auxDef_9218) :=
  aux_lem_4253 AuxNs2861.aux_lem_12522

theorem aux_lem_16490 :
    polyCoeffDef_19 (auxDef_9369 auxDef_5491 auxDef_8750 AuxNs2861.sharpConstant_2) :=
  aux_lem_18480 AuxNs2861.aux_lem_29608

theorem finrank_of_number_field_lem_6 (F : Type) [Field F] [NumberField F] :
    numberFieldPolyCoeffDef F (auxDef_921 (finrank ℚ F) (discr F).natAbs) :=
  of_number_field_lem_26 F (finrank_of_number_field_lem_3 F)

theorem finrank_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] :
    numberFieldPolyIdealDef_5 F (finsetSumDef_116 (auxDef_921 (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  finrank_of_number_field_lem_9 F (finrank_of_number_field_lem_6 F)

theorem aux_lem_27714 : polyCoeffDef_47 auxDef_11287 :=
  fun f hf H n hH a b hab aux_sym_8036 => by
    rw [auxDef_11287, Nat.cast_pow]
    exact AuxNs6011.AuxNs3439.aux_lem_12871 _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab aux_sym_8036

theorem aux_lem_14289 : polyCoeffDef_20 auxDef_1991 :=
  aux_lem_2390 aux_lem_27714

theorem aux_lem_17616 : polyCoeffEvalDef_5 auxDef_11287 :=
  aux_lem_26061 aux_lem_27714

theorem aux_sym_4087 :
    polyLogCoeffDef_2 (auxDef_10776 auxDef_11287) :=
  aux_lem_27329 aux_lem_17616

theorem aux_lem_31967 : polyCoeffEvalDef_6 (finsetSumDef_25 auxDef_11287) :=
  aux_lem_33203 aux_lem_17616

theorem aux_lem_27860 :
    auxDef_2549 (auxDef_3238 auxDef_11287) :=
  aux_lem_9439 aux_lem_27714

theorem aux_sym_3359 : polyCoeffEvalDef_7 (auxDef_5979 auxDef_11287) :=
  aux_lem_6614 aux_lem_27714

theorem aux_lem_25839 :
    auxDef_13855 (auxDef_6281 AuxNs2861.integerConstant_2 (finsetSumDef_25 auxDef_11287)) :=
  aux_lem_25279 AuxNs2861.aux_lem_6070 aux_lem_31967

theorem lt_of_list_prod_lem {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (aux_sym_8200 : (l.map Nat.factorial).prod = n.factorial) :
    n < auxDef_2342 (auxDef_11287 2 2 1) (auxDef_11287 100 (Nat.factorial 100) 1) :=
  lt_of_list_prod_lem_2 aux_lem_17616 hl aux_sym_8200

theorem aux_le_lem_7791 {n d k y l : ℕ} (h : coprimeDef_18 n d k y l) (aux_sym_8910 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ auxDef_729 auxDef_1991 ∧ d ≤ auxDef_729 auxDef_1991 ∧ k ≤ auxDef_729 auxDef_1991 ∧
      y ≤ auxDef_729 auxDef_1991 ∧ l ≤ auxDef_729 auxDef_1991 :=
  aux_le_lem_5196 aux_lem_14289 h aux_sym_8910

theorem aux_lem_1837 :
    polyCoeffDef_46 (auxDef_7861 auxDef_11287) :=
  aux_lem_18684 _ aux_lem_17616

theorem aux_lem_32948 :
    polyPrimeCoeffDef (auxDef_2377 auxDef_11287) :=
  aux_lem_28643 _ aux_lem_17616

theorem aux_lem_31148 :
    auxDef_3947 (auxDef_13088 auxDef_11287) :=
  aux_lem_8809 _ aux_lem_17616

theorem aux_lem_3965 :
    auxDef_8666 fun a => auxDef_13088 auxDef_11287 a 1 :=
  aux_lem_5613 _ aux_lem_17616

end aux_sym_5167.AuxNs2305.NumberFieldFinrankNs2
