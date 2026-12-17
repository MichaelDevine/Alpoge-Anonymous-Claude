module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureDistLog3
public import Proofs.Measure.MeasureZmodDistEq3
public import Proofs.Measure.MeasureLogNnreal18
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureZmodNnreal29
public import Proofs.Measure.MeasureSqrtNnrealLe2
public import Proofs.Measure.MeasureDistNnrealLe12
public import Proofs.Measure.MeasureZmodNnreal17
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs110

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def distLogSqrtDef_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
        ∀ (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            dist ((auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
                aux_sym_9505 w.A.toAuxStruct53 B')
              ((auxDef_9483 h aux_sym_4692 R₀ (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
              C * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))

theorem aux_lem_18425 : distLogSqrtDef_4 := by
  obtain ⟨c₁, C₁, hL⟩ := aux_lem_26738
  obtain ⟨c₂, C₂, hI⟩ := MeasureZmodNs25.aux_lem_31130
  obtain ⟨c₃, h_step_49090⟩ := MeasureLogNs7.log_le_lem_739
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ R₀ hN hR hM1 h_step_31429 hq₁ h_step_5702 hτ h_step_22731 h_step_29432 h_step_55396
    aux_sym_7560 h_step_18907 h_step_9555 h_step_28002 h_step_26775 hR₀ h_step_30549 J ζ hζ B' Z h_step_10233
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  have hE := hR.env
  have h_step_962 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_962
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hR1 := AuxNs1240.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have h_step_2433 := AuxNs1240.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_step_6737 := AuxNs1240.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_step_1226 : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * aux_sym_4692 ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hC') (Nat.cast_nonneg _)) h_step_5702
  have h_step_31690 : C₁ ≤ K := le_max_left _ _
  have h_step_45877 : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_step_35520 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have h_step_1806 : ∀ k, 0 ≤ aux_sym_7357.aux_decl_302 sc k := fun k => AuxNs6849.AuxNs682.aux_sym_4207 sc k
  have h₀ : ∀ v : Fin 3, dist ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y
        (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
      |C₁| * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 h_step_31429 hq₁ (h_step_1226 C₁ h_step_31690) hτ h_step_22731 h_step_29432 h_step_18907 h_step_9555 h_step_28002 h_step_26775 J ζ hζ v B' Z h_step_10233).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (h_step_1806 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN h_step_2433 h_step_31429 (h_step_1226 C₂ h_step_45877) h_step_9555 hτ h_step_22731 h_step_55396 aux_sym_7560 h_step_28002 hR₀ h_step_30549 J B' Z h_step_10233).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (h_step_1806 7)) aux_sym_7333)
  have h_step_30832 : Real.log q₁ ≤ US := by
    have a1 := hR.aux_sym_9825
    have a2 := hR.log_fld_14
    have a3 := Real.log_nonneg aux_sym_9572
    have aux_sym_6438 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    linarith only [h_step_26775, a1, a2, a3, aux_sym_6438]
  have hIR := h_step_49090 (Q := Q) (aux_sym_4692 := aux_sym_4692) hN h_step_6737 h_step_55396 h_step_30832 hR₀ J ζ hζ
  have h_step_6216 : sc.T ≤ h := by
    have a1 := hE.aux_sym_10381
    exact le_trans (le_self_pow₀ aux_sym_9572 (by omega)) a1
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le aux_sym_4786 h_step_6216
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have := hN.fld_2639
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  have h_step_46942 : 0 < aux_sym_9400 h * aux_sym_3513 β r := by
    unfold aux_sym_9400
    positivity
  set t : ℝ≥0 := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) with h_step_26333
  have ht : 0 < t := Real.toNNReal_pos.mpr h_step_46942
  have h_step_41314 : (t : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := Real.coe_toNNReal _ h_step_46942.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [h_step_41314]
    unfold aux_sym_9400
    nlinarith only [h_step_36804, aux_sym_8602, h_step_6216]
  have hc := aux_sym_7357.dist_le_of_nnreal_lem_75 (k := 3) (by norm_num) aux_injective_lem_52 aux_lem_33314 ht
    (fun i => aux_sym_9018 (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
    (fun i => aux_sym_9018 (some (auxDef_8627 i)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302))
    (fun p => zmodDef_292 p.1 p.2) AuxNs124.aux_lem_29417
    (mul_nonneg (mul_nonneg (abs_nonneg _) (h_step_1806 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (h_step_1806 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) h_step_10233 h₀ h₁
  have h_step_55851 := AuxNs3143.aux_le_lem_3757 aux_sym_9572 (show 6 ≤ 8 by norm_num)
  have h_step_52129 := AuxNs3143.aux_le_lem_3757 aux_sym_9572 (show 5 ≤ 6 by norm_num)
  have h_step_3005 := AuxNs3143.aux_le_lem_3757 aux_sym_9572 (show 5 ≤ 8 by norm_num)
  have aux_sym_2979 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_49742 : Real.sqrt (aux_sym_7357.aux_decl_302 sc 7) ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    unfold aux_sym_7357.aux_decl_302
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_52229 : Real.sqrt (aux_sym_7357.aux_decl_302 sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_add aux_sym_4786, Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_799 : 1 / (t : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 6 := (one_div_le_one_div_of_le aux_sym_4786 htT).trans aux_sym_2979
  have h_step_11954 : AuxNs2909 B' := (aux_sym_3104.1 h_step_10233).1
  have hf : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := aux_sym_637 β r)
    have b : (1 : ℝ) ≤ aux_sym_637 β r + 1 := by
      have := (Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ aux_sym_9572)
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := le_trans (le_mul_of_one_le_left h_step_17208.le hf) h_step_31429
  have h_step_51498 : Real.log Q ≤ Real.log aux_sym_3342 := Real.log_le_log h_step_17208 h_step_40299
  have h_step_21567 : (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (aux_sym_4585 Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := aux_sym_9833.log_card_le_lem_38 h_step_11954.1
    rw [h_step_21567, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35626 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [aux_eq_lem_12804 h_step_11954.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ aux_sym_7333)
    have := Real.log_nonneg (show (1 : ℝ) ≤ aux_sym_3342 from le_trans (by exact_mod_cast NeZero.one_le) h_step_40299)
    linarith only [h_step_51498, aux_sym_7560, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul aux_sym_7333]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h_step_35626)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le h_step_35520 hv1
    linarith only [a, b]
  have h_step_33108 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') + 1 := by
    unfold aux_sym_4249.aux_sym_10020.aux_sym_2804
    positivity
  have hA : |C₁| * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M + 4 * aux_sym_7357.aux_decl_302 sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := by
    have aux_sym_4725 : aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := le_mul_of_one_le_right (h_step_1806 6) h_step_35520
    linarith only [aux_sym_4725, h_step_52129, aux_sym_799]
  have aux_sym_8200 : (|C₁| * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M + 4 * aux_sym_7357.aux_decl_302 sc 5 + 1 / (t : ℝ)) *
      (aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (aux_sym_7357.aux_decl_302 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (h_step_1806 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA h_step_27243 h_step_33108 p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (aux_sym_7357.aux_decl_302 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt aux_sym_7333]
  have h_step_54948 : Real.sqrt ((|C₁| * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M + 4 * aux_sym_7357.aux_decl_302 sc 5 + 1 / (t : ℝ)) *
      (aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * aux_sym_7357.aux_decl_302 sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (aux_sym_7357.aux_decl_302 sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt aux_sym_8200
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (aux_sym_7357.aux_decl_302 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_52229 (by positivity)
  have he1 : Real.sqrt (|C₂| * aux_sym_7357.aux_decl_302 sc 7 * M) ≤ Real.sqrt |C₂| * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * aux_sym_7357.aux_decl_302 sc 7) (mul_nonneg (abs_nonneg _) (h_step_1806 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_49742 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M ≤ |C₁| * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_55851 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have aux_sym_8364 : aux_sym_7357.aux_decl_302 sc 8 ≤ aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt M := le_mul_of_one_le_right (h_step_1806 8) h_step_35520
  have h_step_33515 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have aux_sym_5082 := mul_le_mul_of_nonneg_right h_step_33515 (mul_nonneg (h_step_1806 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, h_step_54948, h_step_3005, h_step_55851, aux_sym_799, aux_sym_8364, aux_sym_5082]

end aux_sym_10207.AuxNs200.MeasureZmodNs110
