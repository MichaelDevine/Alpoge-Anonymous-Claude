module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberFieldEq13
public import Proofs.Measure.MeasureGaloisNumberFieldEq26
public import Proofs.Measure.MeasureGaloisNumberField129
public import Proofs.Measure.MeasureGaloisNumberFieldEq15
public import Proofs.Measure.MeasureIntegralGalois9
public import Proofs.Measure.MeasureGaloisNumberField232
public import Proofs.Measure.MeasureIntegralGaloisEq2
public import Proofs.Measure.MeasureIntegrableIntegralLe35

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

namespace AuxNs1394
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) {k : ℕ}

theorem aux_eq_lem_3778 (E : h.AuxNs4061 k) (R : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) :
    aux_sym_9676 h E E.z R = AuxNs4158.iInfDef_7 E (fun _ => 1) (R : ℤ) (aux_sym_8738 k R) := by
  rw [i_inf_eq_lem_21 h E E.z R hz]
  simp only [AuxNs4158.iInfDef_7, AuxNs4158.auxDef_3330, auxDef_3260, Nat.cast_one, mul_one]

theorem aux_lem_17421 (E : h.AuxNs4061 k) (R : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) : h.W.AuxNs457 (auxDef_7742 h E E.z R) := by
  have hw : h.W.AuxNs457 (aux_sym_9676 h E E.z R) := by
    rw [aux_eq_lem_3778 h E R hz]
    exact AuxNs4158.aux_lem_23224 E _ _ _
  unfold auxDef_7742
  exact AuxStruct26.AuxNs457.comap _ hw

theorem aux_lem_13386 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (R : ℕ)
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    AuxNs4158.aux_decl_958 h i (AuxNs4158.iInfDef_7 E (fun _ => 1) (R : ℤ) r) =
      (E.aux_sym_347 (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := AuxNs4158.aux_eq_lem_2027 E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := AuxNs4158.MeasureGaloisNs106.sum_lem_198 E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [AuxNs4158.aux_decl_958, hte, AuxNs4158.matrix_eq_lem_211]

theorem finset_sum_eq_lem_148 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (R : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) :
    ∑ i ∈ Finset.range (aux_sym_8738 k R), h.auxDef_6549 (AuxNs4158.aux_decl_958 h i (auxDef_7742 h E E.z R)) = -h.aux_decl_136 (E.aux_sym_347 (0, 1)) := by
  let E' : h.AuxNs4061 k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.aux_sym_10349 (0, 1) := h₀
  have h_step_23817 : E'.aux_sym_347 (0, 1) = E.aux_sym_347 (0, 1) := AuxNs4158.MeasureGaloisNs106.aux_eq_lem_10750 E (fun _ => R) hz h₀
  have h_step_10213 : E'.aux_sym_5734 = k * R := by simp [E', aux_sym_10033.AuxStruct29.aux_sym_5734]
  have h_step_43670 := AuxNs4978.finset_sum_eq_lem_122 h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E'.toAuxStruct29 h₀', h_step_23817, h_step_10213] at h_step_43670
  have aux_sym_10234 : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (aux_sym_8738 k R), h.auxDef_6549 (AuxNs4158.aux_decl_958 h i (auxDef_7742 h E E.z R)) =
      h.auxDef_6549 ((E.aux_sym_347 (0, 1)).step (((k * R : ℕ) : ℝ) - ((aux_sym_8738 k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [aux_eq_lem_6987 h E h₀ E.z R i, aux_eq_lem_3778 h E R hz, aux_lem_13386 h E h₀ R aux_sym_10234 (Finset.mem_range.1 hi)]
  have h_step_28406 := Finset.sum_range_reflect
    (fun j : ℕ => h.auxDef_6549 ((E.aux_sym_347 (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (aux_sym_8738 k R)
  try dsimp only at h_step_28406
  rw [Finset.sum_congr rfl hgr, h_step_28406, h_step_43670, Finset.sum_neg_distrib, neg_neg]
  rw [show aux_sym_8738 k R = 2 * (k * R) by unfold aux_sym_8738; ring]

theorem aux_le_lem_7763 (k R : ℕ) (hR : 1 ≤ R) :
    ((aux_sym_8738 k R : ℕ) : ℝ) * (Nat.clog 2 (aux_sym_8738 k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [aux_sym_8738]
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_35672 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have h_step_56174 : ((aux_sym_8738 k R : ℕ) : ℝ) = 2 * k * R := by simp [aux_sym_8738]
  have aux_sym_4352 : 1 < aux_sym_8738 k R := by
    unfold aux_sym_8738
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (aux_sym_8738 k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) aux_sym_4352
    have aux_sym_5406 : 2 ^ Nat.clog 2 (aux_sym_8738 k R) ≤ 2 * aux_sym_8738 k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (aux_sym_8738 k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (aux_sym_8738 k R) = (Nat.clog 2 (aux_sym_8738 k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have h_step_47963 : (2 : ℝ) ^ Nat.clog 2 (aux_sym_8738 k R) ≤ 2 * (2 * k * R) := by
      rw [← h_step_56174]; exact_mod_cast aux_sym_5406
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_step_47963
  have h_step_25706 : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have h_step_3248 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_7560]
      exact mul_le_mul_of_nonneg_left h_step_35672 hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((aux_sym_8738 k R : ℕ) : ℝ) * (Nat.clog 2 (aux_sym_8738 k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (aux_sym_8738 k R) : ℝ) * Real.log 2) := by rw [h_step_56174]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans h_step_25706) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end AuxNs1394

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_le_lem_796 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.AuxNs4061 k), E.H ≤ H → E.aux_sym_10349 (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) →
      h.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤ -h.auxDef_6549 (auxDef_7742 h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk aux_sym_7560.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := AuxNs1394.finset_sum_eq_lem_148 h E h₀ R hz
    have h_step_24349 := AuxNs4158.MeasureGaloisNs11.log_finset_le_lem_45 (AuxNs1394.aux_lem_17421 h E R hz)
    have hm := AuxNs1394.aux_le_lem_7763 k R hR
    rw [hsum] at h_step_24349
    linarith

end aux_sym_10207.AuxNs214.aux_sym_7961
