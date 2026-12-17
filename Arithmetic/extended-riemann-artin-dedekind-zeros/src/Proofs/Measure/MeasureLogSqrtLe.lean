module
public import Proofs.Measure.MeasureLogSqrtLe5
public import Proofs.Measure.MeasureExpLogEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_of_list_lem (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) * aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) ≤ 2 ^ G) ∧
    (logCardSumDef_2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      auxDef_11608 η m f m) + L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ)
      (Θ ^ (-c₁) / 4) (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (aux_sym_3824 aux_sym_9065 Θ) + (70 + aux_sym_9065) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (aux_sym_2847 + 30) * Real.log sc.T) + (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ logCardSumDef_2 h η m f e E) ∧
    (0 ≤ logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ) + (70 + aux_sym_9065) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (aux_sym_2847 + 30) * Real.log sc.T) ∧
    (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have h_step_34580 : 10 ^ 6 * (aux_sym_9065 + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have h_step_16562 : (10 : ℝ) ^ 9 ≤ Θ := F.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16562
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_51044 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.aux_sym_5686
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_10141 : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR h_step_31917) F.log_fld_2
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_8675 : Θ ^ 2 ≤ sc.T := F.fld_748 2 (by omega)
  have h_step_18324 : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_16562 h_step_23845.le
    linarith
  have aux_sym_7601 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have aux_sym_9278 : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have h_step_33371 : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 2) aux_sym_4786.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have aux_sym_8602 : 0 ≤ h := by linarith
  have aux_sym_6804 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.aux_sym_4947.trans F.aux_sym_9794
  have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_step_26114 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.aux_sym_2731, F.fld_987, mul_le_mul_of_nonneg_left h_step_36657 aux_sym_7333]
  have h_step_22233 : (m : ℝ) ≤ Θ := by
    have := F.aux_sym_4482
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h_step_30647 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ h_step_23845.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 h_step_23845.le)
    linarith
  have h_step_21851 : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_step_36657 (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.fld_1681]
  obtain ⟨h_step_5667, hD0, hD', hw0, h_step_28213⟩ :=
    log_finset_le_lem_20 aux_sym_8602 F.fld_2681 h_step_21851 H.aux_sym_3054 H.aux_sym_1246 H.aux_sym_2272 F.fld_2820 H.fld_807 H.aux_sym_5133 h_step_36657 h_step_22233
  obtain ⟨hK0, h_step_23481, h_step_4225, -⟩ := log_sqrt_le_of_list_lem_2 aux_sym_9065 c₁ hc₁ c h_step_34580 F
  have h_step_54353 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_9572)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_31256 : auxDef_11608 η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := h_step_28213 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have h_step_21191 : h * Real.log 2 * auxDef_11608 η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right aux_sym_7560 (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_8602
  have aux_sym_2075 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg aux_sym_8602 aux_sym_7333) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul h_step_26114 h_step_8675 (by positivity) aux_sym_4786.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 aux_sym_8602
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg aux_sym_8602 (pow_nonneg aux_sym_4786.le 3))
        (by have := mul_le_mul hh hh (by norm_num) aux_sym_8602; linarith)
    linarith
  have h_step_55583 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg aux_sym_8602 aux_sym_7333) (one_le_pow₀ h_step_36657)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.fld_987])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul aux_sym_7333]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left aux_sym_7560 (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq h_step_23845.le
  have h_step_34751 : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have h_step_37854 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [h_step_34751]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [h_step_34751]; linarith)
      (by rw [h_step_34751]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) h_step_23845.le))
  have h_step_35558 := mul_le_mul F.aux_sym_9794 hA h_step_37854 (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 aux_sym_4786.le
  have h_step_17829 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have h_step_801 : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, h_step_17829, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have h_step_23697 : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_step_51044 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left h_step_23697 hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have h_step_44601 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right aux_sym_7601 (sq_nonneg sc.T⁻¹)]
  have h_step_10816 : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have h_step_49251 : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have h_step_40367 : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right h_step_40367 (mul_nonneg h_step_23845.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have h_step_6837 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right h_step_23845.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.fld_1432 (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * aux_sym_9065 + 10) := div_pos (by linarith) (pow_pos h_step_23845 _)
  have h_step_38790 : 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 30 * Θ ^ (4 * aux_sym_9065 + 10) / h := by
    calc 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * aux_sym_9065 + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.fld_360
      _ = 30 * Θ ^ (4 * aux_sym_9065 + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * aux_sym_9065 + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have h_step_14812 : Θ ^ (4 * aux_sym_9065 + 11) ≤ sc.T := F.fld_748 _ (by omega)
    calc Θ ^ (4 * aux_sym_9065 + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right h_step_14812 aux_sym_8602
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left aux_sym_4786.le (pow_pos aux_sym_4786 3) aux_sym_9278
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have h_step_52051 : Θ * (30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left h_step_38790 h_step_23845.le
    have a2 : Θ * (30 * Θ ^ (4 * aux_sym_9065 + 10) / h) = 30 * (Θ ^ (4 * aux_sym_9065 + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have aux_sym_9449 : 0 ≤ 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.aux_sym_9794 (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) by positivity)
  have h_step_46242 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add h_step_23845]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_step_36657 (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg h_step_23845.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.aux_sym_4997
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h_step_36657)) (one_le_pow₀ h_step_36657)
  have aux_sym_6640 : (1 : ℝ) ≤ (aux_sym_3824 aux_sym_9065 Θ : ℝ) := le_trans hX1 F.aux_sym_4204
  have h_step_33949 : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 * Θ = Θ ^ (4 * aux_sym_9065 + 21) := by ring
    have h1 : Θ ^ (4 * aux_sym_9065 + 21) ≤ sc.T := F.fld_748 _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20)
    linarith [F.aux_sym_5500]
  have h_step_3503 : 0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ : ℝ) := Real.log_nonneg aux_sym_6640
  have h_step_46533 : Real.log (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) h_step_33949
  have hAU : (L.sum : ℝ) * (Real.log (aux_sym_3824 aux_sym_9065 Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.aux_sym_9794 (show 0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have aux_sym_838 := mul_le_mul_of_nonneg_left h_step_46533 h_step_23845.le
    have aux_sym_2364 := mul_le_mul_of_nonneg_left h_step_10141 h_step_23845.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.fld_748 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg h_step_23845.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul h_step_23845.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have h_step_8394 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_12492 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg h_step_23845.le 4)]
  have h_step_28216 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_52767 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_step_36657 (show 1 ≤ 4 by norm_num)
  have h_step_28841 : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have h_step_53274 : 6 * Θ ≤ Θ ^ 2 := by linarith
  have h_step_48058 : 0 ≤ Θ ^ 3 := pow_nonneg h_step_23845.le 3
  have hU := H.aux_sym_9825
  have h_step_12961 := mul_le_mul_of_nonneg_left aux_sym_7560 (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have h_step_48093 : ((70 : ℝ) + aux_sym_9065) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + aux_sym_9065 ≤ c by omega)) h_step_31917) F.log_fld_2
  have h_step_259 : ((aux_sym_2847 : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show aux_sym_2847 + 30 ≤ c by omega)) h_step_31917) F.log_fld_2
  have h_step_52864 : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) h_step_31917) F.log_fld_2
  have hlo := H.lo_le
  have h_step_54627 : 0 ≤ lo := le_trans H.fld_1283 H.aux_sym_4154
  have h_step_6475 : 0 ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have hG : 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) * aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) ≤ 2 ^ G := by
    have aux_sym_6142 : (0 : ℝ) < (aux_sym_3824 aux_sym_9065 Θ : ℝ) := by linarith
    calc 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) * aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) ≤ 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) * (2 ^ G / (2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold aux_sym_5761; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, h_step_54353, h_step_37854, hy0, by positivity, by positivity, ?_, h_step_6475,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg h_step_23845.le 4) aux_sym_9065)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.fld_2681.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) h_step_6475)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + aux_sym_9065 by positivity) h_step_31917
    have := pow_nonneg h_step_23845.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ aux_sym_2847 + 30 by positivity) h_step_31917
    linarith
  · linarith [mul_nonneg aux_sym_8602 aux_sym_7333]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.fld_2820 s hs
      have := mul_le_mul_of_nonneg_left aux_sym_7560 (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end aux_sym_10207.AuxNs5455.AuxNs2853
