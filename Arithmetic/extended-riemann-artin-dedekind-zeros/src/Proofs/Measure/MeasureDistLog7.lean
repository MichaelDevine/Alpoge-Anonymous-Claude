module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureDistLogEq5
public import Proofs.Measure.MeasureLogNnreal3
public import Proofs.Finset.LogFinsetSumNeZero
public import Proofs.Measure.MeasureDistNnreal8
public import Proofs.Measure.MeasureLogSqrtLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_9 : Prop :=
  ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc → 1 ≤ h →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    AuxNs243 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (R₀ / (aux_sym_9400 h * aux_sym_3513 β r) + C * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043 + 1))
      ((∑ l, (nnrealDef_89 β r l : ℝ)) * D + C * aux_sym_9400 h * aux_sym_3513 β r * (aux_sym_637 β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (aux_sym_9400 h * aux_sym_3513 β r) + C * (aux_sym_637 β r + 1) ^ 2 * S₁ ^ 6 * Real.log aux_sym_1409)
      (C * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043 + 1 / (aux_sym_9400 h * aux_sym_3513 β r)))

theorem aux_lem_25992 : logSqrtCardDef_9 := by
  obtain ⟨aux_sym_2554, hCf⟩ := LogFinsetNs10.log_sum_lem_2
  refine ⟨10 ^ 40 * (|aux_sym_2554| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ hnum _ h_step_23650 s _ _
    h_step_4520 hlq aux_sym_10234 hR₀ _ hS₁ h_step_48966 h_step_12408 h_step_6475
  have h_step_52609 : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|aux_sym_2554| + 1) := by linarith [abs_nonneg aux_sym_2554]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|aux_sym_2554| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.fld_2639
  have h_step_39528 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_step_8222 : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) := Nat.cast_nonneg _
  have h_step_18911 : (2 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by unfold aux_sym_3513; push_cast; linarith
  have ha : 7 / 5 ≤ aux_sym_9400 h := by unfold aux_sym_9400; linarith
  have aux_sym_799 : 1 ≤ aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by
    have := mul_le_mul ha h_step_18911 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) : ℝ≥0) : ℝ) = aux_sym_9400 h * (aux_sym_3513 β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have h_step_36891 : (1 : ℝ≥0) ≤ Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using aux_sym_799
  have hδ1 := h_step_4520.fld_2776
  have h_step_14824 := h_step_4520.fld_2679
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) h_step_4520.fld_1423
  have h_step_39859 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_step_22724 : 0 ≤ Real.log aux_sym_1409 := Real.log_nonneg (by linarith [h_step_4520.fld_1307])
  have aux_sym_6804 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have h_step_37854 := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have h_step_54353 : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg h_step_37854 h_step_39859
  have hB1 : 1 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_step_30850 : 0 ≤ ∑ l, (nnrealDef_89 β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, aux_sym_5848, hσ1, h_step_23319, h_step_42511, hRS, h_step_36402, h_step_6363, h_step_36291⟩ := MeasureLogNs.log_sqrt_le_lem_78 h_step_52609 h_step_18911 h_step_8222 aux_sym_6804 aux_sym_10234 h_step_12408 h_step_30850
    (MeasureLogNs.sum_le_lem_372 β r) h_step_4520 hS₁ h_step_48966
  have h_step_10817 := MeasureDistNs20.log_sqrt_lem_4 (β := β) h_step_4520 hw1 aux_sym_5848 s.rat
  have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) ≤
      Real.sqrt (((aux_sym_637 β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (aux_sym_4585 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (aux_sym_637 β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (aux_sym_637 β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have h_step_55697 : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg aux_sym_6804 (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) h_step_55697)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg aux_sym_6804 (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1))
    linarith
  have h_step_3829 := fun i : Fin 3 =>
    MeasureLogNs3.log_of_prod_lem h_step_4520 (some (auxDef_8627 i)) q' hr1 hσ1 h_step_23319 hH h_step_42511 hRS h_step_36402 h_step_6363 h_step_10817
  by_cases hX : ∃ X₀ : aux_sym_1797 → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q'), AuxNs2909 X₀
  swap
  · intro X h_step_45997
    exact absurd ⟨X, h_step_45997⟩ hX
  obtain ⟨X₀, h_step_36059⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨aux_sym_9820, hz, hfin, hDz, hdist, h_step_25907⟩ := AuxNs207.dist_le_of_nnreal_lem_11 (k := 3) (by norm_num) aux_injective_lem_52 h_step_36891
    (R₀ := R₀) h_step_3829 (by
      rw [htc]
      linarith [MeasureLogNs.aux_le_lem_1740 (R := R) aux_sym_799 h_step_52609 h_step_8222 hX1 hB1 h_step_6475 hδ1 (by linarith) h_step_36291 hR₀]) X₀ h_step_36059
  have hcp : auxDef_4804 auxDef_8627 ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [auxDef_8627]⟩
  have aux_sym_5952 : 0 ≤ aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * (10 ^ 40 * (|aux_sym_2554| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((aux_sym_637 β r : ℝ) + 1) +
      10 ^ 40 * (|aux_sym_2554| + 1) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have h_step_1575 : (2 : ℝ) ≤ R₀ := by linarith
  have h_step_22291 : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w aux_injective_lem_52 aux_sym_9820 R₀ hz hfin (by norm_num) h_step_22291 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [auxDef_8627]) (fun v => by fin_cases v <;> simp [auxDef_8627])
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * ν +
      (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043 + 6 * h_step_27043)) + 4 := ⟨_, rfl⟩
  have h_step_12390 : 0 ≤ ν := le_trans (by unfold aux_sym_1607; split_ifs; exacts [dist_nonneg, le_rfl]) s.aux_sym_9458
  have hnz : ∀ v, dist (aux_sym_9820 v) 0 ≤ M := by
    intro v
    have h1 : dist (aux_sym_9820 v) (_ • (aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := aux_sym_10020.dist_nnreal_fld (Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ))) 0
      ((aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)).Y X₀)
    rw [aux_sym_10020.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have aux_sym_10106 : aux_sym_1607 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)) =
        dist ((aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)).Y X₀) 0 := aux_eq_lem_14495 _ X₀ h_step_36059
    have h3 : aux_sym_1607 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)) ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * ν :=
      (MeasureLogNs.aux_le_lem_2403 hr1 _ q' _).trans ((MeasureDistNs20.sqrt_le_lem_42 (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.aux_sym_9458 (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (aux_sym_9820 v)
      ((Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ))) • (aux_sym_9018 (β := β) (some (auxDef_8627 v)) q' (aux_decl_291 (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [aux_sym_10106] at h5
    rw [h_step_20107]
    linarith
  have aux_sym_7333 : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have h_step_34918 : ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => aux_sym_2804 (aux_sym_9820 v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (aux_sym_9820 v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have h_step_22617 : 0 ≤ ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_49945 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (aux_sym_9820 v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at h_step_49945
  have h_step_26582 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have aux_sym_2854 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have h_step_34176 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have aux_sym_4302 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have h_step_48459 : 0 ≤ S₁ ^ 6 * Real.log aux_sym_1409 := mul_nonneg (by positivity) h_step_22724
  have key := MeasureLogNs.log_le_lem_496 (t := aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) (r' := (aux_sym_637 β r : ℝ))
    (aux_sym_3200 := (∑ l, (nnrealDef_89 β r l : ℝ)) * D) (aux_sym_5128 := S₁ ^ 6 * Real.log aux_sym_1409) (by norm_num) aux_sym_799 le_rfl hB1
    (Real.sq_sqrt (by linarith)) h_step_12390 h_step_6475 hδ1 h_step_1575 h_step_48459 h_step_26582 aux_sym_2854 h_step_34176 aux_sym_4302 h_step_22617 aux_sym_7333 h_step_20107.le h_step_34918
    (by linarith) hF
  have aux_sym_7610 : auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y) = AuxNs207.aux_sym_5632 aux_injective_lem_52 (0, 1)
      (Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ))) R₀ (fun i => aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y)) :=
    rfl
  rw [aux_sym_7610]
  have hc := h_step_25907 (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have h_step_1106 : 0 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o := mul_nonneg (by linarith) h_step_6475
  have h1t : 0 ≤ 1 / (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) := by positivity
  refine aux_lem_32701 hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) aux_sym_799
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|aux_sym_2554| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043 + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) = 10 * (1 / (aux_sym_9400 h * (aux_sym_3513 β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|aux_sym_2554| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043 + 1 / (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) by linarith)
    linarith

end aux_sym_10207.AuxNs200
