module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodPrimeLe45
public import Proofs.Metric.ZmodDistLogLe10
public import Proofs.Measure.MeasureZmodPrimeEq40
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs5021

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_18 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 B' X) →
      |aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (X o)))
        (aux_sym_9505 w.A.toAuxStruct53 B')| ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := aux_sym_10207.Filter.AuxNs4755.log_nnreal_le_lem_47 hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_49029 J B' X hBX
  have aux_sym_10764 := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776
    h_step_15686 h_step_33487 Q hQ h_step_49029 J B' X hBX
  clear hF
  obtain ⟨h_step_962, -, h_step_50953⟩ := hE.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_962
  have h_step_16651 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_962
  clear h_step_962
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one aux_sym_9572
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.aux_sym_1209
  have h_step_26633 : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_step_36657 (le_max_right c₀ 4)) hS.fld_748
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.fld_1062
      linarith [hS.r_le]
    have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.fld_2473]
  have aux_sym_6491 : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_17066 : aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (X o)))
      (aux_sym_9505 w.A.toAuxStruct53 B') ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    refine aux_sym_10764.trans (le_trans (le_of_eq ?_) aux_sym_6491)
    simp
  have hAdd : AuxNs2909 (fun o => zmodFinsetDef_12 1 (B' o) (X o)) := hBX.comp of_finset_lem_362
  have h_step_6166 : ∀ α : AuxStruct196 κ m, AuxNs2909 (fun o => zmodFinsetDef_12 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : AuxStruct196 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (aux_lem_30302 _ hs)
  have hB : AuxNs2909 B' := hBX.comp (aux_sym_9833.AuxNs1439.aux_lem_16624 (Equiv.refl _))
  have h_step_14151 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : AuxStruct196 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (h_step_49029 α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (AuxStruct196 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add aux_sym_4786]; norm_num
        have h_step_49391 : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
        nlinarith
  have aux_sym_8976 := w.card_le_of_nnreal_lem_7 J (fun α o => zmodFinsetDef_12 1 (B' o) (X o) α) h_step_6166 B' hB.1 h_step_14151
  have h_step_41736 : 100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    refine le_trans ?_ aux_sym_6491
    have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
    have h_step_39840 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h_step_41701 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg aux_sym_4786.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (h_step_50953.trans_eq h_step_41701) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have h_step_44386 : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      nlinarith [h1, h2]
    have h_step_8675 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_26633
    have hc : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (AuxStruct196 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_step_44386 he0
        _ ≤ 1 := h_step_39840
    calc 100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 aux_sym_4786.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, h_step_17066⟩
  have : -(aux_sym_7357.aux_decl_302 sc 5) ≤ -(100 * (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg h_step_41736
  exact this.trans aux_sym_8976

end aux_sym_10207.Filter.AuxNs5021
