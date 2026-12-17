module

public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Measure.MeasureZmodPrimeNeZero
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs5455

theorem le_of_exp_lem_17 {ce c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h η : ℝ} (hS : aux_sym_10207.AuxNs4777.LogStruct9 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (aux_sym_6640 : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    aux_sym_4585 c' sc (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 k₁) sc.T ∧
      ((aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_step_36435 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_36435 aux_sym_9572
  have hcc : c' ≤ c := by omega
  have aux_sym_5406 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.fld_1650, ?_, hS.aux_sym_3345⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact aux_sym_6640
  · rw [hβ]
    exact (pow_le_pow_right₀ aux_sym_9572 hcc).trans hS.fld_2143
  · rw [hβ]
    exact aux_sym_5406.trans hS.aux_sym_4805
  · rw [hβ]
    exact aux_sym_5406.trans hS.fld_1990
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcc)
    gcongr
  · rw [hβ]
    exact aux_sym_5406.trans hS.fld_2759

theorem exp_le_lem_65 {sc : AuxStruct286} {η : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (h_step_39700 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ logDef_54 η ∧ ((logDef_54 η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((logDef_54 η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((logDef_54 η : ℝ) * η) ≤ sc.T := by
  have hT := sc.aux_sym_5686
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have aux_sym_7560 : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (logDef_54 η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ logDef_54 η := by
    unfold logDef_54
    exact Int.ceil_nonneg hc0
  have aux_sym_2075 : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have aux_sym_8200 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (logDef_54 η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have aux_sym_4200 : Real.exp ((logDef_54 η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((logDef_54 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem log_le_lem_811 (hH : expNnrealDef_4) : ∃ aux_sym_6769 : ℕ, ∀ ce : ℕ, aux_sym_6769 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (P : aux_sym_2427),
    aux_sym_10207.AuxNs4777.LogStruct9 ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.AuxNs149 m 0 (logDef_54 η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : aux_sym_10207.ZmodDistLogStruct2 w sc q (P.aux_sym_3831 h η), aux_sym_10207.aux_sym_7357.ZmodNnrealStruct ζ := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem hH
  refine ⟨aux_sym_6769, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨2 * (cF + aux_sym_6769) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη aux_sym_600 h_step_39700 hm hP
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 c) hS.fld_2143
  have h_step_36435 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_36435 aux_sym_9572
  obtain ⟨hw0, h_step_41654, h_step_18489, h_step_23393⟩ := exp_le_lem_65 (sc := sc) hη aux_sym_600 h_step_39700
  obtain ⟨h_step_8023, h_step_52251⟩ := le_of_exp_lem_17 hS hh hη aux_sym_600 hw0 h_step_23393 h_step_41654 (c' := cF) (by omega)
  obtain ⟨h_step_28534, aux_sym_1388⟩ := le_of_exp_lem_17 hS hh hη aux_sym_600 hw0 h_step_23393 h_step_41654 (c' := aux_sym_6769) (by omega)
  have hβ : (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.fld_2017
  obtain ⟨hst, h_step_22516, h_step_23016, h_step_3053⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 P hP hh hη aux_sym_600
  have h_step_17038 : AuxNs5949 sc.n (P.aux_sym_3831 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ h_step_28002 => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ h_step_8023 h_step_52251 hS.aux_sym_3761 hτ (P.aux_sym_3831 h η) Q h_step_17038 h_step_23016 h_step_22516 ?_ h_step_28002
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.aux_sym_3345
      obtain ⟨aux_sym_7730, h_step_50477⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
      have h_step_40926 : sc.lo ≤ sc.Y := ((sc.aux_sym_7862 aux_sym_7730 h_step_50477).1).trans (sc.aux_sym_7862 aux_sym_7730 h_step_50477).2
      have h_step_54627 : 0 ≤ sc.lo := le_trans (by positivity) hS.aux_sym_4805
      exact pow_nonneg (h_step_54627.trans h_step_40926) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, h_step_28534⟩ aux_sym_1388 5 Nat.prime_five (by push_cast; linarith [sc.aux_sym_5686]) 0
      (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).K (by simp) ?_ (P.aux_sym_3831 h η) m hm hst h_step_22516 h_step_23016 h_step_3053 q
      ?_ (by linarith)
    · rw [hS.aux_sym_3761]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
    · show Real.exp ((((logDef_54 η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((logDef_54 η - 0).toNat : ℕ) : ℝ) = (logDef_54 η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact h_step_18489
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)

end aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891
