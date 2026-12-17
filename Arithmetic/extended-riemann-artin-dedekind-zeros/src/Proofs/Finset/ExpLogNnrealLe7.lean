module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodPrimeNeZero
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Finset.ExpLogNnrealLe6
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.ExpLogNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem log_le_lem_740 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (M m q₃ : ℕ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : aux_sym_2427, P.AuxNs149 m 0 (logDef_54 η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : ZmodDistLogStruct2 w sc Q (P.aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η))) := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem hH
  refine ⟨aux_sym_6769, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨max (max aux_sym_6769 cF) 2, fun c hc => ?_⟩
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have aux_sym_514 : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm h_step_19041 P hP
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hS.fld_2143
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_25833 := hSt.aux_sym_10092
  have h_step_45079 := hSt.aux_sym_6187
  have h_step_5704 : η ≤ 1 / 50 := h_step_45079.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := sc.aux_le_lem_6323
  have h_step_16016 := hSt.ge
  have aux_sym_7601 : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) aux_sym_514).trans hSt.pow_le
    nlinarith
  have h_step_18832 : 0 ≤ logDef_54 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) h_step_25833.le)
  have h_step_41604 : ((logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (logDef_54 η).toNat with h_step_23840
  have h_step_51392 : (K : ℤ) = logDef_54 η := Int.toNat_of_nonneg h_step_18832
  have h_step_11496 : (K : ℝ) = ((logDef_54 η : ℤ) : ℝ) := by rw [← h_step_51392]; norm_cast
  have h_step_25110 : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have h_step_1865 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have h_step_2236 : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta h_step_1865
    nlinarith
  have h_step_27655 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right h_step_41604 h_step_25833
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [h_step_11496]; linarith
  have h_step_6934 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_step_30179 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have h_step_34463 : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_step_27655
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : aux_sym_6503 := ⟨h, η, K, aux_sym_8602, h_step_25833, h_step_5704⟩
  have hW : aux_sym_4585 c sc g sc.T :=
    ⟨h_step_2236, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.aux_sym_5686], hS.fld_2143, hS.aux_sym_4805, hS.fld_1990,
      hS.fld_1650, hS.thin, hS.aux_sym_3345⟩
  have hon : g.AuxNs4445 (P.aux_sym_3831 h η) := aux_sym_2427.aux_lem_25197 hP g le_rfl h_step_51392.ge
  have h_step_22516 : ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
    intro j μ; unfold aux_sym_2427.aux_sym_3831; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ h_step_28002 => ?_, fun Q _ hQ h_step_28002 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ aux_sym_6769)⁻¹ := by
      rw [hS.aux_sym_3761]; exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hce)
    have h_step_5876 : AuxNs1240 aux_sym_6769 sc g := ⟨⟨heC, hS.fld_2017⟩, aux_sym_9833.AuxNs3631.aux_lem_15531 hW h_step_43568⟩
    have aux_sym_1388 : (g.β * sc.T) ^ aux_sym_6769 ≤ sc.G := (pow_le_pow_right₀ h_step_36435 h_step_43568).trans hS.fld_2759
    have h_step_19585 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have h_step_13065 : ∀ j μ, P.aux_sym_3831 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.aux_sym_2084 i := by
      intro j μ aux_sym_8036
      by_contra hno
      apply aux_sym_8036
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ aux_sym_6769 ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ aux_sym_6769 ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) aux_sym_6769).trans (pow_le_pow_right₀ h_step_36435 h_step_43568)
      have h3 : (2 : ℝ) ^ m * sc.T ^ aux_sym_6769 ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos aux_sym_4786 _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g h_step_5876 aux_sym_1388 2 Nat.prime_two (by push_cast; linarith [sc.aux_sym_5686]) 0 K
      (Nat.zero_add K).le h_step_19585 (P.aux_sym_3831 h η) m hmN (aux_sym_2427.aux_lem_32991 hP h η) h_step_22516 hon
      h_step_13065 Q hq (h_step_28002.trans aux_sym_7601)
  · have h_step_3039 : P.AuxNs149 sc.n 0 (logDef_54 η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have h_step_52251 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_step_36435 hcF).trans hS.fld_2759
    have h_step_37999 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (aux_sym_9833.AuxNs3631.aux_lem_15531 hW hcF) h_step_52251 hS.aux_sym_3761 hS.fld_2017 (P.aux_sym_3831 h η) Q
      (aux_sym_2427.aux_lem_32991 h_step_3039 h η) hon h_step_22516 h_step_37999 h_step_28002

end aux_sym_10207.AuxNs259.aux_sym_6797.ExpLogNs2
