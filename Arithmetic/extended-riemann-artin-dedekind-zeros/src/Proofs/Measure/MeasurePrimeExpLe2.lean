module
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Measure.MeasureZmodPrimeNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_5838
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem le_of_exp_lem_24 {ce c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h η : ℝ} (hS : aux_sym_10207.AuxNs4777.LogStruct9 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (aux_sym_6142 : Real.exp (-(k₀ * η)) ≤ sc.T) (aux_sym_6640 : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (h_step_27655 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    aux_sym_4585 c' sc (AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁) sc.T ∧
      ((AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have h_step_36435 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_36435 aux_sym_9572
  have hp := Real.exp_pos (k₀ * η)
  have h_step_37287 : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans aux_sym_6640) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 aux_sym_4786.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left aux_sym_4786.le h_step_36435) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have h_step_38957 : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at aux_sym_6142
      have := mul_le_mul_of_nonneg_left aux_sym_6142 hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have h_step_45916 : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have aux_sym_5406 : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ h_step_45916 h_step_37287 c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.fld_1650, ?_, hS.aux_sym_3345⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact h_step_27655
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
        _ ≤ h := hS.fld_2143
        _ ≤ _ := h_step_38957
    exact le_of_mul_le_mul_right e1 aux_sym_4786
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

theorem aux_sym_8401 (hH : expNnrealDef_4) : ∃ h_step_47002 : ℕ, ∀ ce : ℕ, h_step_47002 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    aux_sym_10207.AuxNs4777.LogStruct9 ce c B x sc h → aux_sym_7357.auxDef_12108 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    AuxNs2680 w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem hH
  refine ⟨aux_sym_6769, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨2 * (cF + aux_sym_6769) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS h_step_50137 hη aux_sym_600 hk hq₀ h_step_26731 aux_sym_4200 aux_sym_6142 hτ aux_sym_6640 hK hm hlo hU
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 c) hS.fld_2143
  have h_step_30075 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have h_step_27655 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨h_step_8023, h_step_52251⟩ := le_of_exp_lem_24 hS hh hη aux_sym_600 hk aux_sym_6142 aux_sym_6640 hK h_step_27655 (c' := cF) (by omega)
  obtain ⟨h_step_28534, aux_sym_1388⟩ := le_of_exp_lem_24 hS hh hη aux_sym_600 hk aux_sym_6142 aux_sym_6640 hK h_step_27655 (c' := aux_sym_6769) (by omega)
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_36435 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_36435 aux_sym_9572
  obtain ⟨aux_sym_7730, h_step_50477⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_40926 : sc.lo ≤ sc.Y := ((sc.aux_sym_7862 aux_sym_7730 h_step_50477).1).trans (sc.aux_sym_7862 aux_sym_7730 h_step_50477).2
  have h_step_11548 : (h * sc.T) ^ c ≤ sc.lo := hS.aux_sym_4805
  have h_step_40752 : 1 ≤ sc.Y := ((one_le_pow₀ h_step_17128).trans h_step_11548).trans h_step_40926
  have h_step_33655 : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, h_step_22516, h_step_23016, h_step_3053⟩ := AuxNs5409.aux_ne_zero_lem_597 P hP hh hη aux_sym_600
  have h_step_17038 : AuxNs5949 sc.n (P.aux_sym_3831 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ h_step_18382 h_step_7095 => ?_, fun q _ hqz h_step_51167 => ?_⟩
  · have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have h_step_30366 : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos h_step_33655 _), ← Real.exp_log h_step_17208]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + aux_sym_6769) + 2) h_step_8625]
    have h_step_45884 : ((AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, h_step_36290, -⟩ := h_step_8023
      have e1 : ((AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := h_step_36290
      nlinarith
    refine hF w sc _ h_step_8023 h_step_52251 hS.aux_sym_3761 hτ (P.aux_sym_3831 h η) Q h_step_17038 h_step_23016 h_step_22516 ?_ (by linarith)
    calc sc.Y ^ sc.n * ((AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left h_step_45884 (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := h_step_30366
  · have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, h_step_28534⟩ aux_sym_1388 q₀ hq₀ h_step_26731 0 (AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁).K
      (by simp) ?_ (P.aux_sym_3831 h η) m hm hst h_step_22516 h_step_23016 h_step_3053 q ?_ (by linarith)
    · rw [hS.aux_sym_3761]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact aux_sym_4200
    · have h_step_36020 : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ aux_sym_6769), ← Real.exp_log aux_sym_2439]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (aux_sym_6769 : ℝ) ≤ 2 * (cF + aux_sym_6769) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem exp_log_le_lem_124 (hH : expNnrealDef_4) : ∃ h_step_47002 : ℕ, ∀ ce : ℕ, h_step_47002 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    aux_sym_10207.AuxNs4777.LogStruct9 ce c B x sc h → aux_sym_7357.auxDef_12108 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    AuxNs2680 w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨h_step_47002, h1⟩ := aux_sym_8401 hH
  refine ⟨h_step_47002, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS h_step_50137 hη aux_sym_600 hk aux_sym_4200 aux_sym_6142 hτ aux_sym_6640 hK hm hlo hU
  have hT := sc.aux_sym_5686
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS h_step_50137 hη aux_sym_600 hk (by norm_num)
    (by push_cast; linarith) h5 aux_sym_6142 hτ aux_sym_6640 hK hm hlo hU
  simpa using this

end aux_sym_10207.aux_sym_5838
