module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureIntegralIff4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492.ExpLogNs38

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem log_le_lem_47 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    aux_sym_7357.auxDef_12108 sc ∧ ∀ P : aux_sym_2427, P.AuxNs149 r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : ZmodDistLogStruct2 w sc Q (P.aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_49464 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em hY
  have hS := hY.aux_sym_4392
  have hSt := hY.step
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hS.fld_2143
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_25833 := hSt.aux_sym_10092
  have h_step_45079 := hSt.aux_sym_6187
  have h_step_5704 : η ≤ 1 / 50 := h_step_45079.trans (by norm_num)
  have h_step_16016 := hSt.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_step_8675 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_41210
  have aux_sym_7601 : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_step_10300 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_41210
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have h_step_19766 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.fld_2185
  have aux_sym_4200 := hY.aux_sym_4968
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) aux_sym_4200
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) h_step_25833)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with h_step_23840
  have h_step_51392 : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.fld_2185; omega)
  have h_step_11496 : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [h_step_51392]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have h_step_27655 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [h_step_11496, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil h_step_25833]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_step_6934 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_step_30179 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact h_step_6934
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have h_step_34463 : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr h_step_27655
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right h_step_30179 (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have h_step_15033 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_11120 : η⁻¹ ≤ Θ := hSt.eta
  have aux_sym_7560 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have h_step_2236 : (K : ℝ) ≤ sc.T := by
    have aux_sym_1068 : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ h_step_25833]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [h_step_11496]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul aux_sym_7560 h_step_11120 (inv_nonneg.mpr h_step_25833.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul h_step_15033 h_step_11120 (inv_nonneg.mpr h_step_25833.le) (by linarith)
    linarith
  have h_step_45916 : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos aux_sym_8602 (Real.exp_pos _)
  let aux_sym_8744 : aux_sym_6503 := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, h_step_45916, h_step_25833, h_step_5704⟩
  have h_step_51269 : aux_sym_8744.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ h_step_25833.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right aux_sym_8602.le h1
  have h_step_26951 : h ≤ aux_sym_8744.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left aux_sym_4200 h_step_45916.le
  have h_step_17974 : h ≤ aux_sym_8744.β * sc.T := h_step_26951.trans (mul_le_mul_of_nonneg_left (by linarith) h_step_45916.le)
  have h_step_49283 : sc.T ^ cF ≤ aux_sym_8744.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ aux_sym_8744.β * sc.T := (h1.trans hS.fld_2143).trans h_step_17974
    exact le_of_mul_le_mul_right h2 aux_sym_4786
  have h_step_47522 : (1 : ℝ) ≤ aux_sym_8744.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ aux_sym_9572).trans h_step_49283) aux_sym_9572
  have h_step_3606 : aux_sym_8744.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le
  have aux_sym_5406 : ∀ n : ℕ, n ≤ c → (aux_sym_8744.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) h_step_3606 n).trans (pow_le_pow_right₀ h_step_36435 hn)
  have hW : aux_sym_4585 cF sc aux_sym_8744 sc.T := by
    refine ⟨h_step_2236, h_step_34463.trans (by linarith), h_step_49283, (aux_sym_5406 cF (by omega)).trans hS.aux_sym_4805,
      (aux_sym_5406 cF (by omega)).trans hS.fld_1990, hS.fld_1650, ?_, hS.aux_sym_3345⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (aux_sym_8744.β * sc.T) ^ cF ≤ sc.G := (aux_sym_5406 cF (by omega)).trans hS.fld_2759
  have hτ : aux_sym_8744.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ aux_sym_8744.β := by rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_4786]; exact h_step_17974
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.fld_2550
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have h_step_20624 : ∀ P : aux_sym_2427, P.AuxNs149 r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η)) := by
    intro P hP Q _ hQ h_step_28002
    have h_step_29581 : (P.shift (-k₀)).AuxNs149 r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k aux_sym_8036 => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) aux_sym_8036
      constructor <;> omega
    have hst : (P.shift (-k₀)).aux_sym_3831 (h * Real.exp ((k₀ : ℝ) * η)) η = P.aux_sym_3831 h η := by
      rw [← aux_sym_2427.exp_eq_lem_45 P h_step_45916 h_step_25833 (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : aux_sym_8744.AuxNs4445 (P.aux_sym_3831 h η) := by
      have h1 := aux_sym_2427.aux_lem_25197 h_step_29581 aux_sym_8744 le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from h_step_51392.ge)
      rwa [show aux_sym_8744.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show aux_sym_8744.η = η from rfl, hst] at h1
    have h_step_3039 : P.AuxNs149 sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have h_step_22516 : ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
      intro j μ; unfold aux_sym_2427.aux_sym_3831; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have h_step_33655 : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.aux_le_lem_6323]) _
    have h_step_37999 : sc.Y ^ sc.n * (aux_sym_8744.β * sc.T) ^ cF ≤ Q := by
      have h1 : (aux_sym_8744.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (aux_sym_8744.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) h_step_3606 _) (pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 hcF
      have h2 : sc.Y ^ sc.n * (aux_sym_8744.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((aux_sym_8744.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 h_step_33655
          _ ≤ q₁ := hY.fld_1625
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc aux_sym_8744 hW hG hS.aux_sym_3761 hτ (P.aux_sym_3831 h η) Q (aux_sym_2427.aux_lem_32991 h_step_3039 h η) hon h_step_22516 h_step_37999 h_step_28002
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    refine ⟨?_, hSt.aux_sym_4386.trans h_step_10300, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 h_step_49464
        _ ≤ sc.T := h_step_41210
    · rw [hS.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
  refine ⟨h_step_50137, fun P hP => ⟨fun Q _ hQ h_step_28002 => ?_, fun Q _ hQ h_step_28002 => h_step_20624 P hP Q hQ (h_step_28002.trans h_step_19766)⟩⟩
  obtain ⟨J⟩ := h_step_20624 P hP Q hQ (h_step_28002.trans (aux_sym_7601.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := aux_sym_10207.aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 (h_step_28002.trans h_step_10300) J
  exact ⟨ζ, hζ⟩

end aux_sym_10207.AuxNs259.AuxNs3492.ExpLogNs38
