module
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

private theorem of_log_lem_39 {c aux_sym_4323 : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (h_step_19795 : p * c ≤ aux_sym_4323) (hT : x ^ aux_sym_4323 ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (h_step_25833 : 0 < η) (h_step_52513 : η ≤ x ^ (-(4 : ℝ)))
    (h_step_55190 : n * Real.log Y ≤ Θ) (h_step_36435 : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    AuxNs4950 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, h_step_55190, h_step_36435, h_step_25833, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (aux_sym_4323 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h_step_19795
      _ = x ^ aux_sym_4323 := Real.rpow_natCast x aux_sym_4323
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_step_28230 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at h_step_52513
    calc η ≤ (x ^ 4)⁻¹ := h_step_52513
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) h_step_28230
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem aux_le_lem_81 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (AuxNs4950 c h_step_39495 T h Y η n (L * (m + 1))) ∧
      (AuxNs4950 c h_step_52831 T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (AuxNs4950 c h_step_9651 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (AuxNs4950 c h_step_42305 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈aux_sym_7430 C A₁ a * c⌉₊ + 1, fun aux_sym_4323 h_step_19795 B => ?_⟩
  by_cases aux_sym_4395 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.fld_2641 aux_sym_4395⟩
  obtain ⟨x₁, hx₁⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := log_le_lem_563 (|B| + 2) ϑ aux_sym_4395
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_6518 : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have h_step_7377 : 1 ≤ x := by linarith
  obtain ⟨f1, h_step_49911, h_step_49662, h_step_52652, h_step_44337, -, -, -, -, -, -, -, h_step_3385, -, h_step_32986, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
  obtain ⟨aux_sym_6523, h_step_55577, h_step_2246⟩ := hx₂ x hx2
  have h_step_39448 : aux_sym_7430 C A₁ a * c ≤ aux_sym_4323 := by
    have h1 : aux_sym_7430 C A₁ a * c ≤ (⌈aux_sym_7430 C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈aux_sym_7430 C A₁ a * c⌉₊ : ℝ) ≤ aux_sym_4323 := by exact_mod_cast le_trans (Nat.le_succ _) h_step_19795
    linarith
  have h_step_15605 : (1 : ℝ) ≤ aux_sym_4323 := by exact_mod_cast le_trans (Nat.le_add_left 1 _) h_step_19795
  have aux_sym_7560 : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have h_step_17229 : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow h_step_7377 (by norm_num)
  have h_step_27671 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg h_step_17229 (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have h_step_12468 : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left h_step_27671 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have h_step_52812 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left h_step_12468 (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := h_step_2246
  have h_step_24503 : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) h_step_17229) hp1) h_step_52812
  have h_step_45557 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_step_17229
  have h_step_55190 : (n : ℝ) * Real.log Y ≤ x := by
    have h_step_16421 : 0 ≤ Real.log Y := Real.log_nonneg hW.fld_19
    have h_step_5984 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_fld_51 h_step_45557
    exact le_trans (mul_le_mul h0.aux_sym_9024 h_step_5984 h_step_16421 (Real.rpow_nonneg hx0 _)) h_step_52812
  have h_step_36435 : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ aux_sym_4323 * Real.log (h * T) := le_mul_of_one_le_left hpos.le h_step_15605
      linarith [hW.log_fld_17]
  have h_step_41586 : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have h_step_25833 : 0 < η := lt_of_lt_of_le h_step_41586 h0.fld_2507
  have h_step_11120 : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ h_step_41586 h0.fld_2507
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have aux_sym_10106 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.fld_2754]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.aux_sym_2600
    linarith
  have aux_sym_4153 : a + 1 ≤ aux_decl_362 a := by unfold aux_decl_362; linarith [le_max_left a 4]
  have h_step_33918 : 6 ≤ aux_decl_362 a := by unfold aux_decl_362; linarith [le_max_right a 4]
  have h_step_36657 : h_step_39495 = x ^ aux_decl_362 a := by rw [hw.fld_725]; rfl
  have h_step_8675 : h_step_52831 = h_step_39495 ^ aux_sym_2730 C A₁ := by rw [hw.fld_45, hw.fld_725]; rfl
  have h_step_7507 : h_step_9651 = h_step_52831 ^ aux_sym_2730 C A₁ := by rw [hw.fld_1371, hw.fld_45]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ aux_sym_2730 C A₁ := by unfold aux_sym_2730; omega
  have hK2 : 2 ≤ aux_sym_2730 C A₁ := by unfold aux_sym_2730; omega
  have h_step_22568 : 100 ≤ h_step_39495 := by linarith
  have h_step_11765 : 0 ≤ h_step_39495 := by linarith
  have h_step_14434 : x ^ a ≤ h_step_39495 := by
    rw [h_step_36657]; exact Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith)
  have h_step_12502 : x ^ a * x ≤ h_step_39495 := by
    rw [h_step_36657, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le h_step_7377 aux_sym_4153
  have aux_sym_6804 : (N₀ : ℝ) ≤ h_step_39495 ^ 26 := by
    have hN : N₀ = ⌈h_step_39495 ^ 25⌉₊ := by rw [hw.fld_74, hw.fld_725]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg h_step_11765 25)
    have hp : 1 ≤ h_step_39495 ^ 25 := one_le_pow₀ (by linarith)
    have h_step_40367 := mul_le_mul_of_nonneg_left h_step_22568 (by linarith : (0 : ℝ) ≤ h_step_39495 ^ 25)
    have h_step_27729 : h_step_39495 ^ 26 = h_step_39495 ^ 25 * h_step_39495 := pow_succ h_step_39495 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ h_step_39495 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.fld_690]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have h_step_37854 : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have h_step_30459 : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow h_step_7377 (by linarith [h0.fld_131])
    have hy : x ^ A₁ ≤ h_step_39495 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (aux_decl_362 a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le h_step_7377
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ aux_decl_362 a - 1) h_step_37854,
                (by ring : aux_decl_362 a * ⌈A₁⌉₊ = (aux_decl_362 a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ aux_decl_362 a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = h_step_39495 ^ ⌈A₁⌉₊ := by rw [h_step_36657]
    have hy2 : (x ^ A₁) ^ 2 ≤ (h_step_39495 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (h_step_39495 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have h_step_40367 := mul_le_mul_of_nonneg_left h_step_22568 hP0
    have h_step_27134 : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : h_step_39495 ^ (2 * ⌈A₁⌉₊ + 1) = (h_step_39495 ^ ⌈A₁⌉₊) ^ 2 * h_step_39495 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ h_step_39495 :=
    le_trans (mul_le_mul h0.fld_1412 hr (by positivity) (Real.rpow_nonneg hx0 _)) h_step_12502
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ h_step_52831 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ h_step_39495 * h_step_39495 ^ 26 * h_step_39495 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr aux_sym_6804 (by positivity) h_step_11765) hκ (by positivity)
            (mul_nonneg h_step_11765 (pow_nonneg h_step_11765 _))
      _ = h_step_39495 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ h_step_39495 ^ aux_sym_2730 C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = h_step_52831 := h_step_8675.symm
  have h_step_42797 : 1 ≤ h_step_52831 := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_step_9651 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_step_52831 * h_step_52831 :=
          mul_le_mul hM2 (hr.trans (f1.trans h_step_49911)) (by positivity) (by linarith)
      _ = h_step_52831 ^ 2 := by ring
      _ ≤ h_step_52831 ^ aux_sym_2730 C A₁ := pow_le_pow_right₀ h_step_42797 hK2
      _ = h_step_9651 := h_step_7507.symm
  have hP : h_step_42305 ≤ x ^ aux_sym_7430 C A₁ a := h_step_44337
  have h_step_16228 : η⁻¹ ≤ h_step_39495 := h_step_11120.trans h_step_14434
  have h_step_5980 : x ≤ h_step_52831 := f1.trans h_step_49911
  have hx3 : x ≤ h_step_9651 := h_step_5980.trans h_step_49662
  have h_step_28230 : x ≤ h_step_42305 := hx3.trans h_step_52652
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine of_log_lem_39 h_step_6518 f1 (h_step_49911.trans (h_step_49662.trans (h_step_52652.trans hP))) h_step_39448 hW.aux_sym_5686 ?_ h_step_16228 h_step_25833
      h0.fld_1681 (h_step_55190.trans f1) (h_step_36435.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.fld_1412 hm (by positivity) (Real.rpow_nonneg hx0 _)) h_step_12502
  · exact of_log_lem_39 h_step_6518 h_step_5980 (h_step_49662.trans (h_step_52652.trans hP)) h_step_39448 hW.aux_sym_5686 (by exact_mod_cast hM2)
      (h_step_16228.trans h_step_49911) h_step_25833 h0.fld_1681 (h_step_55190.trans h_step_5980) (h_step_36435.trans h_step_5980) hn2
  · exact of_log_lem_39 h_step_6518 hx3 (h_step_52652.trans hP) h_step_39448 hW.aux_sym_5686 (by exact_mod_cast hM3)
      (h_step_16228.trans (h_step_49911.trans h_step_49662)) h_step_25833 h0.fld_1681 (h_step_55190.trans hx3) (h_step_36435.trans hx3) hn2
  · exact of_log_lem_39 h_step_6518 h_step_28230 hP h_step_39448 hW.aux_sym_5686 h_step_3385
      (h_step_16228.trans (h_step_49911.trans (h_step_49662.trans h_step_52652))) h_step_25833 h0.fld_1681 (h_step_55190.trans h_step_28230) (h_step_36435.trans h_step_28230) hn2

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
