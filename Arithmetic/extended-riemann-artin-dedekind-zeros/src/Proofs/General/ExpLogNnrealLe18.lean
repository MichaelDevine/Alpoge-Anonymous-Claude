module
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

namespace ExpLogNs17

theorem aux_le_lem_2176 {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem aux_le_lem_77 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem aux_sym_4968 {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (h_step_21851 : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have aux_sym_5417 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, aux_sym_5417, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 h_step_21851
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end ExpLogNs17

theorem exp_log_le_lem_111 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (h_step_39495 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ h_step_39495) ∧
      (C ≤ h_step_52831) ∧
      ((x ^ (-A₁))⁻¹ ≤ h_step_52831) ∧
      (side * Real.log 2 ≤ h_step_52831) ∧
      (h_step_39495 ^ C * (N₀ * κ : ℕ) ≤ h_step_52831) ∧
      (Real.exp (-(k₀ * η)) ≤ h_step_9651) ∧
      (h_step_9651 ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ h_step_9651) ∧
      (h_step_52831 ^ C ≤ h_step_9651) ∧
      (Real.exp (-(k₀ * η)) ≤ h_step_42305) ∧
      (eq₂ * Real.log 2 ≤ h_step_42305) ∧
      (h_step_9651 ^ C * N' ≤ h_step_42305) ∧
      ((10 * (h_step_9651 ^ C * N') + h_step_42305 ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun aux_sym_4323 _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have h_step_6518 : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h_step_33887, h12, h23, aux_sym_4030, -, h_step_20780, -, h_step_9480, -, -, -, -, -, h_step_51285, -, -, -, -, h_step_37224, -⟩ :=
    hx₀ x hx0 η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
  have hxpos : 0 < x := by linarith
  have h_step_49748 : 100 ≤ h_step_39495 := h_step_6518.trans h_step_33887
  have h_step_29202 : 100 ≤ h_step_52831 := h_step_49748.trans h12
  have h_step_3852 : 100 ≤ h_step_9651 := h_step_29202.trans h23
  have h_step_54390 : 0 < h_step_39495 := by linarith
  have h_step_31463 : 0 < h_step_9651 := by linarith
  have hA₁ : 20 ≤ A₁ := h0.fld_131
  have hC : 1 ≤ C := h0.fld_1604
  have hK : C + 2 * A₁ + 30 ≤ (aux_sym_2730 C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [aux_sym_2730]
    push_cast
    linarith
  have e2 : h_step_52831 = h_step_39495 ^ aux_sym_2730 C A₁ := by rw [hw.fld_45, hw.fld_725, auxDef_12874]
  have aux_sym_7858 : h_step_9651 = h_step_52831 ^ aux_sym_2730 C A₁ := by rw [hw.fld_1371, hw.fld_45, aux_sym_6284]
  have aux_sym_755 : h_step_42305 = h_step_9651 ^ (30 * aux_sym_2730 C A₁) := by rw [hw.fld_616, hw.fld_1371, auxDef_10750]
  have h_step_11388 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_33162 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_45144 : (side : ℝ) * Real.log 2 ≤ h_step_39495 := by
    have := mul_le_mul_of_nonneg_left h_step_11388 (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have h_step_31004 : eq₂ ≤ side := by rw [hw.fld_2354]; exact (Nat.sub_le _ _).trans heq
  have aux_sym_9897 : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ h_step_39495 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h_step_33162).trans h_step_45144
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have h_step_53165 : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.fld_690, aux_sym_10288, hy]
    exact Nat.le_ceil _
  have h_step_12081 : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.fld_690, aux_sym_10288, hy]
    exact ExpLogNs17.aux_le_lem_77 (by nlinarith)
  have h_step_19293 : h_step_39495 ^ 25 ≤ N₀ := by
    rw [hw.fld_74, aux_decl_457, ← hw.fld_725]
    exact Nat.le_ceil _
  have h_step_23596 : 1 ≤ h_step_39495 ^ 25 := one_le_pow₀ (by linarith)
  have h_step_26681 : (N₀ : ℝ) ≤ 2 * h_step_39495 ^ 25 := by
    rw [hw.fld_74, aux_decl_457, ← hw.fld_725]
    exact ExpLogNs17.aux_le_lem_77 h_step_23596
  have h_step_8571 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_9480
  have h_step_4655 : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have h_step_48304 : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_step_4655]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_step_39725 : h_step_39495 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_step_4655]
    exact h_step_19293.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_8571)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ h_step_52831 := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.fld_2507
  have h_step_21851 : η ≤ 1 :=
    h0.fld_1681.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have aux_sym_4200 : Real.exp (-(k₀ * η)) ≤ h_step_9651 := by
    have := ExpLogNs17.aux_sym_4968 (by linarith) hη h_step_21851 hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ h_step_39495 ^ A₁ := Real.rpow_le_rpow hxpos.le h_step_33887 (by linarith)
  have h_step_54074 : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have aux_sym_6589 : 0 ≤ h_step_39495 ^ C := Real.rpow_nonneg h_step_54390.le _
  have hw' : 0 ≤ h_step_39495 ^ A₁ := Real.rpow_nonneg h_step_54390.le _
  have h_step_55264 : (κ : ℝ) ≤ 2 * (h_step_39495 ^ A₁ * h_step_39495 ^ A₁) := by
    have := pow_le_pow_left₀ h_step_54074 hu 2
    rw [sq (h_step_39495 ^ A₁)] at this
    linarith
  have aux_sym_10106 : h_step_39495 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ h_step_52831 := by
    have aux_sym_5406 : h_step_39495 ^ (C + A₁ + A₁ + 27) = h_step_39495 ^ C * h_step_39495 ^ A₁ * h_step_39495 ^ A₁ * h_step_39495 ^ (27 : ℕ) := by
      rw [Real.rpow_add h_step_54390, Real.rpow_add h_step_54390, Real.rpow_add h_step_54390,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_step_6129 : (4 : ℝ) ≤ h_step_39495 ^ 2 := by nlinarith
    have aux_sym_8200 : (N₀ : ℝ) * κ ≤ (2 * h_step_39495 ^ 25) * (2 * (h_step_39495 ^ A₁ * h_step_39495 ^ A₁)) :=
      mul_le_mul h_step_26681 h_step_55264 (Nat.cast_nonneg _) (by linarith)
    rw [h_step_4655, e2]
    calc h_step_39495 ^ C * ((N₀ : ℝ) * κ) ≤ h_step_39495 ^ C * ((2 * h_step_39495 ^ 25) * (2 * (h_step_39495 ^ A₁ * h_step_39495 ^ A₁))) :=
          mul_le_mul_of_nonneg_left aux_sym_8200 aux_sym_6589
      _ = 4 * (h_step_39495 ^ 25 * (h_step_39495 ^ C * h_step_39495 ^ A₁ * h_step_39495 ^ A₁)) := by ring
      _ ≤ h_step_39495 ^ 2 * (h_step_39495 ^ 25 * (h_step_39495 ^ C * h_step_39495 ^ A₁ * h_step_39495 ^ A₁)) :=
          mul_le_mul_of_nonneg_right h_step_6129
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg aux_sym_6589 hw') hw'))
      _ = h_step_39495 ^ (C + A₁ + A₁ + 27) := by rw [aux_sym_5406]; ring
      _ ≤ h_step_39495 ^ aux_sym_2730 C A₁ := ExpLogNs17.aux_le_lem_2176 (by linarith) (by linarith)
  have h_step_50434 : h_step_9651 ^ (25 * C) ≤ N' := by
    rw [hw.fld_2330, aux_decl_242, ← hw.fld_1371]
    exact Nat.le_ceil _
  have h_step_24191 : 1 ≤ h_step_9651 ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * h_step_9651 ^ (25 * C) := by
    rw [hw.fld_2330, aux_decl_242, ← hw.fld_1371]
    exact ExpLogNs17.aux_le_lem_77 h_step_24191
  have h13 : h_step_9651 ^ C * N' ≤ h_step_42305 := by
    have h_step_38136 : 0 ≤ h_step_9651 ^ C := Real.rpow_nonneg h_step_31463.le _
    have aux_sym_5406 : h_step_9651 ^ (1 + C + 25 * C) = h_step_9651 * (h_step_9651 ^ C * h_step_9651 ^ (25 * C)) := by
      rw [Real.rpow_add h_step_31463, Real.rpow_add h_step_31463, Real.rpow_one]
      ring
    rw [aux_sym_755]
    calc h_step_9651 ^ C * (N' : ℝ) ≤ h_step_9651 ^ C * (2 * h_step_9651 ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le h_step_38136
      _ = 2 * (h_step_9651 ^ C * h_step_9651 ^ (25 * C)) := by ring
      _ ≤ h_step_9651 * (h_step_9651 ^ C * h_step_9651 ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h_step_38136 (by linarith))
      _ = h_step_9651 ^ (1 + C + 25 * C) := aux_sym_5406.symm
      _ ≤ h_step_9651 ^ (30 * aux_sym_2730 C A₁) := ExpLogNs17.aux_le_lem_2176 (by linarith) (by push_cast; linarith)
  have h_step_24143 : (10 * (h_step_9651 ^ C * N') + h_step_42305 ^ C) ^ 2 ≤ N'' := by
    rw [hw.fld_1597, aux_sym_6544, ← hw.fld_2330, ← hw.fld_1371, ← hw.fld_616]
    exact Nat.le_ceil _
  have h_step_42554 : h_step_52831 ^ C ≤ h_step_9651 := by
    rw [aux_sym_7858]
    exact ExpLogNs17.aux_le_lem_2176 (by linarith only [h_step_29202]) (by linarith only [hK, hA₁])
  exact ⟨h_step_39725, h_step_45144, h_step_37224.trans (h_step_33887.trans h12), h4, h_step_45144.trans h12, aux_sym_10106, aux_sym_4200, h_step_50434,
    (aux_sym_9897 eq' heq).trans (h12.trans h23), h_step_42554, aux_sym_4200.trans aux_sym_4030,
    (aux_sym_9897 eq₂ h_step_31004).trans (h12.trans (h23.trans aux_sym_4030)), h13, h_step_24143⟩

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
