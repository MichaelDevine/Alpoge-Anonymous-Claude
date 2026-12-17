module
public import Proofs.General.LogSqrtNnreal3
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

theorem log_le_lem_825 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1) ≤ aux_sym_2554 * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun aux_sym_4323 h_step_19795 B => ?_⟩
  by_cases aux_sym_4395 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.fld_2641 aux_sym_4395
  obtain ⟨aux_sym_10451, hxF⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  obtain ⟨aux_sym_2846, hxL⟩ := log_le_lem_563 4 ϑ aux_sym_4395
  refine ⟨|aux_sym_10451| + |aux_sym_2846| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 W T h Y E ρ o ε U δ aux_sym_1631
  have h_step_9102 : aux_sym_10451 ≤ x := by linarith [le_abs_self aux_sym_10451, abs_nonneg aux_sym_2846, abs_nonneg aux_sym_10451]
  have h_step_52067 : aux_sym_2846 ≤ x := by linarith [le_abs_self aux_sym_2846, abs_nonneg aux_sym_2846, abs_nonneg aux_sym_10451]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg aux_sym_2846, abs_nonneg aux_sym_10451]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_step_51285, hn1, h_step_27763, -, h_step_37784, h_step_37224, -⟩ :=
    hxF x h_step_9102 η n m L side H0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 W
  obtain ⟨h_step_7659, -, -⟩ := hxL x h_step_52067
  have hx1 : 1 ≤ x := H0.fld_157
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have aux_sym_9197 : 1 ≤ C := H0.fld_1604
  have hcp : 0 < cp := H0.fld_1333
  have aux_sym_9572 : 1 ≤ T := (one_le_pow₀ hx1).trans aux_sym_1631.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_19795 : (3000 : ℝ) ≤ aux_sym_4323 := by exact_mod_cast h_step_19795
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := aux_le_lem_917 (k := 1) (s := 1 / 2000) aux_sym_1631.aux_sym_5686 hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with h_step_24134
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_8625 : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [h_step_24134, Real.log_rpow aux_sym_4786]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_step_31917 : 0 ≤ Real.log T := Real.log_nonneg aux_sym_9572
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have aux_sym_8159 : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left aux_sym_7560 hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left aux_sym_7560 he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul h_step_37224 hnx aux_sym_1930 hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul h_step_37224 (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := aux_le_lem_917 (k := 3) (s := 1 / 1000) aux_sym_1631.aux_sym_5686 hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have h_step_17013 : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have h_step_754 : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left h_step_8625; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := aux_sym_1631.aux_sym_9825
  have h_step_9951 : 0 ≤ C * n := by positivity
  have h_step_2826 : 0 ≤ C * r := by positivity
  have aux_sym_8119 : 0 ≤ side * Real.log 2 := by positivity
  have h_step_16731 : 0 ≤ eq' * Real.log 2 := by positivity
  have aux_sym_446 : 0 ≤ c * Real.log T := by positivity
  have aux_sym_9449 : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h_step_14462 : (1 : ℝ) ≤ n := by
    have h := H0.fld_2754
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 aux_sym_4395.le
    linarith
  have hε := aux_sym_1631.aux_sym_4997
  have h_step_15580 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg aux_sym_1930, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have h_step_13788 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left aux_sym_7560 hs0
    linarith [H0.aux_sym_936]
  have h_step_18726 : 0 ≤ side * Real.log 2 := aux_sym_8119
  have hε0 := aux_sym_1631.fld_412
  have h_step_56121 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.fld_2754]
  have h_step_12059 : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ h_step_18726 hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul h_step_15580 (mul_le_mul_of_nonneg_left h_step_56121 aux_sym_1930) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set aux_sym_7418 : ℝ := E + n ^ 2 with h_step_25290
  have h_step_4308 := aux_sym_1631.fld_807
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ h_step_14462
  have aux_sym_6200 : 1 ≤ aux_sym_7418 := by linarith
  have aux_sym_2439 : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have aux_sym_7472 : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * aux_sym_7418 := by linarith
  have h_step_5343 : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * aux_sym_7418 := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * aux_sym_7418) := mul_le_mul h_step_37784 aux_sym_7472 h_step_5343 (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * aux_sym_7418)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * aux_sym_7418)) = P * aux_sym_7418 := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * aux_sym_7418 := h2.trans h3.le
  have h_step_52964 : (n : ℝ) ^ 2 ≤ aux_sym_7418 := by linarith
  have h_step_49382 : ∀ X K : ℝ, X ≤ K * aux_sym_7418 → aux_sym_3095 C n X ≤ C * (K + 1) * aux_sym_7418 := by
    intro X K hX
    unfold aux_sym_3095
    have : X + n ^ 2 ≤ (K + 1) * aux_sym_7418 := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * aux_sym_7418) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * aux_sym_7418 := by ring
  have hA1 := h_step_49382 _ _ hX1
  have hA2 := h_step_49382 _ _ hA1
  have hfin : C * (aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * aux_sym_7418 := by
    have : aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * aux_sym_7418 := by linarith
    calc C * (aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * aux_sym_7418) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * aux_sym_7418 := by ring
  have h_step_36023 : C * (C * (C * (P + 1) + 1) + 1) ≤ aux_sym_2554 := by
    rw [W.fld_393]
    unfold aux_decl_138
    have h_step_8279 : (0 : ℝ) ≤ aux_sym_10046 C := Nat.cast_nonneg _
    have aux_sym_2909 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ aux_sym_9197 (by norm_num)
    have aux_sym_2752 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ aux_sym_9197 (by norm_num)
    have aux_sym_8179 : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ aux_sym_9197 (show 1 ≤ 4 by norm_num)
      simpa using this
    have aux_sym_4200 : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have h_step_48351 : 0 ≤ 1 / cp := by positivity
    have h_step_45539 : 0 ≤ C ^ 4 := by positivity
    have h_step_41435 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [aux_sym_4200]
    linarith
  calc C * (aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * aux_sym_7418 := hfin
    _ ≤ aux_sym_2554 * aux_sym_7418 := mul_le_mul_of_nonneg_right h_step_36023 (by linarith)

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
