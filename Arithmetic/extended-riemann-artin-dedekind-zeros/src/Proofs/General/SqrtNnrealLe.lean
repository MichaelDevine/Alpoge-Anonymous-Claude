module
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

private theorem aux_le_lem_6208 {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (aux_sym_989 : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (aux_sym_6653 : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have h_step_41736 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK aux_sym_989
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have h_step_45266 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have h_step_24274 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have h_step_37892 : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have aux_sym_8197 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have h_step_7197 := mul_le_mul_of_nonneg_right (h_step_41736 19 (by norm_num)) (hpos 120)
  have h_step_40149 := mul_le_mul_of_nonneg_right (h_step_41736 18 (by norm_num)) (hpos 120)
  have h_step_9905 := mul_le_mul_of_nonneg_right (h_step_41736 17 (by norm_num)) (hpos 120)
  have aux_sym_2697 := mul_le_mul_of_nonneg_right (h_step_41736 6 (by norm_num)) (hpos 130)
  have h_step_39563 := hpos 120
  have h_step_28817 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_step_45266] at hK; linarith
  · rw [h_step_24274] at hU; linarith
  · rw [h_step_37892] at hS; linarith
  · rw [aux_sym_8197] at hF; linarith

theorem sqrt_le_lem_26 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (aux_sym_6372 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (aux_sym_1670 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (aux_sym_10285 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (aux_sym_10285 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * aux_sym_7430 C A₁ a⌉₊ + 600, ?_⟩
  intro aux_sym_4323 h_step_19795 B
  obtain ⟨x₁, hx₁⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, aux_sym_4030, h_step_56132, h_step_47272, -, -, -, -, hN', h_step_48616, -, -, hnx, h_step_27763, -, -, h_step_37224, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
  have h_step_6518 : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have h_step_38250 : (600 : ℝ) ≤ aux_sym_4323 := by exact_mod_cast (show 600 ≤ aux_sym_4323 by omega)
  have h_step_14678 : 100 * aux_sym_7430 C A₁ a ≤ aux_sym_4323 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * aux_sym_7430 C A₁ a⌉₊ ≤ aux_sym_4323 by omega))
  have hT := hW.aux_sym_5686
  have aux_sym_9572 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have aux_sym_4786 : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have h_step_15770 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ aux_sym_7430 C A₁ a ≤ s ^ 2 := by
    have h1 := aux_le_lem_917 (s := 1 / 100) hT hx1 (by norm_num) (show aux_sym_7430 C A₁ a ≤ aux_sym_4323 * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := aux_le_lem_917 (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := aux_le_lem_917 (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ h_step_15770.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 h_step_15770.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v aux_sym_6589 =>
    (Real.sqrt_le_sqrt aux_sym_6589).trans_eq (Real.sqrt_sq h_step_15770.le)
  have h_step_47090 : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at h_step_47272; linarith
  have h_step_43383 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have h_step_26323 : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_step_27763
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have aux_sym_9197 := h0.fld_1604
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul h_step_37224 (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have aux_sym_3836 : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul aux_sym_4786,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg aux_sym_4786]
  have aux_sym_8197 := aux_sym_3836 120 (6 / 10) (by norm_num)
  have h_step_33036 := aux_sym_3836 140 (7 / 10) (by norm_num)
  have aux_sym_1340 := aux_sym_3836 180 (9 / 10) (by norm_num)
  have h_step_28134 := aux_sym_3836 130 (13 / 20) (by norm_num)
  have ho := hW.aux_sym_3641
  rw [h_step_33036] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [aux_sym_10285, aux_sym_1670, aux_sym_6372]
  rw [aux_sym_8197, aux_sym_1340, h_step_28134]
  exact aux_le_lem_6208 (inv_pos.2 h_step_15770) hy (Real.sqrt_nonneg _) (key _ (hsq _ h_step_47090))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ h_step_43383))
    (Real.sqrt_nonneg _) (key _ (hsq _ h_step_26323)) ho

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
