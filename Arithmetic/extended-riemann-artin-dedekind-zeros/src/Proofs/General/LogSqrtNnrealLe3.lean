module
public import Proofs.General.LogSqrtNnreal3
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.LogSqrtNs2

open aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

theorem aux_le_lem_2778 {x T s k : ℝ} {aux_sym_4323 : ℕ} (hT : x ^ aux_sym_4323 ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ aux_sym_4323 * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (pow_pos hx0 aux_sym_4323) hT
  rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (aux_le_lem_917 hT hx hs hk)

theorem aux_le_lem_9083 {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem aux_eq_lem_6106 {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end aux_sym_10207.AuxNs259.AuxNs1498.LogSqrtNs2

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

open aux_sym_10207.AuxNs259.AuxNs1498.LogSqrtNs2

set_option maxHeartbeats 800000 in
theorem log_le_lem_323 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (aux_sym_1384 C A r N₀ κ h_step_52831 T o ε ≤ 1 / 4) ∧
      (aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (aux_sym_5370 C A r N₀ κ h_step_52831 T o ε ≤ 1) ∧
      (10 * aux_sym_5370 C A r N₀ κ h_step_52831 T o ε + auxDef_8433 T ≤ aux_sym_2554 * ε + x ^ (-(A₁ / 3))) ∧
      (10 * aux_sym_8429 C A r N₀ κ h_step_52831 T o δ + auxDef_8433 T ≤ aux_sym_2554 * δ + x ^ (-(A₁ / 3))) ∧
      (C * sqrtDef_14 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + auxDef_8433 T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|aux_sym_7430 C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro aux_sym_4323 h_step_19795 B
  by_cases aux_sym_4395 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.fld_2641 aux_sym_4395⟩
  obtain ⟨h_step_43903, h_step_9716⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  obtain ⟨h_step_45174, h_step_45357⟩ := log_le_lem_563 (8 * C ^ 2) ϑ aux_sym_4395
  refine ⟨max (max h_step_43903 h_step_45174) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 w
    T hh Y E ρ o ε U δ hw
  have hxa : h_step_43903 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : h_step_45174 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h_step_33887, h_step_1061, h_step_2750, h_step_38474, h_step_17346, h_step_49617, -, -, -, -, h_step_53280, -, -, -, hnx, h_step_27763, -, -, -, -⟩ :=
    h_step_9716 x hxa η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 w
  obtain ⟨h_step_7659, h_step_51460, -⟩ := h_step_45357 x hxb
  have hC : 1 ≤ C := h0.fld_1604
  have aux_sym_9176 : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.fld_131
  have hx1 : 1 ≤ x := h0.fld_157
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg aux_sym_9176] at hxc
  have h_step_692 : C ≤ C ^ 2 := by nlinarith [mul_nonneg aux_sym_9176 (sub_nonneg.2 hC)]
  have h_step_56188 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have h_step_747 : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg aux_sym_9176 3) (sub_nonneg.2 hC)]
  have h_step_3075 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have h_step_35525 : 0 ≤ C ^ 2 := sq_nonneg C
  have h_step_52532 : 0 ≤ C ^ 3 := pow_nonneg aux_sym_9176 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have aux_sym_4153 : 0 ≤ aux_decl_362 a := by unfold aux_decl_362; have := le_max_right a 4; linarith
  have h_step_42067 : 0 ≤ aux_sym_7430 C A₁ a := by
    unfold aux_sym_7430
    have : 0 ≤ 200 * C * aux_decl_362 a * (aux_sym_2730 C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) aux_sym_9176) aux_sym_4153) (by positivity)
    linarith
  have h_step_49145 : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|aux_sym_7430 C A₁ a| + |A₁| + 6) ≤ aux_sym_4323 :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h_step_19795)
  rw [abs_of_nonneg h_step_42067, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at h_step_49145
  have hT : x ^ aux_sym_4323 ≤ T := hw.aux_sym_5686
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (pow_pos hx0 aux_sym_4323) hT
  have hε0 : 0 ≤ ε := hw.fld_412
  have aux_sym_6035 : 0 ≤ δ := hw.fld_2500
  have h_step_6475 : 0 ≤ o := hw.fld_2075
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have aux_sym_2439 : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_step_17208 : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_step_8187 : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      aux_eq_lem_6106 hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_40633 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      aux_eq_lem_6106 hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_step_28230 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right h_step_28230 aux_sym_2439]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC aux_sym_2439]
  have aux_sym_4735 : auxDef_8433 T ≤ q := by
    rw [hq]; unfold auxDef_8433
    exact aux_le_lem_2778 hT hx1 (by norm_num) (by norm_num; linarith)
  have h_step_4854 : 0 ≤ auxDef_8433 T := by unfold auxDef_8433; exact (Real.rpow_pos_of_pos aux_sym_4786 _).le
  have ho : o ≤ x ^ (-(aux_sym_7430 C A₁ a + A₁ + 6)) :=
    le_trans hw.aux_sym_3641 (aux_le_lem_2778 hT hx1 (by norm_num) (by linarith))
  have h_step_5649 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    aux_le_lem_2778 hT hx1 (by norm_num) (by linarith)
  have h_step_47183 : T⁻¹ ≤ x ^ (-(aux_sym_7430 C A₁ a + A₁ + 4)) := by
    have := aux_le_lem_2778 (s := 1) (k := aux_sym_7430 C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have h_step_42677 : h_step_52831 ≤ x ^ aux_sym_7430 C A₁ a := h_step_2750.trans (h_step_38474.trans h_step_17346)
  have hP1 : 1 ≤ x ^ aux_sym_7430 C A₁ a := Real.one_le_rpow hx1 h_step_42067
  have h_step_8339 : (N₀ : ℝ) * κ ≤ x ^ aux_sym_7430 C A₁ a := by push_cast at h_step_49617; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ aux_sym_7430 C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ aux_sym_7430 C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ aux_sym_7430 C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ aux_sym_7430 C A₁ a := h_step_53280.trans h_step_17346
  have h_step_17261 : 0 ≤ aux_sym_6372 N₀ κ T o := by
    unfold aux_sym_6372
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_step_6475) (Real.rpow_pos_of_pos aux_sym_4786 _).le
  have h_step_8728 : aux_sym_6372 N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold aux_sym_6372
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ aux_sym_7430 C A₁ a * x ^ (-(aux_sym_7430 C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho h_step_6475 (by linarith)
    rw [aux_eq_lem_6106 hx0 (show aux_sym_7430 C A₁ a + -(aux_sym_7430 C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_29031 : (2 : ℝ) * r ≤ n := by exact_mod_cast h_step_27763
  have hr : (r : ℝ) ≤ x := by linarith
  have aux_sym_4352 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      aux_eq_lem_6106 hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have h_step_6769 : 0 ≤ (r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o := mul_nonneg (sq_nonneg _) h_step_17261
  have hO : (r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul aux_sym_4352 h_step_8728 h_step_17261 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.aux_sym_7428
  have h_step_4162 : x ≤ h_step_52831 := h_step_33887.trans h_step_1061
  have h_step_41509 : 0 ≤ h_step_52831 ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : h_step_52831 ^ (-A) ≤ q := by rw [hA, hq]; exact aux_le_lem_9083 hx0 h_step_4162 (by linarith)
  have h_step_5398 : T⁻¹ ≤ q :=
    h_step_47183.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have h_step_38920 : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' h_step_47183 (inv_nonneg.2 aux_sym_4786.le) (by linarith)
    rw [aux_eq_lem_6106 hx0 (show aux_sym_7430 C A₁ a + -(aux_sym_7430 C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have h_step_31351 : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := h_step_7659.trans h0.fld_2754
  have h_step_46413 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_4804 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have h_step_34176 : 0 ≤ Real.log x ^ 6 := pow_nonneg h_step_46413 6
  have h_step_41184 : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left h_step_4804 (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have h_step_15580 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h_step_35997 := hw.aux_sym_4997
    rw [Real.rpow_neg aux_sym_1930, Real.rpow_two] at h_step_35997
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_step_35997 (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h_step_10439 : 64 * (C ^ 4 * ε) ≤ 1 := by
    have h_step_504 : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_step_41184 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right h_step_504 hε0]
  have hCf : 10 * C ^ 3 ≤ aux_sym_2554 := by
    rw [w.fld_393]; unfold aux_decl_138
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.fld_1333).le
    have h2 : (0 : ℝ) ≤ (aux_sym_10046 C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε
      = C ^ 2 * ε + C * auxDef_8433 T + C * ((r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o) + h_step_52831 ^ (-A) := by
    unfold aux_sym_1384; ring
  have aux_sym_10470 : aux_sym_5370 C A r N₀ κ h_step_52831 T o ε = C ^ 3 * ε + C ^ 2 * auxDef_8433 T
      + C ^ 2 * ((r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o) + C * h_step_52831 ^ (-A) + C * auxDef_8433 T := by
    unfold aux_sym_5370 aux_sym_1384; ring
  have h_step_17771 : aux_sym_8429 C A r N₀ κ h_step_52831 T o δ = C ^ 3 * δ + C ^ 2 * auxDef_8433 T
      + C ^ 2 * ((r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o) + C * h_step_52831 ^ (-A) + C * auxDef_8433 T := by
    unfold aux_sym_8429; ring
  have p1 := mul_le_mul_of_nonneg_left aux_sym_4735 aux_sym_9176
  have p2 := mul_le_mul_of_nonneg_left hO aux_sym_9176
  have aux_sym_838 := mul_le_mul_of_nonneg_left aux_sym_4735 h_step_35525
  have aux_sym_2364 := mul_le_mul_of_nonneg_left hO h_step_35525
  have aux_sym_7726 := mul_le_mul_of_nonneg_left hG aux_sym_9176
  have aux_sym_8279 := mul_le_mul_of_nonneg_right h_step_692 aux_sym_2439
  have aux_sym_9678 := mul_le_mul_of_nonneg_right h_step_56188 aux_sym_2439
  have aux_sym_9482 := mul_le_mul_of_nonneg_right hC aux_sym_2439
  have h_step_15049 := mul_le_mul_of_nonneg_right h_step_747 hε0
  have h_step_6081 := mul_le_mul_of_nonneg_right (h_step_56188.trans h_step_747) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have aux_sym_10698 := mul_le_mul_of_nonneg_right hCf aux_sym_6035
  have h_step_11777 := mul_le_mul_of_nonneg_right h_step_747 aux_sym_6035
  have he0 : 0 ≤ aux_sym_1384 C A r N₀ κ h_step_52831 T o ε := by
    rw [heU]
    have := mul_nonneg h_step_35525 hε0; have := mul_nonneg aux_sym_9176 h_step_4854; have := mul_nonneg aux_sym_9176 h_step_6769
    linarith
  have heB : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have h_step_13788 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_step_26497 : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ h_step_46413 h_step_13788 6
  have h_step_8725 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have aux_sym_7560 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.aux_sym_936
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_7560.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') aux_sym_7560.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have aux_sym_6924 : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul h_step_8725 h_step_26497 h_step_34176 hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have h_step_41736 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left aux_sym_6924 aux_sym_2439)
      (mul_nonneg aux_sym_2439 (mul_nonneg aux_sym_1930 h_step_34176)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have h_step_43999 : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have aux_sym_5336 : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 aux_sym_1930)
    have aux_sym_5555 : aux_sym_1384 C A r N₀ κ h_step_52831 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB aux_sym_1930)
      positivity
    have aux_sym_3657 : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right h_step_15580 (by positivity)
    have aux_sym_9236 := mul_le_mul_of_nonneg_right h_step_31351 aux_sym_1930
    have aux_sym_4183 := mul_le_mul_of_nonneg_right h_step_41736 (sq_nonneg (n : ℝ))
    have aux_sym_7150 : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have aux_sym_1538 : C * sqrtDef_14 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + auxDef_8433 T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * aux_sym_6372 N₀ κ T o)
        + 2 * (C ^ 2 * auxDef_8433 T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + auxDef_8433 T := by
    unfold sqrtDef_14; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.aux_sym_9024; linarith
  have h_step_19514 : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have h_step_3155 : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_step_32201 : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have aux_sym_6589 : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_19514 hs0) h_step_52532
  have aux_sym_1112 := mul_le_mul_of_nonneg_left h_step_3155 h_step_52532
  have aux_sym_9946 := mul_le_mul_of_nonneg_left aux_sym_6589 h_step_17208
  have aux_sym_1323 := mul_le_mul_of_nonneg_left hO h_step_52532
  have aux_sym_4257 := mul_le_mul_of_nonneg_left h_step_5398 h_step_52532
  have aux_sym_9620 := mul_le_mul_of_nonneg_left h_step_38920 h_step_52532
  refine ⟨?_, h_step_43999, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [aux_sym_10470]; linarith
  · rw [aux_sym_10470]; linarith
  · rw [h_step_17771]; linarith
  · rw [aux_sym_1538, hs]; linarith

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
