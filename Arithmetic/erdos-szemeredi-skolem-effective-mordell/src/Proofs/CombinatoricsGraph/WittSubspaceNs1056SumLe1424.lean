module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.Roth.WittSubspaceNs1056

theorem sum_le_lem_1424 (ν T : ℕ) :
    2 * ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ν * (ν + 1) := by
  have hν : (∑ j ∈ Finset.range (ν + 1), (ν - j)) * 2 = (ν + 1) * ν := by
    have h := Finset.sum_range_reflect (fun j => j) (ν + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hle : ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ∑ j ∈ Finset.range (ν + 1), (ν - j) := by
    rcases le_total T ν with h | h
    · exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
    · refine le_of_eq (Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)) ?_).symm
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      omega
  nlinarith

theorem abs_eq_lem_778 (p ν j : ℕ) : ((p * ν - p * j : ℕ) : ℤ) = p * ((ν - j : ℕ) : ℤ) := by
  rcases le_total j ν with h | h
  · rw [Nat.cast_sub (Nat.mul_le_mul_left p h), Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left p h), Nat.sub_eq_zero_of_le h]
    simp

set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_eq_lem_632 (h_step_hyp_34284 : IsCoprimeLePred14) : FinrankLogStruct := by
  intro a b δ ν p ha hab hcop hδ hdvd hν hp
  obtain ⟨D, hD⟩ := hdvd
  have hb : 0 < b := by omega
  have h_eq_hyp_1056 : 0 < a * b := Nat.mul_pos ha hb
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD; omega)
  have h_le_hyp_7796 : a * b ≤ δ := hD ▸ Nat.le_mul_of_pos_right (a * b) hD0
  have h_norm_le_hyp_60 : δ / (a * b) = D := by rw [hD, Nat.mul_div_cancel_left _ h_eq_hyp_1056]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ T, S T = ∑ j ∈ Finset.range (T + 1), (ν - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ T, A T = (a + b) * T * (T + 1) + 2 * δ * S T :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ T, 2 * S T ≤ ν * (ν + 1) := fun T => (hS T) ▸ sum_le_lem_1424 ν T
  have hcpos : (0 : ℝ) < (a : ℝ) + b := by positivity
  have norm_le_lem_26 : (2 : ℝ) ≤ (a : ℝ) + b := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hδr : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (δ * (a + b)) * (2 * ν + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ^ 2 = δ * (a + b) * (2 * ν + 1) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈x / (2 * ((a : ℝ) + b))⌉₊ := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1284 : x / (2 * ((a : ℝ) + b)) ≤ t := by rw [ht]; exact Nat.le_ceil _
  have polynomial_rings_eq_lem_2624 : (t : ℝ) < x / (2 * ((a : ℝ) + b)) + 1 := by
    rw [ht]; exact Nat.ceil_lt_add_one (by positivity)
  have h_lt_hyp_462 : 0 < t := by rw [ht]; exact Nat.ceil_pos.2 (by positivity)
  have h_le_hyp_15230 : x ≤ 2 * ((a : ℝ) + b) * t := by
    rw [div_le_iff₀ (by positivity)] at core_arithmetic_eq_lem_1284; linarith
  have h_step_hyp_19154 : 2 * ((a : ℝ) + b) * (t - 1) < x := by
    have h : (t : ℝ) - 1 < x / (2 * ((a : ℝ) + b)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨T, h_step_hyp_29812, h_step_hyp_58108⟩ := Finset.exists_min_image (Finset.range t)
    (fun T => (A T : ℝ) / (T + 1)) ⟨0, Finset.mem_range.2 h_lt_hyp_462⟩
  have h_tendsto_hyp_58 : T < t := Finset.mem_range.1 h_step_hyp_29812
  have h_step_hyp_51478 : ∀ T', T' ≤ T → A T * (T' + 1) ≤ A T' * (T + 1) := by
    intro T' hT'
    have h := h_step_hyp_58108 T' (Finset.mem_range.2 (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  have h_le_hyp_8720 : (A (t - 1) : ℝ) ≤ ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
    have h2 := Nat.mul_le_mul_left δ (hS2 (t - 1))
    have hn : A (t - 1) ≤ (a + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
      rw [hA, Nat.sub_add_cancel h_lt_hyp_462]; nlinarith
    have h := (Nat.cast_le (α := ℝ)).2 hn
    push_cast [Nat.cast_sub h_lt_hyp_462] at h
    exact h
  have key : ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) ≤ x * t := by
    have hK : 4 * ((a : ℝ) + b) * (δ * (ν * (ν + 1))) ≤ x ^ 2 := by
      rw [hx2]; nlinarith [mul_pos hδr hcpos]
    have hy2 : (2 * ((a : ℝ) + b) * t - x) ^ 2 ≤ (2 * ((a : ℝ) + b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have matrix_linear_mem_lem_1702 : (1 : ℝ) ≤ t := by exact_mod_cast h_lt_hyp_462
    have h4 : (0 : ℝ) < 4 * ((a : ℝ) + b) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 matrix_linear_mem_lem_1702) (sq_nonneg (2 * ((a : ℝ) + b)))]
  have zmodDef_48 : (A T : ℝ) / (T + 1) ≤ x := by
    have h1 := h_step_hyp_58108 (t - 1) (Finset.mem_range.2 (by omega))
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = t := by rw [Nat.cast_sub h_lt_hyp_462, Nat.cast_one]; ring
    rw [hcast] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact h_le_hyp_8720.trans key
  have h_eq_hyp_7790 : 8 * T ^ 2 < δ * (2 * ν + 1) ^ 2 := by
    have h_le_hyp_5486 : (T : ℝ) ≤ t - 1 := by
      have h : ((T + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast h_tendsto_hyp_58
      push_cast at h; linarith
    have h1 : 2 * ((a : ℝ) + b) * T < x := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_5486 (by positivity : (0 : ℝ) ≤ 2 * ((a : ℝ) + b))
      linarith
    have h2 : (2 * ((a : ℝ) + b) * T) ^ 2 < x ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [hx2] at h2
    have h4 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) ≤ 4 * ((a : ℝ) + b) ^ 2 * T ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.2 norm_le_lem_26)) (sq_nonneg (T : ℝ))]
    have h5 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) < δ * (2 * ν + 1) ^ 2 * ((a : ℝ) + b) := by nlinarith
    have h3 : 8 * (T : ℝ) ^ 2 < δ * (2 * ν + 1) ^ 2 := lt_of_mul_lt_mul_right h5 hcpos.le
    exact_mod_cast h3
  obtain ⟨q, hq⟩ : ∃ q, q = p * A T / (2 * (T + 1)) := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (p * A T) (2 * (T + 1))
  have absDef_164 := Nat.mod_lt (p * A T) (show 0 < 2 * (T + 1) by omega)
  rw [← hq] at hdm
  have polynomial_rings_eq_lem_774 : q * (2 * (T + 1)) ≤ p * A T := by rw [hq]; exact Nat.div_mul_le_self _ _
  have norm_le_lem_540 : p * A T < 2 * (T + 1) * (q + 1) := by linarith only [hdm, absDef_164]
  refine ⟨T, q + a * b + 1, ?_, ?_, ?_⟩
  ·
    by_contra h
    push_neg at h
    have h1 : ((δ + ν + 2) ^ 3) ^ 2 < (2 * δ * T) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    have h2 : δ ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (2 * ν + 1) ^ 2 ≤ (δ + ν + 2) ^ 3 := by
      have core_arithmetic_eq_lem_23628 : (ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [core_arithmetic_eq_lem_23628, Nat.zero_le (ν ^ 3), Nat.zero_le (ν ^ 2), Nat.zero_le ν]
    have h4 : δ ^ 2 * (8 * T ^ 2) < δ ^ 2 * (δ * (2 * ν + 1) ^ 2) :=
      Nat.mul_lt_mul_of_pos_left h_eq_hyp_7790 (pow_pos (show 0 < δ by omega) 2)
    generalize (δ + ν + 2) ^ 3 = Y at h1 h2 h3
    have h5 := Nat.mul_le_mul h2 h3
    nlinarith only [h1, h4, h5, Nat.zero_le (Y * Y)]
  ·
    rw [h_norm_le_hyp_60]
    have h_abs_hyp_36 : ∀ j ∈ Finset.range (T + 1), q + 2 ≤ a * b * (if p * (a + b) * j ≤ q + a * b + 1 then
        CombinatoricsGraphNs300 a b (q + a * b + 1 - p * (a + b) * j) else 0) + p * (a + b) * j := by
      intro j _
      split_ifs with h
      · have h1 := h_step_hyp_34284 a b (q + a * b + 1 - p * (a + b) * j) ha hb hcop
        have h2 := Nat.sub_add_cancel h
        linarith only [h1, h2]
      · push_neg at h
        simp only [mul_zero, zero_add]
        omega
    have hsum := Finset.sum_le_sum h_abs_hyp_36
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hG := Finset.sum_range_id_mul_two (T + 1)
    rw [Nat.add_sub_cancel] at hG
    have hG' := congrArg (fun y => p * (a + b) * y) hG
    have hL : ∑ j ∈ Finset.range (T + 1), p * (ν - j) * D = p * D * S T := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hL]
    rw [hA, hD] at norm_le_lem_540
    refine lt_of_mul_lt_mul_left (a := a * b) ?_ (Nat.zero_le _)
    linarith only [hsum, hG', norm_le_lem_540]
  · intro T' i hT' h_diff_on_diff_eventually_hyp
    have h_step_hyp_20922 : 2 * (T' + 1) * q ≤ p * A T' := by
      have h1 : 2 * (T' + 1) * q * (T + 1) ≤ p * A T' * (T + 1) := by
        calc 2 * (T' + 1) * q * (T + 1) = (T' + 1) * (q * (2 * (T + 1))) := by ring
          _ ≤ (T' + 1) * (p * A T) := Nat.mul_le_mul_left _ polynomial_rings_eq_lem_774
          _ = p * (A T * (T' + 1)) := by ring
          _ ≤ p * (A T' * (T + 1)) := Nat.mul_le_mul_left _ (h_step_hyp_51478 T' hT')
          _ = p * A T' * (T + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos T)
    rw [Finset.sum_congr rfl (fun j _ => abs_eq_lem_778 p ν j), ← Finset.mul_sum,
      ← Nat.cast_sum, ← hS] at h_diff_on_diff_eventually_hyp
    have hi : (i : ℤ) ≤ ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) := by
      have h := Finset.single_le_sum (f := fun j => ((i - p * j : ℕ) : ℤ)) (fun j _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos T'))
      simpa using h
    have h_exp_le_hyp_120 : (2 * (T' + 1) * q : ℤ) ≤ p * ((a + b) * T' * (T' + 1) + 2 * δ * S T') := by
      have h := h_step_hyp_20922
      rw [hA] at h
      exact_mod_cast h
    push_cast at h_diff_on_diff_eventually_hyp
    have h_le_hyp_15208 : (2 * (a * b) * i : ℤ) ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      linarith only [h_diff_on_diff_eventually_hyp, h_exp_le_hyp_120, mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℤ) ≤ (a : ℤ) * b)]
    have convexMeasureDef_912 : 2 * (a * b) * i ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      exact_mod_cast h_le_hyp_15208
    have h3 : 2 * (T' + 1) * (a * b + 1) ≤ a * b * (4 * (T' + 1)) := by
      linarith only [Nat.mul_le_mul_right (T' + 1) h_eq_hyp_1056]
    have h4 : (δ + a * b) * T' * (T' + 1) ≤ a * b * ((δ + 1) * T' * (T' + 1)) := by
      have h : δ + a * b ≤ a * b * (δ + 1) := by
        linarith only [Nat.mul_le_mul_right δ h_eq_hyp_1056]
      calc (δ + a * b) * T' * (T' + 1) = (δ + a * b) * (T' * (T' + 1)) := by ring
        _ ≤ a * b * (δ + 1) * (T' * (T' + 1)) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have h5 : 4 * (T' + 1) + (δ + 1) * T' * (T' + 1) ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := by
      have h := Nat.mul_le_mul hT' (Nat.succ_le_succ hT')
      have h' := Nat.mul_le_mul_left (δ + 1) h
      linarith only [h', hT']
    have core_arithmetic_eq_lem_23628 : a * b * (2 * i) ≤ a * b * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := by
      linarith only [convexMeasureDef_912, h3, h4, Nat.mul_le_mul_left (a * b) h5]
    have h2i : 2 * i ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := Nat.le_of_mul_le_mul_left core_arithmetic_eq_lem_23628 h_eq_hyp_1056
    have hW : 2 * T ^ 2 ≤ δ * (ν + 1) ^ 2 := by
      have h := Nat.mul_le_mul_left δ (show (2 * ν + 1) ^ 2 ≤ 4 * (ν + 1) ^ 2 by nlinarith only [Nat.zero_le ν])
      linarith only [h, h_eq_hyp_7790]
    have h_step_hyp_26376 : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
    have hmid : δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) ≤ 4 * δ + 4 * (δ ^ 3 * (ν + 1) ^ 2) := by
      have e1 := Nat.mul_le_mul_left (δ ^ 2 + 5 * δ) h_step_hyp_26376
      have e2 := Nat.mul_le_mul_right (T ^ 2) (Nat.le_self_pow (n := 2) (by norm_num) δ)
      have matrix_linear_eq_lem_9940 := Nat.mul_le_mul_left (δ ^ 2) hW
      linarith only [e1, e2, matrix_linear_eq_lem_9940]
    have IsConvexMeasureExistsPred82 : (δ + (ν + 1)) ^ 5 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have matrix_linear_eq_lem_5150 : (δ + (ν + 1)) ^ 5 = δ ^ 5 + 5 * δ ^ 4 * (ν + 1) + 10 * (δ ^ 3 * (ν + 1) ^ 2) +
        10 * δ ^ 2 * (ν + 1) ^ 3 + 5 * δ * (ν + 1) ^ 4 + (ν + 1) ^ 5 := by ring
    have h_le_hyp_12628 : δ ≤ δ ^ 4 * (ν + 1) :=
      (Nat.le_self_pow (by norm_num) δ).trans (Nat.le_mul_of_pos_right _ (by omega))
    have coreArithmeticDef_2274 : i * (δ - a) ≤ i * δ := Nat.mul_le_mul_left i (Nat.sub_le δ a)
    have h_step_hyp_17844 : δ * (2 * i) ≤ δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := Nat.mul_le_mul_left δ h2i
    have hpb : a * b + 1 + i * (δ - a) ≤ p := by
      linarith only [hmid, h_step_hyp_17844, coreArithmeticDef_2274, h_le_hyp_7796, IsConvexMeasureExistsPred82, matrix_linear_eq_lem_5150, h_le_hyp_12628, Nat.succ_le_of_lt hp, Nat.zero_le (δ ^ 5),
        Nat.zero_le (δ ^ 3 * (ν + 1) ^ 2),
        Nat.zero_le (10 * δ ^ 2 * (ν + 1) ^ 3), Nat.zero_le (5 * δ * (ν + 1) ^ 4), Nat.zero_le ((ν + 1) ^ 5)]
    have hii : i ≤ i * (δ - a) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    have log_height_abs_le_lem : q + a * b + 1 + i * (δ - a) ≤ q + p := by omega
    have hA' : (A T : ℝ) ≤ x * (T + 1) := by rwa [div_le_iff₀ (by positivity)] at zmodDef_48
    have hq' : (q : ℝ) * (2 * (T + 1)) ≤ p * A T := by exact_mod_cast polynomial_rings_eq_lem_774
    have h_ideal_hyp_46 : (q : ℝ) ≤ p * x / 2 := by
      have h := mul_le_mul_of_nonneg_left hA' (by positivity : (0 : ℝ) ≤ p)
      nlinarith only [h, hq', (by positivity : (0 : ℝ) < T + 1)]
    calc ((q + a * b + 1 + i * (δ - a) : ℕ) : ℝ) ≤ ((q + p : ℕ) : ℝ) := by exact_mod_cast log_height_abs_le_lem
      _ = q + p := by push_cast; ring
      _ ≤ p * x / 2 + p := by linarith
      _ = p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) := by rw [hx]; ring

end Arithmetic2.Roth.WittSubspaceNs1056
