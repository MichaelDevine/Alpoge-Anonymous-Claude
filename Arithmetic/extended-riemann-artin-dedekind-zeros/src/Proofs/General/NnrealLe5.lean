module
public import Proofs.General.LogSqrtNnreal3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

theorem aux_le_lem_1438 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    1 ≤ aux_decl_457 a x * aux_sym_10288 A₁ x * aux_decl_242 C A₁ a x * aux_sym_6544 C A₁ a x ∧
      ((aux_decl_457 a x * aux_sym_10288 A₁ x * aux_decl_242 C A₁ a x * aux_sym_6544 C A₁ a x : ℕ) : ℝ) ≤ x ^ aux_sym_7430 C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.fld_1604
  have hA : 20 ≤ A₁ := h.fld_131
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := aux_decl_362 a with h_step_42297
  set K := aux_sym_2730 C A₁ with h_step_19517
  have hb : 6 ≤ b := by
    simp only [h_step_42297, aux_decl_362]
    linarith [le_max_right a 4]
  have h_step_26253 : 30 ≤ K := by
    simp only [h_step_19517, aux_sym_2730]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast h_step_26253
  set s := C * b * (K : ℝ) ^ 3 with h_step_18713
  have h_step_2971 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have h_step_12665 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_44602 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [h_step_18713]
    nlinarith
  have aux_sym_4074 : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_step_12665 (by positivity)
      _ = s := by rw [h_step_18713]
  have hs0 : 0 ≤ s := by rw [h_step_18713]; positivity
  set w := x ^ s with h_step_1823
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with h_step_50439
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have aux_sym_10642 : 0 ≤ v := by linarith
  have e1 : auxDef_14283 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [auxDef_14283, ← h_step_42297]
    rw [Real.rpow_mul_natCast hx0]
  have aux_sym_7858 : aux_sym_6284 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [aux_sym_6284, auxDef_12874, auxDef_14283, ← h_step_42297, ← h_step_19517]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have aux_sym_755 : auxDef_10750 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show auxDef_10750 C A₁ a x = aux_sym_6284 C A₁ a x ^ (30 * K) from rfl, aux_sym_7858, ← Real.rpow_mul_natCast hx0]
  have h_step_30656 : 0 < aux_sym_6284 C A₁ a x := by rw [aux_sym_7858]; exact Real.rpow_pos_of_pos hxpos _
  have h_step_19541 : 0 < auxDef_10750 C A₁ a x := by rw [aux_sym_755]; exact Real.rpow_pos_of_pos hxpos _
  have h_step_7015 : aux_sym_6284 C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [aux_sym_7858, ← Real.rpow_mul hx0]
  have h_step_5465 : aux_sym_6284 C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [aux_sym_7858, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have h_step_6242 : auxDef_10750 C A₁ a x ^ C = w ^ 30 := by
    rw [aux_sym_755, ← Real.rpow_mul hx0, h_step_1823, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [h_step_18713]
    push_cast
    ring
  have h3C : aux_sym_6284 C A₁ a x ^ C ≤ w := by
    rw [h_step_7015, h_step_1823]
    exact Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_4074
  have h_step_1932 : 0 ≤ aux_sym_6284 C A₁ a x ^ C := Real.rpow_nonneg h_step_30656.le _
  have aux_sym_1930 : (aux_decl_457 a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ auxDef_14283 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : auxDef_14283 a x ^ 25 ≤ w := by
      rw [e1, h_step_1823]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [aux_decl_457]
    linarith
  have h_step_29808 : (aux_sym_10288 A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [h_step_50439, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [aux_sym_10288]
    rw [e] at hc ⊢
    linarith
  have hn1 : (aux_decl_242 C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ aux_sym_6284 C A₁ a x ^ (25 * C) := Real.rpow_nonneg h_step_30656.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : aux_sym_6284 C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [h_step_5465, h_step_1823, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have h_step_44969 : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [aux_decl_242]
    linarith
  have h_step_14462 : (0 : ℝ) ≤ aux_decl_242 C A₁ a x := Nat.cast_nonneg _
  have hn2 : (aux_sym_6544 C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C := by
      have := Real.rpow_nonneg h_step_19541.le C
      positivity
    have hB : 10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 h_step_14462 hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [h_step_6242]
      linarith
    have hsq : (10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (aux_sym_6284 C A₁ a x ^ C * aux_decl_242 C A₁ a x) + auxDef_10750 C A₁ a x ^ C))
    have h_step_2116 : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [aux_sym_6544]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < aux_decl_457 a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < aux_sym_10288 A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < aux_decl_242 C A₁ a x := hpos _ (Real.rpow_pos_of_pos h_step_30656 _)
    have aux_sym_838 : 0 < aux_sym_6544 C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos h_step_19541 C
      have := Real.rpow_nonneg h_step_30656.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) aux_sym_838
  · have aux_sym_2418 : x ^ aux_sym_7430 C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : aux_sym_7430 C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [aux_sym_7430, ← h_step_42297, ← h_step_19517]
        rw [h_step_18713]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have h_step_45350 : (0 : ℝ) ≤ aux_decl_457 a x := Nat.cast_nonneg _
    have aux_sym_6142 : (0 : ℝ) ≤ aux_sym_10288 A₁ x := Nat.cast_nonneg _
    have h_step_28432 : (0 : ℝ) ≤ aux_sym_6544 C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (aux_decl_457 a x : ℝ) * aux_sym_10288 A₁ x * aux_decl_242 C A₁ a x * aux_sym_6544 C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 h_step_28432 (by positivity)
          apply mul_le_mul _ hn1 h_step_14462 (by positivity)
          exact mul_le_mul aux_sym_1930 h_step_29808 aux_sym_6142 (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) aux_sym_10642
      _ = x ^ aux_sym_7430 C A₁ a := by rw [aux_sym_2418]; ring

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
