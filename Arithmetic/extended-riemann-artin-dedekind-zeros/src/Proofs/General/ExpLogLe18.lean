module
public import Proofs.Measure.MeasureZmodDistDefs2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs4769.ExpLogNs37

open aux_sym_9833

theorem aux_le_lem_5827 {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem aux_le_lem_5333 {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem le_of_exp_lem_7 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have h_step_28855 : 0 < Θ := by linarith
  have aux_sym_5417 : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le h_step_28855]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos h_step_28855]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem aux_le_lem_3692 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (aux_sym_4786 : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ aux_sym_4786 hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem le_of_exp_lem_32 {C aux_sym_1549 aux_sym_9789 c m κ : ℕ} (hc : (4 * C + 6) * aux_sym_1549 + 2 * C + 2 * aux_sym_9789 ≤ c) {sc : AuxStruct286} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (h_step_986 : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((aux_sym_1549 : ℝ) / ε) ^ (2 * m) * sc.T ^ aux_sym_9789 ≤ N₁ ∧
      (N₁ : ℝ) * (aux_sym_1549 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * aux_sym_1549) * sc.T ^ (2 * aux_sym_9789) ≤ q' := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_28855 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_8675 : 2 ≤ Θ := by linarith
  have aux_sym_4786 : 0 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_8611 : sc.T ≤ Θ ^ Θ := le_of_exp_lem_7 hΘ h_step_986
  have hc' : ((4 * C + 6) * aux_sym_1549 + 2 * C + 2 * aux_sym_9789 : ℝ) ≤ c := by exact_mod_cast hc
  have aux_sym_9176 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_step_8549 : (0 : ℝ) ≤ aux_sym_1549 := Nat.cast_nonneg aux_sym_1549
  have h_step_10510 : (0 : ℝ) ≤ aux_sym_9789 := Nat.cast_nonneg aux_sym_9789
  have h_step_43065 : (aux_sym_1549 : ℝ) ≤ Θ ^ aux_sym_1549 := aux_le_lem_5827 h_step_8675 aux_sym_1549
  constructor
  · have aux_sym_2075 : (aux_sym_1549 : ℝ) / ε = aux_sym_1549 * Θ ^ C := by
      rw [hε, Real.rpow_neg h_step_23845, div_inv_eq_mul, Real.rpow_natCast]
    have h_step_37854 : 0 ≤ (aux_sym_1549 : ℝ) / ε := by rw [aux_sym_2075]; positivity
    have hA : (aux_sym_1549 : ℝ) / ε ≤ Θ ^ (C + aux_sym_1549) := by
      rw [aux_sym_2075, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right h_step_43065 (by positivity)
    have h1 : ((aux_sym_1549 : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + aux_sym_1549 : ℕ) : ℝ) * (2 * Θ)) :=
      aux_le_lem_5333 h_step_36657 h_step_37854 hA (by push_cast; linarith)
    have h2 : sc.T ^ aux_sym_9789 ≤ Θ ^ ((aux_sym_9789 : ℝ) * Θ) := aux_le_lem_3692 h_step_23845 aux_sym_4786 h_step_8611 aux_sym_9789
    have h_step_41736 : 2 * (C : ℝ) + 2 * aux_sym_1549 + aux_sym_9789 ≤ c := by nlinarith [mul_nonneg aux_sym_9176 h_step_8549]
    have aux_sym_4200 : ((C + aux_sym_1549 : ℕ) : ℝ) * (2 * Θ) + aux_sym_9789 * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_41736) h_step_23845]
    calc ((aux_sym_1549 : ℝ) / ε) ^ (2 * m) * sc.T ^ aux_sym_9789
        ≤ Θ ^ (((C + aux_sym_1549 : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((aux_sym_9789 : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg aux_sym_4786 _) (Real.rpow_nonneg h_step_23845 _)
      _ = Θ ^ (((C + aux_sym_1549 : ℕ) : ℝ) * (2 * Θ) + aux_sym_9789 * Θ) := (Real.rpow_add h_step_28855 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_step_36657 aux_sym_4200
      _ ≤ N₁ := hN₁
  · have h_step_24126 : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP h_step_23845]
      linarith
    have g1 : (aux_sym_1549 : ℝ) ^ (2 * m) ≤ Θ ^ ((aux_sym_1549 : ℝ) * (2 * Θ)) :=
      aux_le_lem_5333 h_step_36657 h_step_8549 h_step_43065 (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * aux_sym_1549) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * aux_sym_1549)) :=
      aux_le_lem_5333 h_step_36657 (by positivity) h_step_24126 (by norm_num)
    have aux_sym_8244 : sc.T ^ (2 * aux_sym_9789) ≤ Θ ^ (((2 * aux_sym_9789 : ℕ) : ℝ) * Θ) :=
      aux_le_lem_3692 h_step_23845 aux_sym_4786 h_step_8611 _
    have h_step_41736 : (4 * C + 6) * (aux_sym_1549 : ℝ) + 2 * aux_sym_9789 ≤ c := by linarith
    have aux_sym_4200 : (aux_sym_1549 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * aux_sym_1549) + ((2 * aux_sym_9789 : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_41736) h_step_23845,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) h_step_8549) (sub_nonneg.2 h_step_36657)]
    have hB : (aux_sym_1549 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * aux_sym_1549) * sc.T ^ (2 * aux_sym_9789)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (aux_sym_1549 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * aux_sym_1549) * sc.T ^ (2 * aux_sym_9789)
          ≤ Θ ^ ((aux_sym_1549 : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * aux_sym_1549))
              * Θ ^ (((2 * aux_sym_9789 : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg h_step_23845 _)) aux_sym_8244
              (pow_nonneg aux_sym_4786 _) (mul_nonneg (Real.rpow_nonneg h_step_23845 _) (Real.rpow_nonneg h_step_23845 _))
        _ = Θ ^ ((aux_sym_1549 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * aux_sym_1549)
              + ((2 * aux_sym_9789 : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add h_step_28855, Real.rpow_add h_step_28855]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_step_36657 aux_sym_4200
    calc (N₁ : ℝ) * (aux_sym_1549 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * aux_sym_1549) * sc.T ^ (2 * aux_sym_9789)
        = N₁ * ((aux_sym_1549 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * aux_sym_1549) * sc.T ^ (2 * aux_sym_9789)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end aux_sym_10207.aux_sym_142.AuxNs4769.ExpLogNs37

end
