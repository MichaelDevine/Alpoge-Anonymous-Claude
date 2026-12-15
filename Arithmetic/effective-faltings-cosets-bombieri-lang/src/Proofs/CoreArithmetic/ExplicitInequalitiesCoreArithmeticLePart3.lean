module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2574
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1844NcardLe14

@[expose] public section

noncomputable section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844 Arithmetic2.CoreArithmeticNs1844.CombinatoricsGraphNs312

namespace CoreArithmeticNs3416

theorem core_arithmetic_le_lem_6206 (h_eq_hyp_5358 : CoreArithmeticNs3188) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := h_eq_hyp_5358 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have h_step_hyp_43170 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact combinatorics_graph_le_lem_1662 δ _ _ hδ.le h_step_hyp_43170 hB

theorem log_ncard_abs_le_lem (h_ideal_hyp_96 : CoreArithmeticNs3126) (hP : IsNcardAbsExistsPred6) (h_eq_hyp_5358 : CoreArithmeticNs3188)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have prop_fld_1538 : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le prop_fld_1538
  have h_card_hyp_132 := ncard_le_lem_14 hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, h_le_hyp_12224⟩
      obtain ⟨a, b, rfl⟩ := h_ideal_hyp_96 _ hpn
      obtain ⟨c, d, hcd⟩ := h_ideal_hyp_96 _ h_le_hyp_12224
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have h_eq_hyp_5384 := core_arithmetic_le_lem_6206 h_eq_hyp_5358 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have h_le_hyp_5800 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans h_eq_hyp_5384
      have h_le_hyp_7720 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans h_eq_hyp_5384
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, h_le_hyp_5800, Nat.pos_of_ne_zero hd, h_le_hyp_7720⟩)
  have h_ncard_abs_le_hyp : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast h_card_hyp_132
  have diff_on_diff_exists_lem_8 := log_le_lem_650 δ hδ x hx
  have h_step_hyp_49394 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_hyp_4022 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := h_ncard_abs_le_hyp
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM val_fld_4070 prop_fld_1538) diff_on_diff_exists_lem_8 h_le_hyp_4022 (mul_nonneg prop_fld_1538 prop_fld_1538)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [h_step_hyp_49394]; ring

theorem abelian_heights_le_lem_6 (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have h_le_hyp_11598 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have h_le_hyp_12202 : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h_le_hyp_11598 h2 4
      _ = 16 := by norm_num
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have h_ne_zero_hyp_608 : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ h_ne_zero_hyp_608]
      nlinarith
    rw [heq]
    linarith
  have val_fld_1100 : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_12202 val_fld_1100) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end CoreArithmeticNs3416

open CoreArithmeticNs3416 in
theorem core_arithmetic_eq_lem_22254 : CoreArithmeticNs3416 := by
  intro h_ideal_hyp_96 hP h_eq_hyp_5358 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := log_ncard_abs_le_lem h_ideal_hyp_96 hP h_eq_hyp_5358 δ K hδ hK0 hK x hx
  have h_eq_hyp_2324 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [h_step_hyp_59250]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [h_eq_hyp_2324] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (abelian_heights_le_lem_6 j K) hxe

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
