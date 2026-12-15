module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

namespace Corollaries

private theorem core_arithmetic_le_lem_6234 {x x' k k' : ℤ} (hx : x ∣ x') (hk : k ∣ k') (hk' : k' ≠ 0) :
    prodDef_90 x k ≤ prodDef_90 x' k' := by
  unfold prodDef_90
  calc ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x then p ^ 2 else p)
      ≤ ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod fun p _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (h1.trans hx) h2
        · exact Nat.le_self_pow two_ne_zero p
        · exact le_rfl
    _ ≤ ∏ p ∈ k'.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod_of_subset_of_one_le
          (Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hk) (Int.natAbs_ne_zero.mpr hk'))
          fun p hp _ => ?_
        have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        split_ifs
        · exact h1.trans (Nat.le_self_pow two_ne_zero p)
        · exact h1

private theorem core_arithmetic_le_lem_1968 {x a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    prodDef_90 x (a * b) ≤ prodDef_90 x a * prodDef_90 x b := by
  unfold prodDef_90
  rw [Int.natAbs_mul,
    Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  have h1 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  split_ifs
  · positivity
  · exact h1

private theorem core_arithmetic_le_lem_2848 (x : ℤ) : prodDef_90 x 1728 ≤ 36 := by
  have h : (1728 : ℤ).natAbs.primeFactors = {2, 3} := by
    rw [show (1728 : ℤ).natAbs = 2 ^ 6 * 3 ^ 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  unfold prodDef_90
  rw [h, Finset.prod_pair (by norm_num)]
  split_ifs <;> norm_num

public theorem core_arithmetic_eq_lem_23686 : IsAbelianHeightsLePred20 := by
  intro ε K hε h_le_hyp_15370 hK nat_deg_eq_of_mvpoly_poly_lem_12 h_step_hyp_59230 W hΔ artin_galois_exists_of_submodule_matrix_lem
  classical
  let P : ℕ → Prop := fun u => 0 < u ∧ (u : ℤ) ^ 4 ∣ W.c₄ ∧ (u : ℤ) ^ 6 ∣ W.c₆
  have hP1 : P 1 := ⟨one_pos, by simp, by simp⟩
  have h_val_hyp_196 : P (Nat.findGreatest P 6) := Nat.findGreatest_spec (by norm_num) hP1
  have hmax : ∀ v, P v → v ≤ Nat.findGreatest P 6 := fun v core_arithmetic_eq_lem_15176 =>
    Nat.le_findGreatest (nat_deg_eq_of_mvpoly_poly_lem_12 W hΔ artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1 core_arithmetic_eq_lem_15176.2.2) core_arithmetic_eq_lem_15176
  have h_ne_zero_hyp_1914 : Nat.findGreatest P 6 ≤ 6 := Nat.findGreatest_le 6
  generalize Nat.findGreatest P 6 = u at h_val_hyp_196 hmax h_ne_zero_hyp_1914
  obtain ⟨hu0, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h_val_hyp_196
  have hk : 1728 * W.Δ = (u : ℤ) ^ 12 * (x ^ 3 - y ^ 2) := by
    rw [W.c_relation, hx, hy]; ring
  have core_arithmetic_exists_lem_758 : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hΔ (by omega)
  have hxy : x ^ 3 ≠ y ^ 2 := fun h => core_arithmetic_exists_lem_758 (by rw [h, sub_self])
  have h_step_hyp_26672 : IsPrimeDvdPred4 x y := by
    rintro p hp ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hle := hmax (p * u) ⟨Nat.mul_pos hp.pos hu0,
      ⟨a, by rw [hx, ha]; push_cast; ring⟩, ⟨b, by rw [hy, hb]; push_cast; ring⟩⟩
    have := hp.two_le
    nlinarith
  have h1728 : (1728 : ℤ) ≠ 0 := by norm_num
  have h_diff_on_diff_eventually_hyp : prodDef_90 x (x ^ 3 - y ^ 2) ≤ 36 * abelianHeightsDef_422 W :=
    calc prodDef_90 x (x ^ 3 - y ^ 2) ≤ prodDef_90 W.c₄ (1728 * W.Δ) :=
          core_arithmetic_le_lem_6234 ⟨(u : ℤ) ^ 4, by rw [hx]; ring⟩ ⟨(u : ℤ) ^ 12, by rw [hk]; ring⟩
            (mul_ne_zero h1728 hΔ)
      _ ≤ prodDef_90 W.c₄ 1728 * prodDef_90 W.c₄ W.Δ := core_arithmetic_le_lem_1968 h1728 hΔ
      _ ≤ 36 * abelianHeightsDef_422 W := Nat.mul_le_mul_right _ (core_arithmetic_le_lem_2848 _)
  have hL : max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) =
      (u : ℤ) ^ 12 * max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := by
    have e1 : |W.c₄| ^ 3 = (u : ℤ) ^ 12 * |x| ^ 3 := by
      rw [hx, abs_mul, abs_pow, Nat.abs_cast]; ring
    have e2 : W.c₆ ^ 2 = (u : ℤ) ^ 12 * y ^ 2 := by rw [hy]; ring
    have matrix_linear_eq_lem_9940 : 1728 * |W.Δ| = (u : ℤ) ^ 12 * |x ^ 3 - y ^ 2| := by
      rw [show (1728 : ℤ) * |W.Δ| = |1728 * W.Δ| by rw [abs_mul]; norm_num, hk, abs_mul,
        abs_pow, Nat.abs_cast]
    rw [e1, e2, matrix_linear_eq_lem_9940, ← mul_max_of_nonneg _ _ (by positivity),
      ← mul_max_of_nonneg _ _ (by positivity)]
  have hH := h_step_hyp_59230 x y hxy h_step_hyp_26672
  rw [hL, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  set M : ℤ := max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2|
  have prop_fld_1538 : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_max_of_le_right (abs_nonneg _) : (0 : ℤ) ≤ M)
  have ha : 0 < (1 - 5 * ε) / 6 := by linarith
  have h_step_hyp_33186 : K * (prodDef_90 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε) ≤
      K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h_diff_on_diff_eventually_hyp)
      (by linarith)) (by linarith)
  have hMb : (M : ℝ) ≤ (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) :=
    calc (M : ℝ) = ((M : ℝ) ^ ((1 - 5 * ε) / 6)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          (Real.rpow_rpow_inv prop_fld_1538 ha.ne').symm
      _ ≤ (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg prop_fld_1538 _) (hH.trans h_step_hyp_33186) (inv_nonneg.mpr ha.le)
      _ = (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by rw [inv_div]
  have h_step_hyp_59730 : (u : ℝ) ^ 12 ≤ 6 ^ 12 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h_ne_zero_hyp_1914) 12
  exact mul_le_mul h_step_hyp_59730 hMb prop_fld_1538 (by positivity)

end Corollaries
