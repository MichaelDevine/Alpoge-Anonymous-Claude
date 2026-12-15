module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart22
public import Proofs.CoreArithmetic.CorollariesCoprimeProdLe

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma combinatorics_graph_le_lem_2282 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : naturalRadical (y ^ l) = naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow y hl]

private lemma combinatorics_graph_le_lem_2510 {y : ℕ} (hy : 0 < y) : naturalRadical y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma card_prod_le_lem_14 (n d k : ℕ) : prodDef_106 n d k ≤ (k * max n d) ^ k := by
  unfold prodDef_106
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma combinatorics_graph_le_lem_2188 {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < prodDef_106 n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

private lemma combinatorics_graph_le_lem_1430 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ prodDef_106 n d k := by
  have hdvd : n + 1 * d ∣ prodDef_106 n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (combinatorics_graph_le_lem_2188 d k hn) hdvd
  omega

private lemma combinatorics_graph_le_lem_590 (hF : IsCoprimeSeparableNatDegExistsPred8) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, IsCoprimeLePred12 n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := coprime_prod_le_of_card_lem hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h artin_galois_exists_lem_838 => ?_⟩
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have h_abs_hyp_162 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_lt_hyp_344 : (0 : ℝ) < m := by linarith
  have h_eq_hyp_6198 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_ne_zero_hyp_608 : l ≠ 0 := by omega
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [mvpoly_poly_tot_deg_le_lem_206, combinatorics_graph_le_lem_2282 y h_ne_zero_hyp_608, ← Nat.cast_max, ← hm] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := combinatorics_graph_le_lem_2188 d k hn
      rw [hy, h0, zero_pow h_ne_zero_hyp_608] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (naturalRadical y : ℝ) ≤ y := by exact_mod_cast combinatorics_graph_le_lem_2510 hypos
  have h_le_hyp_13334 : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact card_prod_le_lem_14 n d k
  have h_le_hyp_10976 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast h_le_hyp_13334
  have h_step_hyp_37882 : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) h_ne_zero_hyp_608).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h_le_hyp_10976 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have h_le_hyp_14162 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have matrix_linear_eq_lem_5150 : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases artin_galois_exists_lem_838 with h5 | ⟨h4, h3⟩
    · have h_le_hyp_8132 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_eq_hyp_6198
      linarith
    · have h_le_hyp_626 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have h_le_hyp_3848 : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_le_hyp_626
      rw [h_le_hyp_3848] at this ⊢
      linarith
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans polynomial_rings_le_of_mvpoly_poly_lem_152 hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := h_step_hyp_37882
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le schemes_curves_mem_lem_272 h_le_hyp_14162) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_lt_hyp_344]
    congr 1
    ring
  have h_step_hyp_48920 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_abs_hyp_162 matrix_linear_eq_lem_5150
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_48920 hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_le_hyp_3382 : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_lt_hyp_344.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h_abs_le_hyp_60 : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans h_le_hyp_3382 (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_abs_le_hyp_60, ((le_max_right n d).trans_eq hm.symm).trans h_abs_le_hyp_60⟩

theorem abs_le_lem_764 (hF : IsCoprimeSeparableNatDegExistsPred8) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsCoprimeLePred12 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := core_arithmetic_lt_lem_424 hF
  choose B hB using combinatorics_graph_le_lem_590 hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, artin_galois_exists_lem_838⟩
  dsimp only at h artin_galois_exists_lem_838
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, h_step_hyp_38314⟩ := hB k n d y l h artin_galois_exists_lem_838
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_step_hyp_38314.trans hBD
  obtain ⟨core_arithmetic_le_lem_1142, core_arithmetic_exists_lem_828, -, hl, hy⟩ := h
  have h_ne_zero_hyp_608 : l ≠ 0 := by omega
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by rcases artin_galois_exists_lem_838 with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc prodDef_106 n d k ≤ (k * max n d) ^ k := card_prod_le_lem_14 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_ne_zero_hyp_630 : 2 ≤ y ^ l := hy ▸ combinatorics_graph_le_lem_1430 core_arithmetic_le_lem_1142 core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_1694
  have h_step_hyp_55360 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_ne_zero_hyp_608] at h_ne_zero_hyp_630
    · exact h
  have h_step_hyp_50516 : y ≤ X := (Nat.le_self_pow h_ne_zero_hyp_608 y).trans hP
  have h_diff_on_diff_hyp_36 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_step_hyp_55360 l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end Corollaries
