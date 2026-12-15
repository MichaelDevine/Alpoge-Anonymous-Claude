module
public import Proofs.CoreArithmetic.CorollariesCardProdLe

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def monoDef_22 (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem mono_eq_lem_12 (k : ℕ) : Monotone (monoDef_22 k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma core_arithmetic_eq_lem_22310 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem combinatorics_graph_ne_zero_lem_398 : Primrec₂ monoDef_22 :=
  core_arithmetic_eq_lem_22310.comp (Primrec.nat_mul.comp (core_arithmetic_eq_lem_22310.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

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

theorem combinatorics_graph_le_lem_1140 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) {n d k y l : ℕ}
    (h : IsCoprimeLePred12 n d k y l) (artin_galois_exists_lem_838 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ monoDef_22 k (K k (k ^ k) 3) ∧ d ≤ monoDef_22 k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with h_step_hyp_53444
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
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := card_prod_le_of_coprime_lem hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [mvpoly_poly_tot_deg_le_lem_206, combinatorics_graph_le_lem_2282 y h_ne_zero_hyp_608, ← Nat.cast_max, ← hm, ← h_step_hyp_53444] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have complex_analytic_lt_lem_12 : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [complex_analytic_lt_lem_12] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := combinatorics_graph_le_lem_2188 d k hn
      rw [hy, h0, zero_pow h_ne_zero_hyp_608] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (naturalRadical y : ℝ) ≤ y := by exact_mod_cast combinatorics_graph_le_lem_2510 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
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
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * naturalRadical y := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left h_step_hyp_37882 hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le schemes_curves_mem_lem_272 h_le_hyp_14162) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_lt_hyp_344]
    congr 1
    ring
  have h_step_hyp_48920 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_abs_hyp_162 matrix_linear_eq_lem_5150
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left h_step_hyp_48920 hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_le_hyp_3382 : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_lt_hyp_344.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have h_abs_le_hyp_60 : m ≤ monoDef_22 k c := by
    unfold monoDef_22
    exact_mod_cast h_le_hyp_3382
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_abs_le_hyp_60, ((le_max_right n d).trans_eq hm.symm).trans h_abs_le_hyp_60⟩

end Corollaries
