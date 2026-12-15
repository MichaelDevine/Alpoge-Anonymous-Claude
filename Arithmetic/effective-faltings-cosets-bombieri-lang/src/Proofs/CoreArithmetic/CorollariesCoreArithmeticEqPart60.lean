module

public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_eq_lem_23938 {m : ℕ} (hm : m ≠ 0) :
    IsArtinGaloisExistsPred114 2 (m / prodDef_132 m) ∧ prodDef_132 m * (m / prodDef_132 m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have h_le_hyp_11174 : prodDef_132 m * Q = m := by
    calc prodDef_132 m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < prodDef_132 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_le_hyp_11174 ▸ hm))
  have log_height_le_lem_26 : m / prodDef_132 m = Q := Nat.div_eq_of_eq_mul_right he h_le_hyp_11174.symm
  rw [log_height_le_lem_26]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl h_le_hyp_7830 ↦ ?_⟩, h_le_hyp_11174⟩
  obtain ⟨p, hp, combinatorics_graph_ne_zero_lem_98⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 h_le_hyp_7830
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow combinatorics_graph_ne_zero_lem_98)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

private theorem core_arithmetic_le_lem_5206 (h_eq_hyp_9320 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_31388 : IsPolynomialRingsLePred86)
    {m : ℕ} (hm : m ≠ 0) : naturalRadical m ^ 2 * (m / prodDef_132 m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_le_hyp_11174⟩ := core_arithmetic_eq_lem_23938 hm
  set Q := m / prodDef_132 m
  have he : 0 < prodDef_132 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_le_hyp_11174 ▸ hm))
  have h_integral_hyp_2 : naturalRadical m ≤ prodDef_132 m * naturalRadical Q :=
    calc naturalRadical m = naturalRadical (prodDef_132 m * Q) := by rw [h_le_hyp_11174]
      _ ≤ naturalRadical (prodDef_132 m) * naturalRadical Q := h_eq_hyp_9320.1 _ _
      _ ≤ prodDef_132 m * naturalRadical Q := Nat.mul_le_mul_right _ (h_eq_hyp_9320.2.2.1 _ he)
  calc naturalRadical m ^ 2 * Q ≤ (prodDef_132 m * naturalRadical Q) ^ 2 * Q := by gcongr
    _ = prodDef_132 m ^ 2 * (naturalRadical Q ^ 2 * Q) := by ring
    _ ≤ prodDef_132 m ^ 2 * (Q * Q) := by gcongr; exact h_step_hyp_31388 2     Q hQ
    _ = (prodDef_132 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_le_hyp_11174]

theorem core_arithmetic_eq_lem_3576 : IsPolynomialRingsLePred178 := by
  intro h_eq_hyp_9320 h_step_hyp_31388 ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have deriv_coeff_nat_deg_le_lem_6 : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := core_arithmetic_eq_lem_23938 hm0.ne'
  set P := m / prodDef_132 m
  have hR : naturalRadical (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : naturalRadical (m * a ^ n) ≤ naturalRadical m * a := (h_eq_hyp_9320.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((h_eq_hyp_9320.2.1 a n (by omega)).le.trans (h_eq_hyp_9320.2.2.1 a (by omega)))
    calc naturalRadical (m * a ^ n) ^ 2 * P ≤ (naturalRadical m * a) ^ 2 * P := by gcongr
      _ = naturalRadical m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact core_arithmetic_le_lem_5206                   h_eq_hyp_9320 h_step_hyp_31388 hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have h_eq_hyp_1510 := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at h_eq_hyp_1510
  push_cast at h_eq_hyp_1510
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h_ne_zero_hyp_1368 : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with prop_fld_734 | prop_fld_734
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h_eq_hyp_1510 2
    have matrix_linear_eq_lem_5150 : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul h_ne_zero_hyp_1368.le, ← Real.rpow_add h_ne_zero_hyp_1368, ← Real.rpow_add h_ne_zero_hyp_1368]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [matrix_linear_eq_lem_5150]; ring
    have h_step_hyp_29500 := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := h_step_hyp_29500
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end Corollaries
