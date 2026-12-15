module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2026
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart31

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs3210

theorem core_arithmetic_eq_lem_23938 {m : ℕ} (hm : m ≠ 0) :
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

theorem core_arithmetic_le_lem_5206 (h_step_hyp_31388 : IsPolynomialRingsLePred86) {m : ℕ} (hm : m ≠ 0) :
    naturalRadical m ^ 2 * (m / prodDef_132 m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_le_hyp_11174⟩ := core_arithmetic_eq_lem_23938 hm
  set Q := m / prodDef_132 m
  have he : 0 < prodDef_132 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_le_hyp_11174 ▸ hm))
  have h_integral_hyp_2 : naturalRadical m ≤ prodDef_132 m * naturalRadical Q :=
    calc naturalRadical m = naturalRadical (prodDef_132 m * Q) := by rw [h_le_hyp_11174]
      _ ≤ naturalRadical (prodDef_132 m) * naturalRadical Q := core_arithmetic_eq_lem_9956.1 _ _
      _ ≤ prodDef_132 m * naturalRadical Q := Nat.mul_le_mul_right _ (core_arithmetic_eq_lem_9956.2.2.1 _ he)
  calc naturalRadical m ^ 2 * Q ≤ (prodDef_132 m * naturalRadical Q) ^ 2 * Q := by gcongr
    _ = prodDef_132 m ^ 2 * (naturalRadical Q ^ 2 * Q) := by ring
    _ ≤ prodDef_132 m ^ 2 * (Q * Q) := by gcongr; exact h_step_hyp_31388 2     Q hQ
    _ = (prodDef_132 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_le_hyp_11174]

theorem core_arithmetic_le_lem_1512 (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end CoreArithmeticNs3210

open CoreArithmeticNs3210 in
theorem core_arithmetic_eq_lem_5324 : CoreArithmeticNs3210 := by
  intro h_step_hyp_31388 k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := core_arithmetic_le_lem_1512 k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := core_arithmetic_eq_lem_23938 hm0.ne'
  set P := m / prodDef_132 m
  have hR : naturalRadical m ^ 2 * P ≤ m ^ 2 := core_arithmetic_le_lem_5206 h_step_hyp_31388 hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((naturalRadical m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((naturalRadical m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have matrix_linear_eq_lem_5150 : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [matrix_linear_eq_lem_5150]; ring
  have h_step_hyp_29500 := le_of_mul_le_mul_right key (by positivity)
  calc ((m / prodDef_132 m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := h_step_hyp_29500
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((coreArithmeticDef_2026 k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [coreArithmeticDef_2026, m]
          push_cast
          ring

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
