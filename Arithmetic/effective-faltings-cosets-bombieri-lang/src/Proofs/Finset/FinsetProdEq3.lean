module

public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_eq_lem_15432 {m : ℕ} (hm : m ≠ 0) :
    auxDef_3499 2 (m / prodDef_62 m) ∧ prodDef_62 m * (m / prodDef_62 m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have h_step_40041 : prodDef_62 m * Q = m := by
    calc prodDef_62 m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < prodDef_62 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_step_40041 ▸ hm))
  have aux_sym_2075 : m / prodDef_62 m = Q := Nat.div_eq_of_eq_mul_right he h_step_40041.symm
  rw [aux_sym_2075]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl h_step_28002 ↦ ?_⟩, h_step_40041⟩
  obtain ⟨p, hp, aux_sym_2101⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 h_step_28002
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow aux_sym_2101)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

private theorem aux_le_lem_8086 (h_step_53332 : auxDef_6523) (h_step_27684 : auxDef_6201)
    {m : ℕ} (hm : m ≠ 0) : aux_sym_9553 m ^ 2 * (m / prodDef_62 m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_step_40041⟩ := aux_eq_lem_15432 hm
  set Q := m / prodDef_62 m
  have he : 0 < prodDef_62 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_step_40041 ▸ hm))
  have h_step_3470 : aux_sym_9553 m ≤ prodDef_62 m * aux_sym_9553 Q :=
    calc aux_sym_9553 m = aux_sym_9553 (prodDef_62 m * Q) := by rw [h_step_40041]
      _ ≤ aux_sym_9553 (prodDef_62 m) * aux_sym_9553 Q := h_step_53332.1 _ _
      _ ≤ prodDef_62 m * aux_sym_9553 Q := Nat.mul_le_mul_right _ (h_step_53332.2.2.1 _ he)
  calc aux_sym_9553 m ^ 2 * Q ≤ (prodDef_62 m * aux_sym_9553 Q) ^ 2 * Q := by gcongr
    _ = prodDef_62 m ^ 2 * (aux_sym_9553 Q ^ 2 * Q) := by ring
    _ ≤ prodDef_62 m ^ 2 * (Q * Q) := by gcongr; exact h_step_27684 2     Q hQ
    _ = (prodDef_62 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_step_40041]

theorem aux_lem_4657 : auxDef_12019 := by
  intro h_step_53332 h_step_27684 ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have aux_sym_5406 : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := aux_eq_lem_15432 hm0.ne'
  set P := m / prodDef_62 m
  have hR : aux_sym_9553 (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : aux_sym_9553 (m * a ^ n) ≤ aux_sym_9553 m * a := (h_step_53332.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((h_step_53332.2.1 a n (by omega)).le.trans (h_step_53332.2.2.1 a (by omega)))
    calc aux_sym_9553 (m * a ^ n) ^ 2 * P ≤ (aux_sym_9553 m * a) ^ 2 * P := by gcongr
      _ = aux_sym_9553 m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact aux_le_lem_8086                   h_step_53332 h_step_27684 hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have h_step_8783 := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at h_step_8783
  push_cast at h_step_8783
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h_step_37854 : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((aux_sym_9553 (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with aux_sym_3785 | aux_sym_3785
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((aux_sym_9553 (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h_step_8783 2
    have aux_sym_4200 : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul h_step_37854.le, ← Real.rpow_add h_step_37854, ← Real.rpow_add h_step_37854]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((aux_sym_9553 (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((aux_sym_9553 (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [aux_sym_4200]; ring
    have h_step_26073 := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := h_step_26073
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end AuxNs3019
