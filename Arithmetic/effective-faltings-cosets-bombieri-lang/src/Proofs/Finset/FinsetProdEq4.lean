module
public import Proofs.Computability.PrimeLogComputable2
public import Proofs.Finset.FinsetLt3

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

namespace AuxNs5484

theorem aux_eq_lem_15432 {m : ℕ} (hm : m ≠ 0) :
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

theorem aux_le_lem_8086 (h_step_27684 : auxDef_6201) {m : ℕ} (hm : m ≠ 0) :
    aux_sym_9553 m ^ 2 * (m / prodDef_62 m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_step_40041⟩ := aux_eq_lem_15432 hm
  set Q := m / prodDef_62 m
  have he : 0 < prodDef_62 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_step_40041 ▸ hm))
  have h_step_3470 : aux_sym_9553 m ≤ prodDef_62 m * aux_sym_9553 Q :=
    calc aux_sym_9553 m = aux_sym_9553 (prodDef_62 m * Q) := by rw [h_step_40041]
      _ ≤ aux_sym_9553 (prodDef_62 m) * aux_sym_9553 Q := aux_lem_12870.1 _ _
      _ ≤ prodDef_62 m * aux_sym_9553 Q := Nat.mul_le_mul_right _ (aux_lem_12870.2.2.1 _ he)
  calc aux_sym_9553 m ^ 2 * Q ≤ (prodDef_62 m * aux_sym_9553 Q) ^ 2 * Q := by gcongr
    _ = prodDef_62 m ^ 2 * (aux_sym_9553 Q ^ 2 * Q) := by ring
    _ ≤ prodDef_62 m ^ 2 * (Q * Q) := by gcongr; exact h_step_27684 2     Q hQ
    _ = (prodDef_62 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_step_40041]

theorem aux_le_lem_2200 (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end AuxNs5484

open AuxNs5484 in
theorem aux_lem_6901 : AuxNs5484 := by
  intro h_step_27684 k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have h_step_37854 : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := aux_le_lem_2200 k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := aux_eq_lem_15432 hm0.ne'
  set P := m / prodDef_62 m
  have hR : aux_sym_9553 m ^ 2 * P ≤ m ^ 2 := aux_le_lem_8086 h_step_27684 hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((aux_sym_9553 m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((aux_sym_9553 m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have aux_sym_4200 : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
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
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [aux_sym_4200]; ring
  have h_step_26073 := le_of_mul_le_mul_right key (by positivity)
  calc ((m / prodDef_62 m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := h_step_26073
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((auxDef_9705 k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [auxDef_9705, m]
          push_cast
          ring

end aux_sym_5167.AuxNs3164.AuxNs3439
