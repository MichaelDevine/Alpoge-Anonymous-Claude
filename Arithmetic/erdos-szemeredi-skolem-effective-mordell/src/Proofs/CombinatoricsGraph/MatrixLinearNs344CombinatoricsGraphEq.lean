module

public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem combinatorics_graph_eq_lem_4744 (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab coeff_ne_zero_of_val_lem
    have hab : a + b = n := by simpa using hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact coeff_ne_zero_of_val_lem (by simpa using hab)
    have hdvd : p ∣ (p ^ J).choose b := (Fact.out : p.Prime).dvd_choose_pow hb (by omega)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast, (CharP.cast_eq_zero_iff K p _).2 hdvd, mul_zero]
  · simp

theorem combinatorics_graph_eq_lem_3716 (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, combinatorics_graph_eq_lem_4744 K p _ hn, ih]

theorem abs_lt_lem_24 (m j i : ℕ) : ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := p ^ (j + 1) * i) (p := p)
    rw [show p ^ (j + 1) * i = p * (p ^ j * i) by ring, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp] at h
    rw [show p ^ (j + 1) * i = p * (p ^ j * i) by ring, (CharP.natCast_eq_natCast K p).2 h, ih,
      Nat.div_div_eq_div_mul, pow_succ']

theorem combinatorics_graph_eq_lem_2512 (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hj : 0 < p ^ j := by positivity
  have hi : i < p ^ i := Nat.lt_pow_self hp
  have hji : p ^ j * i < p ^ (j + i) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hi hj
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = m + (p ^ (j + i) * m.natAbs : ℕ) := by
    refine ⟨_, Int.toNat_of_nonneg ?_⟩
    have : m.natAbs ≤ p ^ (j + i) * m.natAbs := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have log_height_le_lem_26 : ((m' / p ^ j : ℕ) : ℤ) = m / (p ^ j : ℕ) + (p ^ i * m.natAbs : ℕ) := by
    rw [Int.natCast_ediv, hm', pow_add, mul_assoc, Nat.cast_mul, Int.add_mul_ediv_left _ _ (by exact_mod_cast hj.ne')]
  rw [← combinatorics_graph_eq_lem_3716 K p m hji m.natAbs, ← combinatorics_graph_eq_lem_3716 K p _ hi m.natAbs, ← hm', ← log_height_le_lem_26,
    Ring.choose_natCast, Ring.choose_natCast, Int.cast_natCast, Int.cast_natCast, abs_lt_lem_24]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
