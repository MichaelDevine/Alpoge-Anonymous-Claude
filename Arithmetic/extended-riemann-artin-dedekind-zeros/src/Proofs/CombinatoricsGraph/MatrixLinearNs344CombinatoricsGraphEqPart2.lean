module
public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem combinatorics_graph_eq_lem_4744 (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum,
    Finset.sum_eq_single_of_mem (n, 0) (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n))]
  · simp
  rintro ⟨a, b⟩ hab coeff_ne_zero_of_val_lem
  have hab' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  have hb : b ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem (by simp_all)
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (n := J) (Fact.out : p.Prime) hb (by omega)
  rw [Int.cast_mul, Ring.choose_natCast, hc]
  simp

theorem combinatorics_graph_eq_lem_3716 (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, combinatorics_graph_eq_lem_4744 K p _ hn, ih]

theorem abs_lt_lem_24 (m j i : ℕ) :
    ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [(CharP.natCast_eq_natCast K p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ih, Nat.div_div_eq_div_mul]

theorem combinatorics_graph_eq_lem_2512 (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : i < p ^ i := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hn : p ^ j * i < p ^ (j + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hi (pow_pos hp j)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -m ≤ k := ⟨(-m).toNat, Int.self_le_toNat _⟩
  rw [← combinatorics_graph_eq_lem_3716 K p m hn k, ← combinatorics_graph_eq_lem_3716 K p (m / (p ^ j : ℕ)) hi k]
  have log_height_le_lem_26 : m / ((p ^ j : ℕ) : ℤ) + ((p ^ i * k : ℕ) : ℤ)
      = (m + ((p ^ (j + i) * k : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) := by
    rw [pow_add, mul_assoc, Nat.cast_mul (p ^ j),
      Int.add_mul_ediv_left _ _ (by exact_mod_cast (pow_pos hp j).ne')]
  have h0 : 0 ≤ m + ((p ^ (j + i) * k : ℕ) : ℤ) := by
    have : k ≤ p ^ (j + i) * k := Nat.le_mul_of_pos_left k (pow_pos hp _)
    omega
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [log_height_le_lem_26, hN, ← Int.natCast_div, Ring.choose_natCast, Ring.choose_natCast]
  simpa using abs_lt_lem_24 K p N j i

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
