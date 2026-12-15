module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs732

theorem core_arithmetic_le_lem_5322 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement.naturalRadical m : ℝ) := by
  have h : 0 < AbcStatement.naturalRadical m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem abs_le_lem_2000 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem core_arithmetic_le_lem_2748 {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end CoreArithmeticNs732

open CoreArithmeticNs732 in
theorem core_arithmetic_ne_zero_lem_602 : CoreArithmeticNs732 := by
  intro f hd n a b coeff_ne_zero_of_val_lem
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp coeff_ne_zero_of_val_lem).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (abs_le_lem_2000 hb) (core_arithmetic_le_lem_2748 hd n)
    _ ≤ _ := core_arithmetic_le_lem_5322 _

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
