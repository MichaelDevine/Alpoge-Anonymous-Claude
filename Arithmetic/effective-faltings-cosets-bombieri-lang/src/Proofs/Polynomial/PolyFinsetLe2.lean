module
public import Proofs.Polynomial.PolyExpLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs1412

theorem aux_le_lem_8280 (m : ℕ) : (1 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 m : ℝ) := by
  have h : 0 < aux_sym_4157.aux_sym_9553 m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem aux_le_lem_8587 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem aux_le_lem_4175 {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end AuxNs1412

open AuxNs1412 in
theorem aux_lem_25498 : AuxNs1412 := by
  intro f hd n a b aux_sym_8036
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp aux_sym_8036).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (aux_le_lem_8587 hb) (aux_le_lem_4175 hd n)
    _ ≤ _ := aux_le_lem_8280 _

end aux_sym_5167.AuxNs6011.AuxNs3439
