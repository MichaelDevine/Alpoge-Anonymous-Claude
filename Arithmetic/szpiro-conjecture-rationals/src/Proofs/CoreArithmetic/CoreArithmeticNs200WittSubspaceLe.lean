import Proofs.CoreArithmetic.Arithmetic2Prime
import Proofs.CoreArithmetic.EAbsLe2044
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEqPart3
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEq
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEqPart4

namespace Arithmetic2.CoreArithmeticNs200
open AbcStatement

theorem witt_subspace_le_of_mono_lem {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : tower h x ≤ tower h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.CoreArithmeticNs3956.core_arithmetic_le_lem_5722 h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem abs_le_lem_1678 (h : ℕ) : Primrec (tower h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem core_arithmetic_eq_lem_20890 {d : ℕ} {ε A A' : ℝ} (h : ArtinGaloisNs1958 d ε A) (hA : A ≤ A') : ArtinGaloisNs1958 d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (WittSubspaceNs70.discr_abs_le_lem_18 F))))

theorem core_arithmetic_le_lem_3326 {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : NaturalInequalityAt (1 / (n + 1)) (tower h x : ℕ) :=
  fun a b c ha hb hab e => (core_arithmetic_eq_lem_10600 n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (witt_subspace_le_of_mono_lem hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem core_arithmetic_eq_lem_9162 {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : ArtinGaloisNs1958 d (1 / (t + 1)) (tower h (c * 2 ^ d * (t + 2)) : ℕ) :=
  core_arithmetic_eq_lem_20890 (core_arithmetic_eq_lem_6320 d t) (Nat.cast_le.2 (witt_subspace_le_of_mono_lem hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem core_arithmetic_eq_lem_16352 : IsCoreArithmeticEqPred820 := fun n => core_arithmetic_le_lem_3326 n le_rfl (by omega)
theorem core_arithmetic_eq_lem_15546 : IsCoreArithmeticEqPred500 := fun n => core_arithmetic_le_lem_3326 n le_rfl (by omega)
theorem core_arithmetic_eq_lem_11034 : IsCoreArithmeticEqPred2736 := fun n => core_arithmetic_le_lem_3326 n (by norm_num) (by omega)
theorem core_arithmetic_eq_lem_8500 : IsCoreArithmeticEqPred1682 := fun n => core_arithmetic_le_lem_3326 n (by norm_num) (by omega)
theorem core_arithmetic_eq_lem_5816 : IsComputableExistsPred136 :=
  ⟨fun n => tower 3 (12 * n + 90), ((abs_le_lem_1678 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, core_arithmetic_eq_lem_10600⟩
theorem core_arithmetic_eq_lem_5828 : IsLogCoprimeLePred6 := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (core_arithmetic_eq_lem_8644 a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem core_arithmetic_eq_lem_4024 : IsCoreArithmeticEqPred2102 := fun d t => core_arithmetic_eq_lem_9162 d t le_rfl (by norm_num)
theorem core_arithmetic_eq_lem_14688 : IsCoreArithmeticEqPred2346 := fun d t => core_arithmetic_eq_lem_9162 d t (by norm_num) (by norm_num)
theorem core_arithmetic_eq_lem_8960 : IsCoreArithmeticEqPred1212 := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact core_arithmetic_eq_lem_9162 d t (by norm_num) (by norm_num)
theorem core_arithmetic_eq_lem_20482 : IsComputableExistsPred148 := by
  have pow : Primrec fun d : ℕ => 2 ^ d := abs_le_lem_1678 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => tower 2 (c * 2 ^ d * (t + 2)) :=
    (abs_le_lem_1678 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, core_arithmetic_eq_lem_6320⟩
theorem core_arithmetic_eq_lem_5876 : IsComputableExistsPred154 :=
  let ⟨A, hA, h⟩ := core_arithmetic_eq_lem_20482
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem ncard_eq_lem : Uniform2 := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (core_arithmetic_eq_lem_6320 d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (log_le_lem_490 x)) le_rfl)⟩

end Arithmetic2.CoreArithmeticNs200
