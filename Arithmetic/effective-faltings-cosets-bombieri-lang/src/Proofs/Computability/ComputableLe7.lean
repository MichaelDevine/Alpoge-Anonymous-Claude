import Proofs.General.AuxLemmas342
import Proofs.General.ExpLe
import Proofs.General.AuxLemmas1178
import Proofs.General.AuxLemmas1169
import Proofs.Prime.CoprimeLog2

namespace aux_sym_5167.aux_sym_319
open aux_sym_4157

theorem aux_le_lem_2658 {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : aux_sym_8097 h x ≤ aux_sym_8097 h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.AuxNs6786.aux_lem_28060 h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem computable_lem_593 (h : ℕ) : Primrec (aux_sym_8097 h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem aux_lem_27015 {d : ℕ} {ε A A' : ℝ} (h : aux_sym_6738 d ε A) (hA : A ≤ A') : aux_sym_6738 d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (aux_sym_349.aux_le_lem_4573 F))))

theorem aux_lem_16049 {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 h x : ℕ) :=
  fun a b c ha hb hab e => (aux_lem_13727 n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_2658 hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem aux_lem_11865 {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : aux_sym_6738 d (1 / (t + 1)) (aux_sym_8097 h (c * 2 ^ d * (t + 2)) : ℕ) :=
  aux_lem_27015 (aux_lem_8185 d t) (Nat.cast_le.2 (aux_le_lem_2658 hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem aux_lem_21180 : auxDef_3913 := fun n => aux_lem_16049 n le_rfl (by omega)
theorem aux_lem_20074 : auxDef_2432 := fun n => aux_lem_16049 n le_rfl (by omega)
theorem aux_lem_14280 : auxDef_12648 := fun n => aux_lem_16049 n (by norm_num) (by omega)
theorem aux_lem_10999 : auxDef_7864 := fun n => aux_lem_16049 n (by norm_num) (by omega)
theorem aux_lem_7511 : computableDef_115 :=
  ⟨fun n => aux_sym_8097 3 (12 * n + 90), ((computable_lem_593 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, aux_lem_13727⟩
theorem aux_lem_7530 : coprimeLogDef_6 := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (aux_lem_11183 a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem aux_lem_5219 : auxDef_9993 := fun d t => aux_lem_11865 d t le_rfl (by norm_num)
theorem aux_lem_19008 : auxDef_11047 := fun d t => aux_lem_11865 d t (by norm_num) (by norm_num)
theorem aux_lem_11609 : auxDef_5742 := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact aux_lem_11865 d t (by norm_num) (by norm_num)
theorem aux_lem_26571 : computableDef_123 := by
  have pow : Primrec fun d : ℕ => 2 ^ d := computable_lem_593 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => aux_sym_8097 2 (c * 2 ^ d * (t + 2)) :=
    (computable_lem_593 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, aux_lem_8185⟩
theorem aux_lem_7621 : computableDef_129 :=
  let ⟨A, hA, h⟩ := aux_lem_26571
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem aux_sym_250 : auxDef_122 := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (aux_lem_8185 d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (le_of_number_field_lem_37 x)) le_rfl)⟩

end aux_sym_5167.aux_sym_319
