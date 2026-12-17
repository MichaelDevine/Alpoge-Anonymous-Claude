module

public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure AuxNs6858 (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  aux_sym_8943 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma aux_le_lem_523 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma aux_decl_373 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    AuxNs6858 c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have aux_sym_8230 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact aux_decl_287 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (aux_le_lem_523 c I).trans (aux_decl_287 (by omega))
  have aux_sym_619 : 2 ≤ z := le_trans (aux_decl_287 hI : 2 ^ 1 ≤ _) (aux_sym_8230.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨aux_sym_619⟩
  have aux_sym_5578 : z ≤ z ^ 1 := (pow_one z).ge
  have aux_sym_2279 : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans aux_sym_8230
  have aux_sym_1289 : d * 2 ≤ z ^ (d + 2) := aux_lem_1546 (aux_le_lem_1591 _) (aux_le_lem_1591 _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (aux_sym_2007 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact aux_decl_287 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨aux_sym_619, fun α hα => ?_, aux_sym_8230.trans_eq (pow_one z), top (aux_lem_1546 (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 c) aux_sym_2279) aux_sym_1289) aux_sym_5578) (by omega),
    top (aux_lem_1546 (aux_lem_1546 (aux_lem_1546 zc (aux_le_lem_1591 c)) aux_sym_1289) (aux_sym_7340 aux_sym_5578 le_rfl)) (by omega),
    top (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 c) aux_sym_8230) aux_sym_5578) (by omega), top (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 d) aux_sym_1289) aux_sym_5578) (by omega),
    top (aux_sym_7340 (aux_sym_7340 (aux_sym_7340 (aux_lem_1546 zc (aux_sym_7340 aux_sym_5578 le_rfl)) (aux_le_lem_1591 1)) (aux_lem_1546 (aux_le_lem_1591 d) (aux_lem_1546 (aux_le_lem_1591 2) aux_sym_5578))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (aux_le_lem_523 c I) (le_trans ?_ (aux_decl_287 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma aux_sym_7415 {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (aux_decl_287 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (aux_le_lem_523 c I)
    (by positivity)

end
end aux_sym_4249.AuxNs385.AuxNs429
