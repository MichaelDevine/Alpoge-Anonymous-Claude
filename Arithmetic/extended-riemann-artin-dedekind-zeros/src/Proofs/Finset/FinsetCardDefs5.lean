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
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma aux_decl_373 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    AuxNs6858 c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have h_step_17376 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact aux_decl_287 (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (aux_le_lem_523 c I).trans (by rw [pow_one, hz]; exact aux_decl_287 (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (aux_decl_287 hI).trans h_step_17376
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have aux_sym_5488 : d * 2 ≤ z ^ (d + 1) := aux_lem_1546 (aux_le_lem_1591 d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact aux_decl_287 (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ h_step_17376,
    top (aux_lem_1546 (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 c) (Nat.lt_two_pow_self.le.trans h_step_17376)) aux_sym_5488) z.pow_one.ge),
    top (aux_lem_1546 (aux_lem_1546 (aux_lem_1546 hc1 (aux_le_lem_1591 c)) aux_sym_5488) (aux_sym_7340 z.pow_one.ge le_rfl)),
    top (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 c) h_step_17376) z.pow_one.ge), top (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 d) aux_sym_5488) z.pow_one.ge),
    top (aux_sym_7340 (aux_sym_7340 (aux_sym_7340 (aux_lem_1546 hc1 (aux_sym_7340 z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (aux_lem_1546 (aux_le_lem_1591 d) (aux_lem_1546 h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (aux_le_lem_523 c I) (by have := aux_decl_287 hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact aux_decl_287 (by nlinarith)

lemma aux_sym_7415 {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (aux_decl_287 (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (aux_le_lem_523 c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end aux_sym_4249.AuxNs385.AuxNs429
