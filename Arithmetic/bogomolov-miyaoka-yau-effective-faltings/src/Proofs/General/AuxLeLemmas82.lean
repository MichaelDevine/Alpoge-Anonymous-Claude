import Proofs.Finset.FinsetLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly79

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_8712 {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 4 * 2 ^ x ≤ f x) (b : ℕ) :
    (b + 2) ^ (b + 2) ≤ f^[5] b ∧ f (8 + 10 ^ 25 * (b + 1) ^ 2) ≤ f^[5] b := by
  have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
  have sq : ∀ x y, 2 * x ≤ y → x * x ≤ f y := fun x y hy =>
    calc x * x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ ≤ 2 ^ y := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ f y := by have := h y; omega
  have h₁ := lt b
  have h₂ := lt (f b)
  have h₃ := lt (f (f b))
  have h₄ := lt (f (f (f b)))
  have h₅ := lt (f (f (f (f b))))
  change _ ≤ f (f (f (f (f b)))) ∧ _ ≤ f (f (f (f (f b))))
  constructor
  · have a := sq (b + 2) (f b) (by omega)
    have c := h (f (f b))
    have : (b + 2) ^ (b + 2) ≤ 2 ^ f (f b) :=
      calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ ≤ 2 ^ f (f b) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) a
    omega
  · refine hf ?_
    have a : 2 ^ (b + 64) ≤ 2 ^ f (f b) := Nat.pow_le_pow_right (by norm_num) (by
      have c := h (f b)
      have e : 2 ^ (b + 4) ≤ 2 ^ f b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : b < 2 ^ b := Nat.lt_two_pow_self
      rw [pow_add] at e
      omega)
    have c := h (f (f b))
    have e : b < 2 ^ b := Nat.lt_two_pow_self
    rw [pow_add] at a
    have := sq (10 ^ 13 * (b + 1)) (f (f (f b))) (by nlinarith)
    nlinarith [Nat.zero_le b]

theorem aux_le_lem_9497 (x : ℕ) : 4 * 2 ^ x ≤ ack 4 x := by
  have := aux_le_lem_7772 (m := 4) (by norm_num) x
  have := Nat.two_pow_pos x
  omega

theorem aux_lem_3093 : aux_sym_8606 (ack 4)^[5] :=
  ⟨(ack_mono_right 4).iterate 5, fun b => (aux_le_lem_8712 (ack_mono_right 4) aux_le_lem_9497 b).1⟩

theorem aux_le_lem_7570 (g : ℕ) : AuxNs5494.auxDef_7394 g ≤ (ack 4)^[5] g :=
  (aux_le_lem_10278 8 _).trans (aux_le_lem_8712 (ack_mono_right 4) aux_le_lem_9497 g).2

theorem aux_le_lem_5988 (g : ℕ) : aux_sym_1727^[11] (ack 4)^[5] g ≤ ack 16 (g + 5) := by
  rw [Nat.add_comm]
  exact (aux_le_lem_872 (fun _ => le_rfl) 11 g).trans (aux_le_lem_1409 15 5 g)

end aux_sym_5167.aux_sym_7962.AuxNs2938
