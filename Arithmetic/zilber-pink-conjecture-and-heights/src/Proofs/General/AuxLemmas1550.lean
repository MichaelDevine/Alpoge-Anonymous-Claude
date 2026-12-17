import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_5247
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def aux_sym_5800 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem aux_sym_5800.mono (h : aux_sym_5800 c f) (l : c ≤ c') : aux_sym_5800 c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : aux_sym_6058 R)
include B
theorem aux_sym_9339 : aux_sym_5800 (A j R) fun x => x := aux_sym_5800.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (AuxNs4961.aux_sym_2745 B (by decide))
theorem aux_sym_2030 (h : a ≤ A j R) : aux_sym_5800 (A j R) fun _ => a := aux_sym_5800.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem aux_decl_233 : aux_sym_5800 (A j R) fun _ => 1 := by simpa using aux_sym_2030 B (a := 1) (AuxNs4961.aux_sym_2745 B (by decide))
theorem aux_decl_287 : aux_sym_5800 (A j R) fun _ => 2 := aux_sym_2030 B (a := 2) (AuxNs4961.aux_sym_2745 B (by decide))
theorem aux_decl_77 (p : aux_sym_5800 (A j R) f) (q : aux_sym_5800 (A j R) g) : aux_sym_5800 (A (j + 1) R) fun x => f x + g x := aux_sym_5800.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (AuxNs4961.ad B le_rfl (AuxNs4961.aux_sym_2745 B (by decide)))
theorem pm (p : aux_sym_5800 (A j R) f) (q : aux_sym_5800 (A j R) g) : aux_sym_5800 (A (j + 1) R) fun x => f x * g x := aux_sym_5800.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (AuxNs4961.ad B le_rfl le_rfl)
theorem aux_sym_9569 (p : aux_sym_5800 (A j R) f) (h : a ≤ A j R) : aux_sym_5800 (A (j + 1) R) fun x => f x ^ a := aux_sym_5800.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (AuxNs4961.aux_sym_255 B le_rfl h)
end aux_sym_4729.aux_sym_5247
