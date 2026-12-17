import Proofs.General.AuxLemmas1550

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_5247
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem aux_sym_4565 (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨AuxNs4961.up p.1 e, p.2⟩
theorem aux_decl_311 (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := AuxNs4961.aux_eq_lem_6854 ▸ h
variable (B : aux_sym_6058 R)
include B
theorem aux_sym_838 : aux_sym_5800 (A j R) fun _ => 3 := aux_sym_2030 B (a := 3) (AuxNs4961.aux_sym_2745 B (by decide))
theorem aux_sym_297 {a : ℝ} (h : |a| ≤ R) : aux_sym_5800 (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (aux_sym_2030 B (AuxNs4961.aux_sym_151 le_rfl) x p))
theorem aux_sym_4631 (h : aux_sym_5800 (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end aux_sym_4729.aux_sym_5247
