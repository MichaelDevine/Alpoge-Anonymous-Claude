import Mathlib
set_option autoImplicit false

namespace AuxNs2186.AuxNs776
theorem aux_sym_9406 {H : ℕ → ℕ → Prop} (mul : ∀ d m j, 0 < j → H d m → H d (j * m)) {f : ℕ → ℕ → ℕ} (cf : Computable₂ f)
    (hf : ∀ n, ∀ m > 0, (∀ d < n, H d m) → 0 < f n m ∧ H n (f n m)) : ∃ c : ℕ → ℕ, Computable c ∧ ∀ n, 0 < c n ∧ ∀ d ≤ n, H d (c n) := by
  obtain ⟨M, aux_sym_3979, M0, aux_sym_7035⟩ : ∃ M : ℕ → ℕ, Computable M ∧ M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨_, Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => f p.1 p.2 * p.2) Computable.id (Computable.const 1) (Computable₂.comp Primrec.nat_mul.to_comp
      (cf.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)) (Computable.snd.comp Computable.snd)).to₂, rfl, fun _ => rfl⟩
  have a : ∀ n, 0 < M n ∧ ∀ d < n, H d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨aux_sym_1305, h⟩ := hf n _ ih.1 ih.2
      rw [aux_sym_7035]
      refine ⟨Nat.mul_pos aux_sym_1305 ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact mul d _ _ aux_sym_1305 (ih.2 d o)
      · rw [mul_comm]
        exact mul d _ _ ih.1 h
  exact ⟨fun n => M (n + 1), aux_sym_3979.comp Computable.succ, fun n => ⟨(a _).1, fun d o => (a _).2 d (Nat.lt_succ_of_le o)⟩⟩
end AuxNs2186.AuxNs776
