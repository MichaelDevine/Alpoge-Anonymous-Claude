import Mathlib

set_option autoImplicit false
namespace AuxNs2186.AuxNs2027
def aux_sym_135 (N B m : ℕ) : ℕ := (N * (B * N * (2 * N * m) + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem computable_lem_671 : Computable fun σ => aux_sym_135 σ σ σ := by
  have a : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec fun σ => f σ + g σ := Primrec.nat_add.comp
  have m : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec fun σ => f σ * g σ := Primrec.nat_mul.comp
  have i : Primrec fun σ : ℕ => σ := .id
  have t := m i (m i (a i i))
  exact (a (m (a (m i (a (a (m (m i i) (m (m (.const 2) i) i)) (m (a (m t i) (.const 1)) i)) (m i i))) t) i) (m (a i (.const 1)) i)).to_comp
theorem submodule_le_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] (S : Set K) {N m σ : ℕ} (a : N ≤ σ) (b : m ≤ σ) :
    Submodule.span k (insert 1 S) ^ aux_sym_135 N σ m ≤ Submodule.span k (insert 1 S) ^ aux_sym_135 σ σ σ :=
  pow_le_pow_right' (Submodule.one_le.2 (Submodule.subset_span (.inl rfl))) (by unfold aux_sym_135; gcongr)
end AuxNs2186.AuxNs2027
