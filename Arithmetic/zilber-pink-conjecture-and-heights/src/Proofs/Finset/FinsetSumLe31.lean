import Proofs.Matrix.MatrixDetFinrank23

set_option autoImplicit false
namespace aux_sym_4729.AuxNs301
open AuxNs4961
theorem aux_le_lem_9808 {f : ℕ → ℕ} (a : aux_sym_6671.aux_sym_2639.AuxNs3977.aux_sym_207 f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (aux_lem_19809 p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (aux_sym_8785 p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem sum_lem_195 {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem aux_le_lem_670 {D : aux_sym_6671.AuxStruct54} {R : ℕ} (h : AuxNs4961.aux_sym_1601 D R) (i k) : |aux_sym_6671.aux_sym_9261 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_lem_195 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (sum_lem_195 fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def auxDef_10664 (D : aux_sym_6671.AuxStruct54) (P : aux_sym_6671.aux_sym_5527 D.n) (c : ℝ) := aux_sym_2926 fun h : aux_sym_6671.auxDef_1901 ∧ 0 < c => h.1 D P c h.2
end aux_sym_4729.AuxNs301
