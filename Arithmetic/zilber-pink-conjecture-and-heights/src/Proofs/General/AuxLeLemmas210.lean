import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Calculus.ComplexDerivDistEq5

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_10314.AuxNs5923
theorem aux_sym_9478 (k R : ℕ) : aux_sym_3620.E k R ≤ aux_sym_4729.A k R := by
  have t : ∀ x j, aux_sym_3620.aux_sym_8248 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [aux_sym_3620.aux_eq_lem_13993, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [aux_sym_3620.aux_eq_lem_13095, aux_sym_4729.AuxNs4961.aux_eq_lem_3028]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (aux_sym_3620.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ aux_sym_3620.E k R) : (aux_sym_9554 x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (aux_sym_9478 k R)))
theorem aux_sym_9858 (o : aux_sym_9078.aux_sym_448) (g : ℕ) (h : 0 < c) : aux_sym_2678 ((aux_sym_10453 g).aux_decl_400 (aux_sym_9554 c)) 4 aux_sym_9554 (aux_sym_2926 fun _ : True => o g c h) :=
  .aux_sym_1392 (j := 2) (o g c h) fun R b s => (aux_sym_9078.aux_lem_20946 g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem aux_decl_399 (o : aux_sym_9078.AuxNs238) (g : ℕ) (h : 0 < c) : aux_sym_2678 ((aux_sym_10453 (g + g)).aux_decl_400 (aux_sym_9554 c)) 3 aux_sym_9554 (aux_sym_2926 fun _ : True => o (aux_sym_9078.aux_sym_6975 g) c h) :=
  .aux_sym_1392 (j := 1) (o _ c h) fun R b s => (aux_sym_9078.aux_lem_13454 (aux_sym_9078.aux_sym_6975 g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end aux_sym_4729.aux_sym_10314.AuxNs5923
