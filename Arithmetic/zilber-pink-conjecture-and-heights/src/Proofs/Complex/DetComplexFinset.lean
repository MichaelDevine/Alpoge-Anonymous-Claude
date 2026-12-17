import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9

set_option autoImplicit false
namespace aux_sym_4729.M
open aux_sym_6671
variable {F : ℕ → ℕ} (g : AuxStruct114 F) {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R)
include g s
theorem complex_lem_243 (i j) : aux_sym_1701 (F R) (aux_sym_9261 D.L ℂ i j) := by
  have := g.aux_sym_78 s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine AuxNs924.aux_lem_17504 ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem det_le_lem_10 : (aux_sym_9261 D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.aux_sym_78 s.1
  have := s.2.1.1
  have := ((aux_sym_4729.K.AuxNs366.aux_sym_1298 _ _ (g.det_lem_27 (complex_lem_243 g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((aux_sym_9261 D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (aux_sym_9261 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end aux_sym_4729.M
