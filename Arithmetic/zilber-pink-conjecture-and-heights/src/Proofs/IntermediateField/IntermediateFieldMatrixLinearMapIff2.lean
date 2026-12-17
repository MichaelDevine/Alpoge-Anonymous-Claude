import Proofs.IntermediateField.IntermediateFieldMatrixTraceEq
import Proofs.Matrix.MatrixSubmoduleLinIndepEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs3076
open aux_sym_6671 aux_sym_6671.L Matrix AuxNs924 IntermediateField Module
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816 auxDef_194)
variable {F G : Sc} {R n m : ℕ} {D H : AuxStruct54}

theorem aux_iff_lem_1734 (g : AuxStruct114 F) (li : aux_sym_556 F) (aux_sym_9323 : aux_sym_8373 F) (sub : matrixLinearMapDef_8 F) (d : aux_sym_2788 D R) {ι π} (s : Top.U.aux_sym_10453 D.L H.L ι π) (e : aux_sym_4062 π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : AuxStruct54) (ι' : _) (π' : _), Top.U.aux_sym_10453 D.L H'.L ι' π' ∧ aux_sym_4062 π' *ᵥ D.y₀ = H'.y₀ ∧ (aux_sym_2788 H' (F^[6] R) ∧ AuxNs4330 (F^[6] R) π' ∧ AuxNs4330 (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := aux_iff_lem_965.1 d
  obtain ⟨H', β, β', ψ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, -⟩ := sub D H _ ι D.y₀ (d1.mono (aux_sym_4613 g R))
    (aux_sym_332 (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.aux_decl_151))) s.aux_sym_2211 ((aux_sym_9323 D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.aux_sym_5436]⟩))
    (d2.mono (aux_sym_4613 g R)) (((s.aux_decl_221 ℝ).aux_sym_5436 _).trans (by
      rw [mulVec_sub, show aux_sym_3042 ℝ π *ᵥ aux_sym_816 ι _ = _ from (s.aux_decl_221 ℝ).aux_decl_151 _, show aux_sym_3042 ℝ π *ᵥ _ = _ from e, sub_self, aux_eq_zero_lem_1359, Matrix.mul_zero]))
  have t : Top.U.aux_sym_10453 D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, aux_sym_9087], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, aux_sym_8407.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      aux_sym_5404, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.aux_sym_3763, ← Matrix.mul_assoc, aux_sym_6691.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : aux_sym_10453 (F (F R)) (ι * β) := h_step_40029 ▸ aux_sym_3940.map (Int.castRingHom ℚ)
  have u := (aux_iff_lem_965.1 aux_sym_4226).1
  refine ⟨H', _, _, t, by rw [aux_eq_lem_15563, ← mulVec_mulVec, e, ← aux_sym_7089, aux_sym_816, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((aux_eq_lem_15563 _ _).symm.trans
    ((congrArg aux_sym_4062 aux_sym_9087).trans aux_eq_lem_4667))).trans (one_mulVec _), ⟨aux_lem_32202 (up g R 2 6) aux_sym_4226, fun i j => aux_sym_1952 li (aux_sym_3013 g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 H'.mem).isUnit)) ((aux_lem_33204 g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := aux_lem_2140 g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (aux_lem_33204 g d1)
    rw [t.aux_sym_130] at this
    exact aux_sym_8505 (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← aux_sym_5404, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem aux_lem_12444 (h : aux_sym_10637 F G) (li : aux_sym_556 F) (aux_sym_9323 : aux_sym_8373 F) (sub : matrixLinearMapDef_8 F) : matrixSumDef_7 G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := aux_lem_23334 _ fun _ _ _ => aux_iff_lem_1734 h.1 li aux_sym_9323 sub d
  ⟨m, l, E, π, ι, fun j => ⟨aux_lem_32202 (h.aux_sym_333 R 6) (a j).1.1, (a j).2.1, aux_sym_10453.mono (h.aux_sym_333 R 6) (a j).1.2.1, aux_sym_10453.mono (h.aux_sym_333 R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end aux_sym_4729.aux_sym_5021.AuxNs3076
