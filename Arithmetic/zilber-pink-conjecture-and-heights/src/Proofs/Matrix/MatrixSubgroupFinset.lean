import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module

theorem aux_lem_7282 {n M : ℕ} {A B : aux_sym_5046 n ℤ} (C : aux_sym_5046 n ℤ) (h : aux_sym_2711 M A B) : aux_sym_2711 M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem aux_sym_10662 {n : ℕ} (γ δ : aux_sym_5527 n) (S : Set (aux_sym_3583 n ℝ)) : aux_sym_47 (γ * δ) '' S = aux_sym_47 γ '' (aux_sym_47 δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [aux_sym_47, aux_sym_47, aux_sym_47, mulVec_mulVec, ← aux_eq_lem_4990]
theorem aux_sym_324 {n : ℕ} (S : Set (aux_sym_3583 n ℝ)) : aux_sym_47 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)).trans S.image_id'

theorem aux_lem_8125 : F.aux_sym_3085 := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (aux_eq_lem_10532 γ).1, (aux_eq_lem_10532 γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, aux_eq_lem_13218 h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, aux_sym_324 _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨aux_sym_10576.mul h.1.1 h'.1.1, by rw [aux_sym_10662, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (aux_lem_7282 γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨aux_sym_10576.aux_decl_130 h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324])⟩, fun i j => by
        have := aux_lem_7282 γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end aux_sym_6671.L
