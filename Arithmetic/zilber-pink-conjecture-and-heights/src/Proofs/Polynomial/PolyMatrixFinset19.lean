import Proofs.Polynomial.PolyMatrixDetLe23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open Polynomial
section h_step_25040
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : MatrixSumStruct n)
variable [CharZero K]
end h_step_25040
theorem aux_lem_20068 [aux_sym_4729.T.Sc] : aux_sym_6671.aux_sym_6929.T.auxDef_9884 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨aux_sym_8407, hinv⟩ := aux_ne_zero_lem_808 v L ok
  have aux_sym_3389 : (0 : ℝ) ≤ b := by linarith
  have hA : aux_sym_8736 v b (ad L K h) := aux_lem_22698 v L aux_sym_3389 hb
  refine ⟨aeval (ad L K h) (polyFinsetSumDef_7 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [polyFinsetSumDef_7, map_sum]
    refine Finset.sum_induction _ (aux_sym_8736 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg aux_sym_3389])
      fun i hi => ?_
    have h_step_50391 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_step_50391, Int.card_Icc]; omega
    have := card_aeval_mem_of_poly_lem v (mul_nonneg aux_sym_3389 aux_sym_3389) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_step_10507 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_step_9695 := Finset.mem_Icc.1 h_step_50391
      exact aeval_lem_45 v aux_sym_8407 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [aeval_eq_of_poly_lem_53 hy', aeval_eq_of_finset_lem_2 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := aux_eq_zero_lem_854 L hz (by simpa using hI) hy
      subst this; simp
end aux_sym_6671.aux_sym_6929
