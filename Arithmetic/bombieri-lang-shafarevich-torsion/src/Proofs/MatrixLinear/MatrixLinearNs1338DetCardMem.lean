import Proofs.PolynomialRings.ContainsSpecialLinearMatrixDetCoeff
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs1338
open MvPolynomial Module ArtinGaloisNs3042 ArtinGaloisNs2890 PolynomialRingsNs2312.ContainsSpecialLinear
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

theorem det_card_mem_of_submodule_matrix_lem {k : ℕ} (E : Subfield L) (M : Matrix (Fin k) (Fin k) L)
    (hM : ∀ i j, M i j ∈ E) : M.det ∈ E := by
  have hE : M = (E.subtype : E →+* L).mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : E)) := by
    ext i j; rfl
  rw [hE, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem matrix_det_ne_zero_of_lin_indep_coeff_lem {n m : ℕ} (g : Fin n → MatrixLinearNs70 L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → ArtinGaloisStruct14 L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, IsMatrixDetCoeffEqZeroPred (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 := by
  revert g hg hm E z hc hz h
  induction n with
  | zero =>
    intro g hg hm E z hc hz h
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro g hg hm E z hc hz h diff_det_eq_of_matrix_lem_6
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun a i => eval (z i) (g a) with h_step_hyp_22732
    rw [Matrix.det_succ_column _ (Fin.last n)] at diff_det_eq_of_matrix_lem_6
    set c : Fin (n + 1) → L := fun a =>
      (-1) ^ (a + Fin.last n : ℕ) * (M.submatrix a.succAbove (Fin.last n).succAbove).det with h_step_hyp_53444
    have artin_galois_exists_of_submodule_matrix_lem : ∀ a, c a ∈ E (Fin.last n) := by
      intro a
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_card_mem_of_submodule_matrix_lem _ _ ?_)
      intro b j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply]
      refine MvPolynomial.eval_mem (fun α _ => hc _ _ α) (fun t => hz _ _ ?_ t)
      rw [Fin.succAbove_last]
      exact Fin.castSucc_lt_last j
    set G : MatrixLinearNs70 L N := ∑ a, c a • g a with h_step_hyp_17858
    have h_ne_zero_hyp_1506 : G = 0 := by
      apply h (Fin.last n) G m
      · have hmem : G ∈ homogeneousSubmodule (Fin (N + 1)) L m :=
          Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hm a))
        exact (mem_homogeneousSubmodule _ _).1 hmem
      · intro α
        simp only [G, coeff_sum, coeff_smul, smul_eq_mul]
        exact sum_mem fun a _ => mul_mem (artin_galois_exists_of_submodule_matrix_lem a) (hc _ _ _)
      · rw [← diff_det_eq_of_matrix_lem_6, h_step_hyp_17858, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [c, M, smul_eval, Matrix.of_apply]
        ring
    have witt_subspace_eq_zero_lem_174 := (Fintype.linearIndependent_iff.1 hg) c h_ne_zero_hyp_1506 (Fin.last n)
    have coeff_ne_zero_of_val_lem : c (Fin.last n) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      have h_eq_hyp_6674 := ih (g ∘ Fin.castSucc) (hg.comp _ (Fin.castSucc_injective n)) (fun a => hm _)
        (E ∘ Fin.castSucc) (z ∘ Fin.castSucc) (fun i a α => hc _ _ α)
        (fun i j hij a => hz _ _ (Fin.castSucc_lt_castSucc_iff.2 hij) a) (fun i => h _)
      convert h_eq_hyp_6674 using 2
      ext a i
      simp [M, Fin.succAbove_last]
    exact coeff_ne_zero_of_val_lem witt_subspace_eq_zero_lem_174

end
end PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs1338
