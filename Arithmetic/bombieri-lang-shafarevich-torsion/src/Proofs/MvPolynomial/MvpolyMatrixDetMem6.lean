import Proofs.MvPolynomial.MvpolySubfieldCoeff
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058.AuxNs3360
open MvPolynomial Module aux_sym_10583 aux_sym_10004 AuxNs6818.aux_sym_6058
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

theorem det_lem_55 {k : ℕ} (E : Subfield L) (M : Matrix (Fin k) (Fin k) L)
    (hM : ∀ i j, M i j ∈ E) : M.det ∈ E := by
  have hE : M = (E.subtype : E →+* L).mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : E)) := by
    ext i j; rfl
  rw [hE, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem matrix_det_ne_zero_of_lin_indep_lem_6 {n m : ℕ} (g : Fin n → AuxNs223 L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → auxDef_270 L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, subfieldCoeffEvalDef (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 := by
  revert g hg hm E z hc hz h
  induction n with
  | zero =>
    intro g hg hm E z hc hz h
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro g hg hm E z hc hz h aux_sym_6395
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun a i => eval (z i) (g a) with h_step_20107
    rw [Matrix.det_succ_column _ (Fin.last n)] at aux_sym_6395
    set c : Fin (n + 1) → L := fun a =>
      (-1) ^ (a + Fin.last n : ℕ) * (M.submatrix a.succAbove (Fin.last n).succAbove).det with h_step_47321
    have aux_sym_2099 : ∀ a, c a ∈ E (Fin.last n) := by
      intro a
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_lem_55 _ _ ?_)
      intro b j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply]
      refine MvPolynomial.eval_mem (fun α _ => hc _ _ α) (fun t => hz _ _ ?_ t)
      rw [Fin.succAbove_last]
      exact Fin.castSucc_lt_last j
    set G : AuxNs223 L N := ∑ a, c a • g a with h_step_15761
    have h_step_41509 : G = 0 := by
      apply h (Fin.last n) G m
      · have hmem : G ∈ homogeneousSubmodule (Fin (N + 1)) L m :=
          Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hm a))
        exact (mem_homogeneousSubmodule _ _).1 hmem
      · intro α
        simp only [G, coeff_sum, coeff_smul, smul_eq_mul]
        exact sum_mem fun a _ => mul_mem (aux_sym_2099 a) (hc _ _ _)
      · rw [← aux_sym_6395, h_step_15761, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [c, M, smul_eval, Matrix.of_apply]
        ring
    have aux_sym_6647 := (Fintype.linearIndependent_iff.1 hg) c h_step_41509 (Fin.last n)
    have aux_sym_8036 : c (Fin.last n) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      have h_step_38333 := ih (g ∘ Fin.castSucc) (hg.comp _ (Fin.castSucc_injective n)) (fun a => hm _)
        (E ∘ Fin.castSucc) (z ∘ Fin.castSucc) (fun i a α => hc _ _ α)
        (fun i j hij a => hz _ _ (Fin.castSucc_lt_castSucc_iff.2 hij) a) (fun i => h _)
      convert h_step_38333 using 2
      ext a i
      simp [M, Fin.succAbove_last]
    exact aux_sym_8036 aux_sym_6647

end
end AuxNs6818.aux_sym_6058.AuxNs3360
