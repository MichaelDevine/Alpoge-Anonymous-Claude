module
public import Proofs.WittSubspace.SharpFormWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace MatrixLinearNs1808

def IsPrimePrimeLtPred4 (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem log_prime_eq_zero_lem (n : ℕ) (w : Option Nat.Primes) : 0 < IsPrimePrimeLtPred4 n w := by
  cases w <;> simp [IsPrimePrimeLtPred4, Nat.factorial_pos]

theorem matrix_det_eq_zero_of_prime_lem (n : ℕ) (q : Nat.Primes) : Real.log (IsPrimePrimeLtPred4 n (some q)) = 0 := by
  simp [IsPrimePrimeLtPred4]

theorem det_le_of_matrix_lem_8 {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem det_le_of_matrix_prime_lem (hP : MatrixLinearNs12.WittSubspaceNs188) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, padicNormAbsPrimeDef w (M i j) ≤ X) :
    padicNormAbsPrimeDef w M.det ≤ IsPrimePrimeLtPred4 (card β) w * X ^ card β := by
  have hX' : ∀ i j, MatrixLinearNs12.norm_iff_lem w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [IsPrimePrimeLtPred4, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [IsPrimePrimeLtPred4] using det_le_of_matrix_lem_8 (hP.2.1 q) hX'

theorem matrix_linear_eq_of_matrix_lem_194 {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem matrix_linear_eq_of_matrix_lem_96 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem det_exp_le_of_matrix_lem_2 (hP : MatrixLinearNs12.WittSubspaceNs188) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', WittSubspaceNs514 w 1 x (c ᵥ* V + y ᵥ* U) → WittSubspaceNs514 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      padicNormAbsPrimeDef w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, WittSubspaceNs514 w 1 x ((C' * V + C * U) a)) :
    padicNormAbsPrimeDef w C.det ^ 2 * padicNormAbsPrimeDef w B.det ≤ IsPrimePrimeLtPred4 (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', padicNormAbsPrimeDef w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [matrix_linear_eq_of_matrix_lem_96]
    exact hs _ _ _ _ (matrix_linear_eq_of_matrix_lem_194 V U C' C a ▸ hC a) (matrix_linear_eq_of_matrix_lem_194 V U C' C a' ▸ hC a')
  have h := det_le_of_matrix_prime_lem hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end MatrixLinearNs1808

open MatrixLinearNs1808 in
theorem matrix_linear_eq_lem_12020 : MatrixLinearNs1808 := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, h_le_hyp_4022, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (padicNormAbsPrimeDef w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (IsPrimePrimeLtPred4 n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (matrix_det_eq_zero_of_prime_lem n q) hw
  have h_sum_mem_hyp_132 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact matrix_det_eq_zero_of_prime_lem n q]
    simp [K, IsPrimePrimeLtPred4]
  have h_le_hyp_9768 : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have h_supp_eq_hyp_68 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib h_supp_eq_hyp_68 hK, finsum_sub_distrib hnb hL, ← mul_finsum, h_le_hyp_4022, h_sum_mem_hyp_132]
    nlinarith
  · intro w C' C hC
    show padicNormAbsPrimeDef w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (padicNormAbsPrimeDef w B.det) + Real.log (IsPrimePrimeLtPred4 n w))))
    by_cases val_fld_5594 : C.det = 0
    · rw [val_fld_5594, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < padicNormAbsPrimeDef w C.det := by rw [← hP.1]; exact (MatrixLinearNs12.norm_iff_lem w).pos val_fld_5594
    have hE : 0 < padicNormAbsPrimeDef w B.det := by rw [← hP.1]; exact (MatrixLinearNs12.norm_iff_lem w).pos hB
    have hk := log_prime_eq_zero_lem n w
    have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) (det_exp_le_of_matrix_lem_2 hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at diff_on_diff_exists_lem_8
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at diff_on_diff_exists_lem_8
    calc padicNormAbsPrimeDef w C.det = Real.exp (Real.log (padicNormAbsPrimeDef w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at diff_on_diff_exists_lem_8 ⊢; linarith)

end Arithmetic2.V.SharpForm
