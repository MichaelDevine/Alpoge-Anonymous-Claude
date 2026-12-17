module
public import Proofs.Matrix.MatrixDetLinIndep6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_6479
open Fintype (card)

namespace AuxNs4524

def auxDef_11059 (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem lt_of_option_lem_3 (n : ℕ) (w : Option Nat.Primes) : 0 < auxDef_11059 n w := by
  cases w <;> simp [auxDef_11059, Nat.factorial_pos]

theorem log_eq_zero_lem_4 (n : ℕ) (q : Nat.Primes) : Real.log (auxDef_11059 n (some q)) = 0 := by
  simp [auxDef_11059]

theorem det_card_le_of_matrix_lem_5 {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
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

theorem det_card_le_of_matrix_lem_7 (hP : aux_sym_66.AuxNs1230) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, aux_sym_5179 w (M i j) ≤ X) :
    aux_sym_5179 w M.det ≤ auxDef_11059 (card β) w * X ^ card β := by
  have hX' : ∀ i j, aux_sym_66.aux_sym_195 w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [auxDef_11059, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [auxDef_11059] using det_card_le_of_matrix_lem_5 (hP.2.1 q) hX'

theorem eq_of_matrix_lem_135 {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem eq_of_matrix_lem_64 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem det_exp_le_of_matrix_lem (hP : aux_sym_66.AuxNs1230) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', AuxNs3116 w 1 x (c ᵥ* V + y ᵥ* U) → AuxNs3116 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      aux_sym_5179 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, AuxNs3116 w 1 x ((C' * V + C * U) a)) :
    aux_sym_5179 w C.det ^ 2 * aux_sym_5179 w B.det ≤ auxDef_11059 (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', aux_sym_5179 w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [eq_of_matrix_lem_64]
    exact hs _ _ _ _ (eq_of_matrix_lem_135 V U C' C a ▸ hC a) (eq_of_matrix_lem_135 V U C' C a' ▸ hC a')
  have h := det_card_le_of_matrix_lem_7 hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end AuxNs4524

open AuxNs4524 in
theorem aux_sym_9479 : AuxNs4524 := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, h_step_14704, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (aux_sym_5179 w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (auxDef_11059 n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (log_eq_zero_lem_4 n q) hw
  have h_step_46136 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact log_eq_zero_lem_4 n q]
    simp [K, auxDef_11059]
  have h_step_34820 : Real.log n.factorial ≤ 2 * n ^ 2 := by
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
    have h_step_53682 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib h_step_53682 hK, finsum_sub_distrib hnb hL, ← mul_finsum, h_step_14704, h_step_46136]
    nlinarith
  · intro w C' C hC
    show aux_sym_5179 w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (aux_sym_5179 w B.det) + Real.log (auxDef_11059 n w))))
    by_cases aux_sym_9176 : C.det = 0
    · rw [aux_sym_9176, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < aux_sym_5179 w C.det := by rw [← hP.1]; exact (aux_sym_66.aux_sym_195 w).pos aux_sym_9176
    have hE : 0 < aux_sym_5179 w B.det := by rw [← hP.1]; exact (aux_sym_66.aux_sym_195 w).pos hB
    have hk := lt_of_option_lem_3 n w
    have aux_sym_5417 := Real.log_le_log (by positivity) (det_exp_le_of_matrix_lem hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at aux_sym_5417
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at aux_sym_5417
    calc aux_sym_5179 w C.det = Real.exp (Real.log (aux_sym_5179 w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at aux_sym_5417 ⊢; linarith)

end aux_sym_5167.V.AuxNs1303
