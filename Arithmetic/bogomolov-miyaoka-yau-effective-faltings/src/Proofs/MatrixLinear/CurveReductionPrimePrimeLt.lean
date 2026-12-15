module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822
public import Proofs.MatrixLinear.CurveReductionLinIndepSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement

section MatrixLinearNs724

variable {F : Type} [Field F] [NumberField F]

private def IsPrimePrimeLtPred4 (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem matrix_det_log_le_lem (n : ℕ) : 0 ≤ IsPrimePrimeLtPred4 n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem det_card_le_of_matrix_lem_46 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ IsPrimePrimeLtPred4 (Fintype.card n) * (B + 1) := by
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (log_height_log_card_le_lem_2 _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h_abs_hyp_36 σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold IsPrimePrimeLtPred4
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem card_le_of_lin_indep_matrix_lem {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * IsPrimePrimeLtPred4 (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := matrix_det_ne_zero_of_sum_lem_12 A hA
  set M := A.submatrix I id
  have h_ne_zero_hyp_806 : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← h_ne_zero_hyp_806, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := det_card_le_of_matrix_lem_46 M hB fun i k => hAB (I i) k
  have h2 := det_card_le_of_matrix_lem_46 (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [log_height_le_lem_150 (M.updateCol j fun i => b (I i)).det M.det]

end MatrixLinearNs724

theorem lin_indep_matrix_le_lem (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * IsPrimePrimeLtPred4 (Fintype.card r), by linarith [matrix_det_log_le_lem (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => card_le_of_lin_indep_matrix_lem A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem PolynomialRingsNs822.matrix_linear_mem_of_lin_indep_matrix_lem {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (PolynomialRingsNs822 F H))
    (b : m → PolynomialRingsNs822 F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (PolynomialRingsNs822.value_2 o)).col ∧
      (A.map (PolynomialRingsNs822.value_2 o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ PolynomialRingsNs822 F H := by
  obtain ⟨K, hK, hx⟩ := PolynomialRingsNs822.witt_subspace_exists_lem_6 (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * IsPrimePrimeLtPred4 (Fintype.card r)
  have hC : 0 ≤ C := by linarith [matrix_det_log_le_lem (Fintype.card r)]
  refine PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, h_step_hyp_34548⟩
  · rw [h0 j, mvpoly_poly_sum_ne_zero_lem_2]; positivity
  · have := card_le_of_lin_indep_matrix_lem _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) h_step_hyp_34548 j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end Arithmetic2.CurveReduction
