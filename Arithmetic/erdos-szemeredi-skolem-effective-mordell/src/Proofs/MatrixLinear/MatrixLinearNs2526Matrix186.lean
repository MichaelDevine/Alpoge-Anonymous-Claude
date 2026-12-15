module
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs2526

variable {K : Type} [Field K] [CharZero K]

noncomputable def matrixDef_186 {ι μ : Type} (d : μ → Derivation ℚ K K) (u : ι → K) : Matrix ι μ K :=
  Matrix.of fun i j => d j (u i) / u i

theorem matrix_linear_eq_lem_6858 {ι μ m : Type} [DecidableEq m] (d : μ → Derivation ℚ K K) (u : ι → K) (B : m → ι)
    (k : m) (i : ι) :
    matrixDef_186 d (u ∘ Function.update B k i) = (matrixDef_186 d (u ∘ B)).updateRow k (matrixDef_186 d u i) := by
  ext k' j
  by_cases h : k' = k
  · subst h
    simp [matrixDef_186]
  · simp [matrixDef_186, h]

theorem det_sum_eq_of_matrix_lem_18 {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (r : Fin s → K)
    (j : Fin s) : ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  have h := congrFun (Matrix.mulVec_cramer M.transpose r) j
  have h2 : ∀ k, (M.transpose.updateCol k r).det = (M.updateRow k r).det := fun k => by
    rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, h2, Pi.smul_apply, smul_eq_mul,
    Matrix.det_transpose] at h
  calc ∑ k, (M.updateRow k r).det / M.det * M k j = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r j := by rw [h]; field_simp

theorem sum_eq_lem_1534 {μ : Type} [Fintype μ] (C : μ → K) (D : μ → Derivation ℚ K K) (y : K) :
    (∑ j, C j • D j) y = ∑ j, C j * D j y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset μ) (by simp) ?_
  intro j t hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

theorem matrix_det_eq_of_sum_lem_22 {c s : ℕ} (M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K)
    (N : Matrix (Fin c ⊕ Fin s) (Fin c) K) (L L' : Matrix (Fin c ⊕ Fin s) (Fin s) K) (L₀ : Matrix (Fin s) (Fin s) K)
    (C : Matrix (Fin c) (Fin s) K) (hL : L = L' * L₀) (hM : ∀ i a, M i (Sum.inl a) = N i a + ∑ j, C a j * L i j)
    (hM' : ∀ i j, M i (Sum.inr j) = L i j) :
    M.det = (Matrix.of fun i => Sum.elim (N i) (L' i)).det * L₀.det := by
  have key : M = (Matrix.of fun i => Sum.elim (N i) (L' i)) * Matrix.fromBlocks 1 0 (L₀ * C.transpose) L₀ := by
    ext i j
    cases j with
    | inl a =>
      rw [hM, hL]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | inr j =>
      rw [hM', hL]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem det_mem_of_matrix_lem_20 {n : Type} [Fintype n] [DecidableEq n] (O : ValuationSubring K) (X : Matrix n n K)
    (h : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  have hX : X = (Matrix.of fun i j => (⟨X i j, h i j⟩ : O)).map O.subtype := by
    ext i j
    rfl
  rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem det_ne_zero_lem_18 : IsPolynomialRingsEqPred930 := by
  intro place K _ _ κ hfg c s δ D hδ hD ξ B₀ h₀
  change (matrixDef_186 D (ξ ∘ B₀)).det ≠ 0 at h₀
  by_contra hρ
  have h_eq_hyp_1480 : (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDetDef_90 D (ξ ∘ B) / matrixDetDef_90 D (ξ ∘ B₀))).FG := by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, h_step_hyp_18290, h_step_hyp_55614, hO⟩ := place K κ hfg _ h_eq_hyp_1480 _ hρ
  choose E h_step_hyp_14780 h_step_hyp_38904 using fun a => hO (δ a) (hδ a)
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hD (E a) (h_step_hyp_14780 a))
  have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_of_sum_lem_22 (matrixDef_186 (Sum.elim δ D) ξ) (Matrix.of fun i a => (δ a - E a) (ξ i) / ξ i) (matrixDef_186 D ξ)
    (Matrix.of fun i k => ((matrixDef_186 D (ξ ∘ B₀)).updateRow k (matrixDef_186 D ξ i)).det / (matrixDef_186 D (ξ ∘ B₀)).det)
    (matrixDef_186 D (ξ ∘ B₀)) (Matrix.of C)
    (by
      ext i j
      rw [Matrix.mul_apply]
      exact (det_sum_eq_of_matrix_lem_18 _ h₀ (matrixDef_186 D ξ i) j).symm)
    (by
      intro i a
      simp only [matrixDef_186, Matrix.of_apply, Sum.elim_inl]
      rw [← hC a, Derivation.sub_apply, sum_eq_lem_1534, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring)
    (fun i j => rfl)
  have hmem : (Matrix.of fun i => Sum.elim (fun a => (δ a - E a) (ξ i) / ξ i)
      (fun k => ((matrixDef_186 D (ξ ∘ B₀)).updateRow k (matrixDef_186 D ξ i)).det / (matrixDef_186 D (ξ ∘ B₀)).det)).det ∈ O := by
    refine det_mem_of_matrix_lem_20 O _ fun i j => ?_
    cases j with
    | inl a => exact h_step_hyp_38904 a (ξ i)
    | inr k =>
      refine h_step_hyp_18290 _ (Algebra.subset_adjoin ⟨Function.update B₀ k i, ?_⟩)
      change (matrixDef_186 D (ξ ∘ Function.update B₀ k i)).det / (matrixDef_186 D (ξ ∘ B₀)).det = _
      rw [matrix_linear_eq_lem_6858]
      rfl
  apply h_step_hyp_55614
  change (matrixDef_186 (Sum.elim δ D) ξ).det / (matrixDef_186 D (ξ ∘ B₀)).det ∈ O
  rw [diff_det_eq_of_matrix_lem_6, mul_div_cancel_right₀ _ h₀]
  exact hmem

end Arithmetic2.V.MatrixLinearNs2526
