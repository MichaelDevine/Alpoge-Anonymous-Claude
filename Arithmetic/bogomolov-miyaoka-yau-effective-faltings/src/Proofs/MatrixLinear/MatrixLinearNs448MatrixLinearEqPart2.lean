import Proofs.MatrixLinear.MatrixLinearNs448MatrixLinearSum

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def matrix_linear_eq_lem_1298 (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem matrix_det_sum_eq_lem_30 (w : Ω) : (matrix_linear_eq_lem_1298 r w).det = w ^ r := by
  simp [matrix_linear_eq_lem_1298, Matrix.det_fromBlocks_zero₂₁]

theorem sum_eq_lem_446 (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    IsWittSubspaceNePred2 f f' w k = ∑ l, matrix_linear_eq_lem_1298 r w k l • sumDef_78 f f' l := by
  rw [sum_eq_lem_1328]
  induction k using Fin.addCases with
  | left i =>
    simp only [IsWittSubspaceNePred2, matrix_linear_eq_lem_1298, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [IsWittSubspaceNePred2, matrix_linear_eq_lem_1298, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem det_ne_zero_of_lin_indep_submodule_lem (hN : IsContCompactNormExistsPred Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (h_step_hyp_2712 : MatrixLinearNs1310 b μ (IsWittSubspaceNePred2 f f' w)) (hf : MatrixLinearNs1310 b ν f) (hf' : MatrixLinearNs1310 b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (IsWittSubspaceNePred2 f f' w))) (hn : n = r + r) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω μ u) = r * matrixLinearDef_900 (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • IsWittSubspaceNePred2 f f' w k := funext fun i => (hM i).symm
  have h1 : convex_measure_eq_lem_7024 Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.matrix_prod_eq_lem_10 μ (r + r) _ (Matrix.of M) h_step_hyp_2712]
    rfl
  have h2 : convex_measure_eq_lem_7024 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * matrix_linear_eq_lem_1298 r w).det := by
    rw [← hN.matrix_prod_eq_lem_10 _ (r + r) _ _ (matrix_linear_eq_lem_7298 hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [sum_eq_lem_446, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply abs_sum_le_lem_246
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun core_arithmetic_eq_lem_15176 k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, matrix_det_sum_eq_lem_30, map_mul, map_pow,
    artin_galois_le_lem_1172 ((b.ne_zero_iff).mpr diff_det_eq_of_matrix_lem_6) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), card_eq_lem_550]
  ring

theorem submodule_eq_of_sum_lem (hG : IsSubadditiveTensorNorm) (hN : IsContCompactNormExistsPred Ω (V × V') (V × V') b) (hf : MatrixLinearNs1310 b ν f)
    (hf' : MatrixLinearNs1310 b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, IsWittSubspaceNePred2 f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (h_exists_hyp_70 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      AbelianHeightsNs22 b (expDef_2 b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (expDef_2 b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * matrixLinearDef_900 (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ expDef_2 b A p ∧ b w * expDef_2 b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have h_step_hyp_2712 := matrix_linear_prop_of_sum_lem_88 hG hf hf' hw0 hA₁ h_exists_hyp_70
  have h_mem_hyp_2074 := submodule_eq_lem_360 f f' hw0
  rw [← h_mem_hyp_2074]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans h_mem_hyp_2074.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, h_step_hyp_2712⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (IsWittSubspaceNePred2 f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact det_ne_zero_of_lin_indep_submodule_lem hN h_step_hyp_2712 hf hf' hw0 _ _ (lin_indep_submodule_eq_lem_10 _).1 (core_arithmetic_mem_lem_1252 _) (AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_2712 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact sum_le_lem_1012 h_step_hyp_2712 hf hf' hw c

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448
