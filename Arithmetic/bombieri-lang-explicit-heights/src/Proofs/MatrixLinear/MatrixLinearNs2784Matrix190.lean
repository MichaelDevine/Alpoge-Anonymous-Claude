import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs2784

variable {N M k : ℕ}

def matrixDef_190 (F : Fin k → Space2 N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def det_ne_zero_of_lin_indep_lem (F : Fin k → Space2 N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma matrix_linear_eq_lem_11542 (F : Fin k → Space2 N) :
    matrixDef_190 F = det_ne_zero_of_lin_indep_lem F * ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹ * (det_ne_zero_of_lin_indep_lem F)ᴴ := rfl

private lemma submodule_sum_mem_lem_8 (F : Fin k → Space2 N) (c : Fin k → ℂ) : det_ne_zero_of_lin_indep_lem F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [det_ne_zero_of_lin_indep_lem, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma submodule_mem_lem_162 (F : Fin k → Space2 N) (c : Fin k → ℂ) :
    det_ne_zero_of_lin_indep_lem F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [submodule_sum_mem_lem_8]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma det_ne_zero_of_lin_indep_lem_6 {F : Fin k → Space2 N} (hF : LinearIndependent ℂ F) :
    ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F).det ≠ 0 := by
  intro h
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (det_ne_zero_of_lin_indep_lem F *ᵥ v) ⬝ᵥ (det_ne_zero_of_lin_indep_lem F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, abs_sum_le_lem_246, dotProduct_zero]
  have h2 : det_ne_zero_of_lin_indep_lem F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [submodule_sum_mem_lem_8] at h2
  exact core_arithmetic_eq_lem_15176 (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem submodule_mem_lem_248 (F : Fin k → Space2 N) (V : Space2 N) :
    matrixDef_190 F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [matrix_linear_eq_lem_11542, ← mulVec_mulVec, ← mulVec_mulVec]
  exact submodule_mem_lem_162 _ _

theorem matrix_linear_eq_of_lin_indep_submodule_lem {F : Fin k → Space2 N} (hF : LinearIndependent ℂ F) {W : Space2 N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : matrixDef_190 F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← submodule_sum_mem_lem_8, mulVec_mulVec, matrix_linear_eq_lem_11542,
    show det_ne_zero_of_lin_indep_lem F * ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹ * (det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F =
      det_ne_zero_of_lin_indep_lem F * (((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹ * ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_lin_indep_lem_6 hF)), Matrix.mul_one]

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_26 {F F' : Fin k → Space2 N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : matrixDef_190 F' * det_ne_zero_of_lin_indep_lem F = det_ne_zero_of_lin_indep_lem F := by
  ext i a
  have := congrFun (matrix_linear_eq_of_lin_indep_submodule_lem hF' (h a)) i
  simpa [det_ne_zero_of_lin_indep_lem, mul_apply, mulVec, dotProduct] using this

private lemma lin_indep_submodule_matrix_le_lem (F : Fin k → Space2 N) : (matrixDef_190 F)ᴴ = matrixDef_190 F := by
  simp [matrix_linear_eq_lem_11542, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_12 {F F' : Fin k → Space2 N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    matrixDef_190 F' * matrixDef_190 F = matrixDef_190 F := by
  rw [matrix_linear_eq_lem_11542 F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrix_linear_eq_of_lin_indep_submodule_lem_26 hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem matrix_linear_eq_of_lin_indep_submodule_lem_30 {F F' : Fin k → Space2 N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : matrixDef_190 F = matrixDef_190 F' := by
  calc matrixDef_190 F = (matrixDef_190 F' * matrixDef_190 F)ᴴ := by
        rw [matrix_linear_eq_of_lin_indep_submodule_lem_12 hF' h.le, lin_indep_submodule_matrix_le_lem]
    _ = matrixDef_190 F * matrixDef_190 F' := by
        rw [conjTranspose_mul, lin_indep_submodule_matrix_le_lem, lin_indep_submodule_matrix_le_lem]
    _ = matrixDef_190 F' := matrix_linear_eq_of_lin_indep_submodule_lem_12 hF h.ge

theorem cont_eq_of_lin_indep_lem {X : Type} [TopologicalSpace X] {F : X → Fin k → Space2 N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => matrixDef_190 (F x)) x := by
  have hcols : Continuous fun F : Fin k → Space2 N => det_ne_zero_of_lin_indep_lem F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → Space2 N => (det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → Space2 N => ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_ne_zero_of_lin_indep_lem_6 hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have h_step_hyp_18170 : ContinuousAt (fun F : Fin k → Space2 N => (det_ne_zero_of_lin_indep_lem F, ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → Space2 N => matrixDef_190 F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → Space2 N => (det_ne_zero_of_lin_indep_lem F, ((det_ne_zero_of_lin_indep_lem F)ᴴ * det_ne_zero_of_lin_indep_lem F)⁻¹)) hΦ.continuousAt h_step_hyp_18170
  exact ContinuousAt.comp (g := fun F : Fin k → Space2 N => matrixDef_190 F) hP hc

def matrixDef_854 (y : Space2 M) : Matrix (Fin M) (Fin M) ℂ :=
  ((matrixNormSumDef y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((matrixNormSumDef y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma core_arithmetic_ne_zero_lem_284 (w : Space2 M) : star w ⬝ᵥ w = (matrixNormSumDef w : ℂ) := by
  simp [dotProduct, matrixNormSumDef, Complex.conj_mul']

theorem matrix_linear_eq_lem_7448 (y w : Space2 M) : star w ⬝ᵥ matrixDef_854 y *ᵥ w = (matrixNormDef y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [matrixDef_854, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, core_arithmetic_ne_zero_lem_284, h1]
  rw [Complex.star_def, Complex.mul_conj', matrixNormDef]
  by_cases hy : matrixNormSumDef y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem matrix_linear_ne_zero_lem_452 (hG : CoreArithmeticStruct482) {y : Space2 M} (hy : y ≠ 0) : (matrixDef_854 y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, matrixDef_854, conjTranspose_sub, conjTranspose_smul]
  · rw [matrix_linear_eq_lem_7448]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma norm_ne_zero_lem_18 {y : Space2 M} (hy : y ≠ 0) : matrixNormSumDef y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem cont_eq_lem_188 {y : Space2 M} (hy : y ≠ 0) : ContinuousAt matrixDef_854 y := by
  have hc : Continuous fun y : Space2 M => (matrixNormSumDef y : ℂ) := by
    unfold matrixNormSumDef
    fun_prop
  have coeff_ne_zero_of_val_lem : (matrixNormSumDef y : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_lem_18 hy
  change ContinuousAt (fun y : Space2 M => ((matrixNormSumDef y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((matrixNormSumDef y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ coeff_ne_zero_of_val_lem).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 coeff_ne_zero_of_val_lem)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem matrix_linear_eq_of_matrix_lem_332 {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : Space2 M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem matrix_linear_eq_of_matrix_lem_836 (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : Space2 N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs2784
