import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1824

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

def matrixDef_20 (q : Space2 N → ℝ) (j k : Fin N) : ℂ :=
  ((q (convexMeasureDef_898 j + convexMeasureDef_898 k) - q (convexMeasureDef_898 j - convexMeasureDef_898 k) : ℝ) : ℂ) / 4 -
    I * ((q (convexMeasureDef_898 j + I • convexMeasureDef_898 k) - q (convexMeasureDef_898 j - I • convexMeasureDef_898 k) : ℝ) : ℂ) / 4

theorem matrix_eq_lem_1696 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (matrixDef_20 fun V => convexMeasureDef_116 A V) = A := by
  have key : ∀ w : Space2 N, ((convexMeasureDef_116 A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [convexMeasureDef_116]
    · simpa [convexMeasureDef_116] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, matrixDef_20, Complex.ofReal_sub, key]
  simp [convexMeasureDef_898, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma cont_eq_lem_50 : ContDiff ℝ 2 (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem matrix_eq_lem_1170 (hL : IsMatrixExistsPred148) (h_eq_hyp_4872 : CoreArithmeticStruct482) (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.sum_eq_lem_32 δ φ y V = convexMeasureDef_116 A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, h_mem_hyp_926⟩ := hL.1 N (fun z => Real.log (matrixNormSumDef z)) y
    (cont_eq_lem_50.contDiffAt.log (tensor_liouville_lt_lem_26 hy0).ne')
  obtain ⟨L, h_step_hyp_63388, h_eq_hyp_5380⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)).IsHermitian := (C.artin_galois_prop_lem_800.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add h_step_hyp_63388, fun V => ?_⟩
  rw [MatrixLinearClassesNs.sum_eq_lem_32, ← (((h_eq_hyp_4872 N 0).2 y hy0).2 V).1, h_mem_hyp_926, h_eq_hyp_5380]
  simp only [convexMeasureDef_116, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem cont_eq_lem_350 (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) (V : Space2 N) :
    ContinuousOn (fun y => C.sum_eq_lem_32 δ φ y V) C.matrix_linear_nonempty_lem_12 := by
  have hsub : C.matrix_linear_nonempty_lem_12 ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.matrix_linear_dvd_of_ideal_prime_lem y i j) C.matrix_linear_nonempty_lem_12 := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.artin_galois_prop_lem_800.1)
  have hK : ContinuousOn (fun y => convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V) C.matrix_linear_nonempty_lem_12 := by
    unfold convexMeasureDef_116 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (matrixNormSumDef : Space2 N → ℝ) := cont_eq_lem_50.continuous
  have hF : ContinuousOn (fun y => matrixNormDef y V) C.matrix_linear_nonempty_lem_12 := by
    unfold matrixNormDef
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (tensor_liouville_lt_lem_26 hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => derivDef_60 φ y V) C.matrix_linear_nonempty_lem_12 := by
    unfold derivDef_60
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold MatrixLinearClassesNs.sum_eq_lem_32
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1824
