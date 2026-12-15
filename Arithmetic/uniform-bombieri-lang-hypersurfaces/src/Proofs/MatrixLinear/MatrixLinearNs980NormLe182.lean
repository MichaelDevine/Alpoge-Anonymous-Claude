import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly

noncomputable section

open Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs186.MatrixLinearNs980

variable {N n : ℕ}

lemma norm_le_lem_182 (c : ℂ) (y : Space2 N) : matrixNormSumDef (c • y) = ‖c‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma matrix_linear_eq_lem_34 (c : ℂ) (y : Space2 N) (V : Fin n → Space2 N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → Space2 N) = c • (Fin.cons y V : Fin (n + 1) → Space2 N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma norm_eq_lem_30 (hG : CoreArithmeticStruct482) {k : ℕ} (c : ℂ) (B : Fin k → Space2 N) :
    matrixMatrixDef_4 (c • B) = ‖c‖ ^ (2 * k) * matrixMatrixDef_4 B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma matrix_eq_of_cont_lem {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space2 k => convexMeasureDef_116 (Matrix.of p.1) p.2 := by
  simp only [convexMeasureDef_116, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma cont_eq_lem_56 : Continuous fun v : Space2 N => matrixNormSumDef v := by
  unfold matrixNormSumDef
  fun_prop

lemma cont_matrix_det_ne_zero_lem {k : ℕ} : Continuous fun B : Fin k → Space2 N => matrixMatrixDef_4 B := by
  unfold matrixMatrixDef_4
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma cont_eq_lem_358 {y V : Space2 N} (hy : y ≠ 0) :
    ContinuousAt (fun q : Space2 N × Space2 N => matrixNormDef q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : Space2 N × Space2 N => matrixNormSumDef q.1 * matrixNormSumDef q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold matrixNormSumDef
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : Space2 N × Space2 N => matrixNormSumDef q.1 ^ 2 :=
    (cont_eq_lem_56.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (tensor_liouville_lt_lem_26 hy).ne')

lemma matrix_linear_prop_lem_198 {C : Cone N n} {y V : Space2 N} (h : C.ConvexMeasureConeNs6 y V) (c : ℂ) :
    C.ConvexMeasureConeNs6 y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma lin_indep_det_eq_of_matrix_lem (hG : CoreArithmeticStruct482) {k : ℕ} {B : Fin k → Space2 N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      matrixMatrixDef_4 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 B := by
  have h := (hG N k).1 B
  have hg : matrixMatrixDef_4 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs186.MatrixLinearNs980
