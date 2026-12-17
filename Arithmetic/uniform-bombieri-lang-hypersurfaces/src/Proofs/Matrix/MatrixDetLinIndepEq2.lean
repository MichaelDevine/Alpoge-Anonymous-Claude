import Proofs.Measure.MeasureIntegrableIntegral18

noncomputable section

open Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs662.MatrixDetNs21

variable {N n : ℕ}

lemma aux_eq_lem_2454 (c : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (c • y) = ‖c‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma eq_of_complex_lem_3 (c : ℂ) (y : AuxStruct22 N) (V : Fin n → AuxStruct22 N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → AuxStruct22 N) = c • (Fin.cons y V : Fin (n + 1) → AuxStruct22 N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma norm_eq_of_complex_lem_3 (hG : sum_aux_7) {k : ℕ} (c : ℂ) (B : Fin k → AuxStruct22 N) :
    aux_decl_156 (c • B) = ‖c‖ ^ (2 * k) * aux_decl_156 B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma matrix_complex_lem_19 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × AuxStruct22 k => aux_sym_1413 (Matrix.of p.1) p.2 := by
  simp only [aux_sym_1413, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma continuous_lem_26 : Continuous fun v : AuxStruct22 N => aux_sym_1914 v := by
  unfold aux_sym_1914
  fun_prop

lemma continuous_lem_36 {k : ℕ} : Continuous fun B : Fin k → AuxStruct22 N => aux_decl_156 B := by
  unfold aux_decl_156
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma continuous_lem_210 {y V : AuxStruct22 N} (hy : y ≠ 0) :
    ContinuousAt (fun q : AuxStruct22 N × AuxStruct22 N => aux_decl_566 q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : AuxStruct22 N × AuxStruct22 N => aux_sym_1914 q.1 * aux_sym_1914 q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold aux_sym_1914
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : AuxStruct22 N × AuxStruct22 N => aux_sym_1914 q.1 ^ 2 :=
    (continuous_lem_26.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (aux_lt_lem_788 hy).ne')

lemma of_complex_lem_67 {C : Cone N n} {y V : AuxStruct22 N} (h : C.AuxNs410 y V) (c : ℂ) :
    C.AuxNs410 y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma det_lin_indep_eq_of_matrix_lem (hG : sum_aux_7) {k : ℕ} {B : Fin k → AuxStruct22 N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      aux_decl_156 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * aux_decl_156 B := by
  have h := (hG N k).1 B
  have hg : aux_decl_156 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * aux_decl_156 B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs662.MatrixDetNs21
