import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMatrixNs46

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

def aux_sym_382 (q : AuxStruct22 N → ℝ) (j k : Fin N) : ℂ :=
  ((q (aux_decl_1015 j + aux_decl_1015 k) - q (aux_decl_1015 j - aux_decl_1015 k) : ℝ) : ℂ) / 4 -
    I * ((q (aux_decl_1015 j + I • aux_decl_1015 k) - q (aux_decl_1015 j - I • aux_decl_1015 k) : ℝ) : ℂ) / 4

theorem matrix_eq_of_complex_lem_11 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (aux_sym_382 fun V => aux_sym_1413 A V) = A := by
  have key : ∀ w : AuxStruct22 N, ((aux_sym_1413 A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [aux_sym_1413]
    · simpa [aux_sym_1413] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, aux_sym_382, Complex.ofReal_sub, key]
  simp [aux_decl_1015, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma aux_lem_2878 : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem matrix_complex_eq_lem_20 (hL : matrixComplexAnalyticDef_2) (h_step_28269 : sum_aux_7) (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.aux_sym_198 δ φ y V = aux_sym_1413 A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, h_step_11503⟩ := hL.1 N (fun z => Real.log (aux_sym_1914 z)) y
    (aux_lem_2878.contDiffAt.log (aux_lt_lem_788 hy0).ne')
  obtain ⟨L, h_step_56133, h_step_30974⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.aux_sym_3533 y)).IsHermitian := (C.aux_sym_2840.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.aux_sym_3533 y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add h_step_56133, fun V => ?_⟩
  rw [aux_sym_1527.aux_sym_198, ← (((h_step_28269 N 0).2 y hy0).2 V).1, h_step_11503, h_step_30974]
  simp only [aux_sym_1413, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem continuous_lem_203 (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) (V : AuxStruct22 N) :
    ContinuousOn (fun y => C.aux_sym_198 δ φ y V) C.aux_sym_8060 := by
  have hsub : C.aux_sym_8060 ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.aux_sym_3533 y i j) C.aux_sym_8060 := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.aux_sym_2840.1)
  have hK : ContinuousOn (fun y => aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V) C.aux_sym_8060 := by
    unfold aux_sym_1413 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := aux_lem_2878.continuous
  have hF : ContinuousOn (fun y => aux_decl_566 y V) C.aux_sym_8060 := by
    unfold aux_decl_566
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (aux_lt_lem_788 hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => aux_sym_3547 φ y V) C.aux_sym_8060 := by
    unfold aux_sym_3547
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold aux_sym_1527.aux_sym_198
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMatrixNs46
