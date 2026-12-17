import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetComplex4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs53

open aux_sym_5167.AuxNs5459

private theorem norm_le_of_complex_lem_162 {R : ℕ} (D : Matrix (Fin R) (Fin R) ℂ) (x : AuxStruct22 R) :
    ‖star x ⬝ᵥ D *ᵥ x‖ ≤ (∑ i, ∑ k, ‖D i k‖) * aux_sym_1914 x := by
  have hx : ∀ i, ‖x i‖ ^ 2 ≤ aux_sym_1914 x := fun i => by
    unfold aux_sym_1914
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h_step_12338 : ∀ i k, ‖star (x i) * (D i k * x k)‖ ≤ ‖D i k‖ * aux_sym_1914 x := fun i k => by
    rw [norm_mul, norm_mul, norm_star]
    have h1 : ‖x i‖ * ‖x k‖ ≤ aux_sym_1914 x := by
      nlinarith [hx i, hx k, sq_nonneg (‖x i‖ - ‖x k‖), norm_nonneg (x i), norm_nonneg (x k)]
    nlinarith [norm_nonneg (D i k)]
  simp only [dotProduct, mulVec, Pi.star_apply]
  calc ‖∑ i, star (x i) * ∑ k, D i k * x k‖ ≤ ∑ i, ‖star (x i) * ∑ k, D i k * x k‖ := norm_sum_le _ _
    _ = ∑ i, ‖∑ k, star (x i) * (D i k * x k)‖ := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖star (x i) * (D i k * x k)‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ k, ‖D i k‖ * aux_sym_1914 x := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h_step_12338 i k
    _ = (∑ i, ∑ k, ‖D i k‖) * aux_sym_1914 x := by rw [Finset.sum_mul]; simp only [Finset.sum_mul]

theorem eventually_nhds_le_of_matrix_lem {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} {m : ℝ} (hm : 0 < m)
    (hc : ∀ x : AuxStruct22 R, m * aux_sym_1914 x ≤ (star x ⬝ᵥ c *ᵥ x).re) :
    ∀ᶠ c' in 𝓝 c, ∀ x : AuxStruct22 R, m / 2 * aux_sym_1914 x ≤ (star x ⬝ᵥ c' *ᵥ x).re := by
  set ε : ℝ := m / (2 * ((R : ℝ) ^ 2 + 1)) with hε
  have h_step_49640 : 0 < ε := by positivity
  have hentry : ∀ i k, ∀ᶠ c' in 𝓝 c, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε := fun i k => by
    have hcont : Continuous fun c' : Matrix (Fin R) (Fin R) ℂ => c' i k := continuous_id.matrix_elem i k
    have := hcont.tendsto c
    exact (Metric.tendsto_nhds.1 this) ε h_step_49640 |>.mono fun c' h => by rwa [dist_eq_norm] at h
  have aux_sym_3246 : ∀ᶠ c' in 𝓝 c, ∀ i k, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε :=
    eventually_all.2 fun i => eventually_all.2 fun k => hentry i k
  filter_upwards [aux_sym_3246] with c' hc' x
  have hsum : (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ m / 2 := by
    calc (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ ∑ _i : Fin R, ∑ _k : Fin R, ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hc' i k).le
      _ = (R : ℝ) ^ 2 * ε := by simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ m / 2 := by
          rw [hε]
          have hR : (0 : ℝ) ≤ (R : ℝ) ^ 2 := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hdiff := norm_le_of_complex_lem_162 (c' - c) x
  have hsplit : star x ⬝ᵥ c' *ᵥ x = star x ⬝ᵥ c *ᵥ x + star x ⬝ᵥ (c' - c) *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub]; ring
  have aux_sym_8919 : -(‖star x ⬝ᵥ (c' - c) *ᵥ x‖) ≤ (star x ⬝ᵥ (c' - c) *ᵥ x).re := by
    have := Complex.abs_re_le_norm (star x ⬝ᵥ (c' - c) *ᵥ x)
    linarith [neg_abs_le (star x ⬝ᵥ (c' - c) *ᵥ x).re]
  have h_step_36865 : 0 ≤ aux_sym_1914 x := Finset.sum_nonneg fun i _ => by positivity
  rw [hsplit, Complex.add_re]
  have := hc x
  nlinarith

private theorem eq_zero_of_matrix_complex_lem_31 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (x : AuxStruct22 R) :
    (star x ⬝ᵥ c *ᵥ x).im = 0 := by
  have h : star (star x ⬝ᵥ c *ᵥ x) = star x ⬝ᵥ c *ᵥ x := by
    conv_lhs => rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hc.eq]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem of_matrix_complex_lem_93 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) {m : ℝ} (hm : 0 < m)
    (h : ∀ x : AuxStruct22 R, m * aux_sym_1914 x ≤ (star x ⬝ᵥ c *ᵥ x).re) : c.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hc fun x hx => ?_
  have hpos : 0 < aux_sym_1914 x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    unfold aux_sym_1914
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2) (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  exact Complex.pos_iff.2 ⟨lt_of_lt_of_le (by positivity) (h x), (eq_zero_of_matrix_complex_lem_31 hc x).symm⟩

theorem continuous_lem_123 {N n : ℕ} : Continuous (matrixDetComplexDef_35 (N := N) n) := by
  unfold matrixDetComplexDef_35
  refine Continuous.div_const (continuous_finsetSum _ fun α _ => ?_) _
  exact Complex.continuous_re.comp (continuous_id.matrix_submatrix α α).matrix_det

theorem matrix_complex_lem_38 {N R : ℕ} : Continuous fun p : (Fin R → AuxStruct22 N) × Matrix (Fin R) (Fin R) ℂ =>
    matrixComplexSumDef_7 p.1 p.2 := by
  unfold matrixComplexSumDef_7
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  refine Continuous.smul (continuous_snd.matrix_elem i k) ?_
  exact Continuous.matrix_vecMulVec ((continuous_apply k).comp continuous_fst)
    ((continuous_apply i).comp continuous_fst).star

theorem continuous_lem_139 {N : ℕ} : Continuous (matrixComplexDef_23 (N := N)) := by
  unfold matrixComplexDef_23
  exact continuous_const.sub (Continuous.matrix_vecMulVec continuous_id continuous_id.star)

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs53
