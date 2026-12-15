import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1856

variable {N : ℕ}

noncomputable def normDef_4 (i : Fin N × Fin N × Bool) (y : Space2 N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / matrixNormSumDef y

private theorem norm_le_lem_182 (c : ℂ) (y : Space2 N) : matrixNormSumDef (c • y) = ‖c‖ ^ 2 * matrixNormSumDef y := by
  simp [matrixNormSumDef, Finset.mul_sum, mul_pow]

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem norm_le_lem_1186 (y : Space2 N) (k : Fin N) : ‖y k‖ ^ 2 ≤ matrixNormSumDef y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem cont_eq_lem_50 : ContDiff ℝ ∞ (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem matrix_linear_eq_lem_1252 (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : Space2 N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : Space2 N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem matrix_linear_eq_lem_1190 (i : Fin N × Fin N × Bool) : IsMatrixLinearNeZeroPred2 (normDef_4 i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((matrix_linear_eq_lem_1252 i).contDiffAt.div (f := fun y : Space2 N => _) cont_eq_lem_50.contDiffAt
      (tensor_liouville_lt_lem_26 (by simpa using hy)).ne').contDiffWithinAt
  · unfold normDef_4
    rw [norm_le_lem_182]
    have norm_le_lem_26 : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ norm_le_lem_26]

theorem abs_le_lem_1498 (i : Fin N × Fin N × Bool) (y : Space2 N) : |normDef_4 i y| ≤ 1 := by
  unfold normDef_4
  rcases eq_or_ne y 0 with rfl | hy
  · simp [matrixNormSumDef]
  have hp := tensor_liouville_lt_lem_26 hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := norm_le_lem_1186 y i.1
  have h2 := norm_le_lem_1186 y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem sum_eq_lem_610 (y : Space2 N) (hy : y ≠ 0) : ∑ k, normDef_4 (k, k, false) y = 1 := by
  unfold normDef_4
  rw [← Finset.sum_div, div_eq_one_iff_eq (tensor_liouville_lt_lem_26 hy).ne']
  unfold matrixNormSumDef
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem matrix_linear_eq_lem_7752 (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem matrix_linear_eq_of_sum_lem_60 (x w y : Space2 N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * normDef_4 i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / matrixNormSumDef y := by
  unfold normDef_4
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), matrix_linear_eq_lem_7752]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem deriv_sum_eq_zero_lem_4 (x w : Space2 N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * normDef_4 i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * normDef_4 i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [matrix_linear_eq_of_sum_lem_60, hw]
    simp
  intro V
  simp_rw [matrix_linear_eq_of_sum_lem_60]
  let A : Space2 N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : Space2 N →L[ℝ] ℂ)
  let B : Space2 N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : Space2 N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := tensor_liouville_lt_lem_26 hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have mvpoly_poly_tot_deg_le_lem_206 := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x mvpoly_poly_tot_deg_le_lem_206
  have hinv : DifferentiableAt ℝ (fun y => (matrixNormSumDef y)⁻¹) x :=
    ((cont_eq_lem_50.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have h_le_hyp_7034 := hnum.mul hinv.hasFDerivAt
  have h_eq_hyp_9734 : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / matrixNormSumDef y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (matrixNormSumDef y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [h_eq_hyp_9734, h_le_hyp_7034.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (matrixNormSumDef x : ℂ) := by
    simp only [dotProduct, matrixNormSumDef, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem matrix_linear_eq_of_lin_indep_lem_10 {m : ℕ} (v : Fin m → Space2 N) (core_arithmetic_eq_lem_15176 : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : Space2 N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have artin_galois_le_lem_3434 : (Matrix.of v).row = v := rfl
    rw [artin_galois_le_lem_3434, finrank_span_eq_card core_arithmetic_eq_lem_15176, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end Arithmetic2.Hyperbolic.MatrixLinearNs1856
