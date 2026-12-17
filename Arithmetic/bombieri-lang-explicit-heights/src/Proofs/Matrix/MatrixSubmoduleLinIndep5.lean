import Proofs.Measure.MeasureIntegrableIntegral18

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MatrixSubmoduleNs14

variable {N : ℕ}

noncomputable def complexDef_178 (i : Fin N × Fin N × Bool) (y : AuxStruct22 N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / aux_sym_1914 y

private theorem aux_eq_lem_2454 (c : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (c • y) = ‖c‖ ^ 2 * aux_sym_1914 y := by
  simp [aux_sym_1914, Finset.mul_sum, mul_pow]

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem norm_le_lem_319 (y : AuxStruct22 N) (k : Fin N) : ‖y k‖ ^ 2 ≤ aux_sym_1914 y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem aux_lem_2878 : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem complex_lem_27 (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : AuxStruct22 N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : AuxStruct22 N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem aux_lem_2870 (i : Fin N × Fin N × Bool) : auxDef_262 (complexDef_178 i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((complex_lem_27 i).contDiffAt.div (f := fun y : AuxStruct22 N => _) aux_lem_2878.contDiffAt
      (aux_lt_lem_788 (by simpa using hy)).ne').contDiffWithinAt
  · unfold complexDef_178
    rw [aux_eq_lem_2454]
    have aux_sym_514 : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ aux_sym_514]

theorem aux_le_lem_6649 (i : Fin N × Fin N × Bool) (y : AuxStruct22 N) : |complexDef_178 i y| ≤ 1 := by
  unfold complexDef_178
  rcases eq_or_ne y 0 with rfl | hy
  · simp [aux_sym_1914]
  have hp := aux_lt_lem_788 hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := norm_le_lem_319 y i.1
  have h2 := norm_le_lem_319 y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem sum_eq_lem_205 (y : AuxStruct22 N) (hy : y ≠ 0) : ∑ k, complexDef_178 (k, k, false) y = 1 := by
  unfold complexDef_178
  rw [← Finset.sum_div, div_eq_one_iff_eq (aux_lt_lem_788 hy).ne']
  unfold aux_sym_1914
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem eq_of_complex_lem_584 (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem complex_sum_lem_36 (x w y : AuxStruct22 N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * complexDef_178 i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / aux_sym_1914 y := by
  unfold complexDef_178
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), eq_of_complex_lem_584]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem deriv_sum_eq_zero_lem (x w : AuxStruct22 N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * complexDef_178 i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * complexDef_178 i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [complex_sum_lem_36, hw]
    simp
  intro V
  simp_rw [complex_sum_lem_36]
  let A : AuxStruct22 N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : AuxStruct22 N →L[ℝ] ℂ)
  let B : AuxStruct22 N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : AuxStruct22 N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := aux_lt_lem_788 hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have aux_sym_8200 := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x aux_sym_8200
  have hinv : DifferentiableAt ℝ (fun y => (aux_sym_1914 y)⁻¹) x :=
    ((aux_lem_2878.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have h_step_25190 := hnum.mul hinv.hasFDerivAt
  have h_step_55675 : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / aux_sym_1914 y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (aux_sym_1914 y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [h_step_55675, h_step_25190.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (aux_sym_1914 x : ℂ) := by
    simp only [dotProduct, aux_sym_1914, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem eq_of_lin_indep_complex_lem {m : ℕ} (v : Fin m → AuxStruct22 N) (aux_sym_6589 : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : AuxStruct22 N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have aux_sym_10077 : (Matrix.of v).row = v := rfl
    rw [aux_sym_10077, finrank_span_eq_card aux_sym_6589, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end aux_sym_5167.AuxNs5459.MatrixSubmoduleNs14
