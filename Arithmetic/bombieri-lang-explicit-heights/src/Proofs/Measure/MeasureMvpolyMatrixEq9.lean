import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.Measure.MeasureMvpolyMatrixEq8
import Proofs.Measure.MeasureMvpolyMatrixEq5

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs3

open MeasureMvpolyNs26

variable {N n R : ℕ}

private theorem aux_eq_lem_2454 (a : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (a • y) = ‖a‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem complex_lt_lem_28 {y : AuxStruct22 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ aux_sym_1914 (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := aux_lt_lem_788 hy
  refine ⟨Real.sqrt (aux_sym_1914 y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [aux_eq_lem_2454, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem mvpoly_eval_mem_of_complex_lem {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (h_step_41740 : complexDef_582) (hc : C.mvpolyMatrixComplexDef_14 δ φ e σ c) :
    ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, h_step_13830⟩ := complex_lt_lem_28 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.aux_sym_8060 := (((h_step_41740 N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu h_step_13830).1 i
  have h_step_12771 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_step_40749 := (((h_step_41740 N n C.toCone).2.2 _ hu).1 _ h_step_12771).2 _ htu
  have h_step_241 : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [h_step_241] at h_step_40749
  intro j
  have h := h_step_40749 j
  simp only [MeasureMvpolyNs6.eval_eq_lem_43 (hc.1 i _)] at h
  have aux_sym_5406 : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (aux_sym_5438 (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left aux_sym_5406

theorem matrix_of_mvpoly_complex_lem_2 (h_step_41740 : complexDef_582) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.mvpolyMatrixComplexDef_14 δ φ e σ c) {T : ℝ} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N}
    {L : ℂ → Fin (n + 1) → AuxStruct22 N} (hX : C.auxDef_5547 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (mvpolyComplexDef_12 σ c L X z)).PosDef := by
  have hy : X z ∈ C.aux_sym_8060 := (hX.1 z hz).1.1
  obtain ⟨r, hr, h_step_13830⟩ := complex_lt_lem_28 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.aux_sym_8060 := (((h_step_41740 N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu h_step_13830).2.2.1
  have h_step_54585 : mvpolyMatrixComplexDef_7 c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← MeasureMvpolyNs25.eq_of_mvpoly_complex_lem_26 c hr0 (X z), MeasureMvpolyNs25.mvpoly_matrix_eq_of_complex_lem c h_step_13830]
  have hinj : Function.Injective (aux_sym_313 σ L X z).mulVec := by
    intro w w' h
    by_contra aux_sym_8036
    exact MeasureMvpolyNs6.matrix_ne_zero_of_mvpoly_complex_lem h_step_41740 hc hX hz (sub_ne_zero.mpr aux_sym_8036)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_54585 ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs3
