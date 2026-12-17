import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureMvpolyMatrixEq8

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs21

open aux_sym_5167.AuxNs5459.MeasureMvpolyNs26 aux_sym_5167.AuxNs5459.MeasureMvpolyNs25

variable {N n : ℕ}

theorem complex_analytic_ne_zero_of_mvpoly_lem_2 (h_step_28269 : sum_aux_7) (h_step_41740 : complexDef_582) (h_step_48615 : matrixComplexAnalyticDef) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ h) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → AuxStruct22 N) (η : ℂ → AuxStruct22 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.aux_sym_8060 →
        -(β : ℝ) * aux_decl_566 (X z) (deriv X z) ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1413 (mvpolyMatrixComplexDef_7 h (X t)) (η t))) z 1 := by
  set K : Set (AuxStruct22 N) := {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} with h_step_23840
  have hK : IsCompact K := (h_step_41740 N n C.toCone).1
  have h0 : (0 : AuxStruct22 N) ∉ K := fun h => h.1.1 rfl
  have h_step_49761 : ∀ y ∈ K, (Matrix.of ((fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 h y i j) y)).PosDef := by
    intro y hy
    have hy' := (hc y hy.1 hy.2).1
    have he : Matrix.of ((fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 h y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j) := by
      rw [← mvpoly_matrix_eq_of_complex_lem h hy.2]
      rfl
    rw [he]
    exact hy'
  have aux_sym_3318 : ∀ (a : ℂ) (y : AuxStruct22 N), a ≠ 0 →
      (fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 h y i j) (a • y) = (fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 h y i j) y := by
    intro a y ha
    simp only [eq_of_mvpoly_complex_lem_26 h ha y]
  obtain ⟨b, hb, hB⟩ := h_step_48615 N C.R (fun y => fun i j => mvpolyMatrixComplexDef_7 h y i j) K (of_mvpoly_complex_lem_18 h) aux_sym_3318 hK h0 h_step_49761
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη h_step_41816 h_step_48588 => ?_⟩
  refine le_trans (b := -b * aux_decl_566 (X z) (deriv X z)) ?_ ?_
  · have hf : 0 ≤ aux_decl_566 (X z) (deriv X z) := (((h_step_28269 N 0).2 (X z) h_step_48588.1).2 (deriv X z)).2.1
    have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
    nlinarith
  have hpos : 0 < aux_sym_1914 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h_step_48588.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (aux_sym_1914 (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((h_step_41740 N n C.toCone).2.2 (X z) h_step_48588).1 a ha0 |>.1, ?_⟩
    simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη h_step_41816 ⟨a, hmem⟩

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs21
