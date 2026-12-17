import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs25

open MeasureMvpolyNs26

variable {N R : ℕ}

private theorem aux_eq_lem_2454 (a : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (a • y) = ‖a‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem eq_of_mvpoly_complex_lem_26 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : AuxStruct22 N) :
    mvpolyMatrixComplexDef_7 c (a • y) = mvpolyMatrixComplexDef_7 c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (aux_sym_1914 (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (aux_sym_1914 y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', aux_eq_lem_2454]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [mvpolyMatrixComplexDef_7, Matrix.of_apply, key]

theorem mvpoly_matrix_eq_of_complex_lem (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : AuxStruct22 N} (hy : aux_sym_1914 y = 1) :
    mvpolyMatrixComplexDef_7 c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [mvpolyMatrixComplexDef_7, hy]

theorem of_mvpoly_complex_lem_18 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 c y i j) {0}ᶜ := by
  have aux_sym_2202 : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : AuxStruct22 N => y p.1 * star (y p.2) / (aux_sym_1914 y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : AuxStruct22 N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : AuxStruct22 N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : AuxStruct22 N => (aux_sym_1914 y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (aux_lt_lem_788 hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have aux_sym_398 : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : AuxStruct22 N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (aux_sym_1914 y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (aux_sym_2202 p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => aux_sym_398 (c i j)

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs25
