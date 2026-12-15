import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs1820

open PolynomialRingsNs1856

variable {N R : ℕ}

private theorem norm_le_lem_182 (a : ℂ) (y : Space2 N) : matrixNormSumDef (a • y) = ‖a‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_832 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space2 N) :
    mvpolyPolyMatrixDef_26 c (a • y) = mvpolyPolyMatrixDef_26 c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (matrixNormSumDef (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (matrixNormSumDef y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', norm_le_lem_182]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [mvpolyPolyMatrixDef_26, Matrix.of_apply, key]

theorem mvpoly_poly_matrix_eq_lem_20 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space2 N} (hy : matrixNormSumDef y = 1) :
    mvpolyPolyMatrixDef_26 c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [mvpolyPolyMatrixDef_26, hy]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_250 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) {0}ᶜ := by
  have matrix_linear_exists_lem_288 : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : Space2 N => y p.1 * star (y p.2) / (matrixNormSumDef y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : Space2 N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : Space2 N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (matrixNormSumDef : Space2 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : Space2 N => (matrixNormSumDef y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (tensor_liouville_lt_lem_26 hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : Space2 N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (matrixNormSumDef y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (matrix_linear_exists_lem_288 p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => matrix_linear_eq_of_mvpoly_poly_lem_12 (c i j)

end Arithmetic2.Hyperbolic.PolynomialRingsNs1820
