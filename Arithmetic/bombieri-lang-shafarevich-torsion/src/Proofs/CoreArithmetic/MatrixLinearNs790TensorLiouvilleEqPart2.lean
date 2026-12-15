import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790
open Matrix Complex

private lemma tensor_liouville_eq_lem_242 (a b : ℝ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  simp only [complexAnalyticDef_42, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma matrix_linear_eq_of_matrix_lem_854 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E (x + y) z = artinGaloisDef_26 E x z + artinGaloisDef_26 E y z := by
  simp [artinGaloisDef_26, add_dotProduct]

private lemma matrix_linear_eq_of_matrix_lem_1306 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E x (y + z) = artinGaloisDef_26 E x y + artinGaloisDef_26 E x z := by
  simp [artinGaloisDef_26, mulVec_add, dotProduct_add]

private lemma core_arithmetic_eq_of_cont_matrix_lem {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => artinGaloisDef_26 E y p := by
  unfold artinGaloisDef_26
  fun_prop

private lemma cont_matrix_eq_lem_10 : Continuous complexAnalyticDef_42 := by
  unfold complexAnalyticDef_42
  fun_prop

private lemma core_arithmetic_eq_of_matrix_lem_796 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : SchemesCurvesNs116 E y (SchemesCurvesNs116 E z f) = complexAnalyticDef_42 (artinGaloisDef_26 E z y / 2) • SchemesCurvesNs116 E (y + z) f := by
  funext p
  simp only [SchemesCurvesNs116, Pi.smul_apply, smul_eq_mul, matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_of_matrix_lem_854]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← tensor_liouville_eq_lem_242, ← tensor_liouville_eq_lem_242]
  congr 2
  ring

private lemma core_arithmetic_prop_of_matrix_lem_42 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : ComplexAnalyticNs154 E J f) : ComplexAnalyticNs154 E J (SchemesCurvesNs116 E y f) where
  cont := by
    have h1 := (cont_matrix_eq_lem_10.comp ((core_arithmetic_eq_of_cont_matrix_lem E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  artinGaloisDef_934 q w := by
    rw [core_arithmetic_eq_of_matrix_lem_796]
    have h := (hf.artinGaloisDef_934 (q + y) w).const_mul (complexAnalyticDef_42 (artinGaloisDef_26 E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma sum_eq_of_matrix_lem_268 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, ComplexAnalyticNs154 E J (f i)) : ComplexAnalyticNs154 E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  artinGaloisDef_934 q w := by
    have h : (fun t : ℂ => SchemesCurvesNs116 E q (fun p => ∑ i, ξ i * f i p) (core_arithmetic_le_lem J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (SchemesCurvesNs116 E q (f i) (core_arithmetic_le_lem J t w) * exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [SchemesCurvesNs116, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).artinGaloisDef_934 q w).const_mul _

theorem matrix_linear_le_lem_136 : CombinatoricsGraphNs6 := by
  intro ι _ _ E J
  exact ⟨core_arithmetic_eq_of_matrix_lem_796 E, fun y f hf => core_arithmetic_prop_of_matrix_lem_42 E J y f hf, fun r ξ f hf => sum_eq_of_matrix_lem_268 E J r ξ f hf⟩

end MatrixLinearNs790
