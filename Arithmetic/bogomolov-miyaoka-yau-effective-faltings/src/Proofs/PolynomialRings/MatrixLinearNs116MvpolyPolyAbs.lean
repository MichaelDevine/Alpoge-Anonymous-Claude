import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs1138

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : MatrixLinearNs626 X n} {f : ι → X → ℂ}

theorem mvpoly_poly_abs_eq_zero_lem_16 {Δ : MvPolynomial (Fin n) ℂ} {ξ : Space2 n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : Space2 n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem sum_eventually_of_mvpoly_poly_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hf : ∀ i, U.ComplexAnalyticNs154 (f i)) (ξ v : Space2 n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.abs_le_lem_6 (ξ + z • v), cont_measurable_norm_eq_lem f x = cont_measurable_norm_eq_lem g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.deg_ne_lem × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [sum_mem_lem_1240 (h2 _ hz)]
    simp only [cont_measurable_norm_eq_lem, Hyperbolic.matrixNormSumDef]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem norm_sum_le_lem_150 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {m : ℕ} (hf : ∀ i, f i ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α))
    (ξ v : Space2 n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.abs_le_lem_6 (ξ + s • v), cont_measurable_norm_eq_lem f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + matrixNormSumDef (ξ + s • v) ≤ (1 + 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := polynomial_rings_le_lem_1558 ξ (s • v)
    rw [norm_le_lem_182] at h
    nlinarith [polynomial_rings_le_lem_1180 v, mul_nonneg (polynomial_rings_le_lem_1180 ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef v := by linarith [polynomial_rings_le_lem_1180 ξ, polynomial_rings_le_lem_1180 v]
  refine ⟨U.deg_ne_lem * ((∑ i, |C i|) * (1 + 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [mvpoly_poly_exists_lem_96 hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [sum_mem_lem_1240 (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, exp_eq_lem_40, ((h1 j).2.2 _ hm).2] at h
  have h0 := cont_lt_lem_10 (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end PolynomialRingsNs1138

end Arithmetic2.MilnorWood.MatrixLinearNs116
