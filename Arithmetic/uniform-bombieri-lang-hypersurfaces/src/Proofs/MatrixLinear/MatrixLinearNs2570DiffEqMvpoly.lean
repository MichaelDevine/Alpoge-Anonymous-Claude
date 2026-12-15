import Proofs.PolynomialRings.MatrixLinearNs2570ArtinGaloisSpread

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ}

private theorem diff_eq_of_mvpoly_poly_lem_2 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Differentiable ℂ fun z : Space2 n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact Differentiable.fun_sum fun k _ =>
    ((mvpoly_poly_eq_lem_712 _).comp differentiable_fst).mul (differentiable_snd.pow k)

private theorem mvpoly_poly_deriv_eq_lem_190 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (a : Space2 n) (s w : ℂ) :
    fderiv ℂ (fun z : Space2 n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2) (a, s) (0, w) =
      w * Q.derivative.eval₂ (MvPolynomial.eval a) s := by
  have h1 := (diff_eq_of_mvpoly_poly_lem_2 Q (a, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))
  have h2 := (Q.map (MvPolynomial.eval a)).hasDerivAt s
  simp only [Polynomial.derivative_map, Polynomial.eval_map] at h2
  rw [← h1.unique h2, ← smul_eq_mul, ← map_smul]
  simp

theorem det_deriv_ne_zero_of_mvpoly_poly_lem {T : Space2 n → Space2 n} {ξ : Space2 n} (hT : DifferentiableAt ℂ T ξ)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
    (h₀ : ∀ j, ∀ᶠ ζ in 𝓝 ξ, (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j) = 0)
    (h₁ : ∀ j, (Q j).derivative.eval₂ (MvPolynomial.eval (T ξ)) (ξ j) ≠ 0) : (fderiv ℂ T ξ).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 diff_det_eq_of_matrix_lem_6 (LinearMap.ker_eq_bot'.2 fun v core_arithmetic_eq_lem_15176 => funext fun j => ?_)
  have hP : HasFDerivAt (fun ζ : Space2 n => (T ζ, ζ j))
      ((fderiv ℂ T ξ).prod (ContinuousLinearMap.proj j)) ξ := hT.hasFDerivAt.prodMk (hasFDerivAt_apply j ξ)
  have h0 : HasFDerivAt (fun ζ : Space2 n => (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j)) (0 : Space2 n →L[ℂ] ℂ) ξ :=
    (hasFDerivAt_const (0 : ℂ) ξ).congr_of_eventuallyEq (h₀ j)
  have h1 := HasFDerivAt.comp (f := fun ζ : Space2 n => (T ζ, ζ j)) ξ
    (diff_eq_of_mvpoly_poly_lem_2 (Q j) (T ξ, ξ j)).hasFDerivAt hP
  have h2 := h1.unique h0
  have h3 := DFunLike.congr_fun h2 v
  have hv' : fderiv ℂ T ξ v = 0 := core_arithmetic_eq_lem_15176
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, hv',
    mvpoly_poly_deriv_eq_lem_190, zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_right (h₁ j)

theorem matrix_det_ne_zero_lem_44 {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} {f : Fin n → X → ℂ} {h : X → ℂ}
    (sh : IsMvpolyPolyDerivNeZeroPred) (al : Algebraic2) (hU : U.IsMatrixLinearEqPred1430) (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h)
    (hi : U.Indep f h) : ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ ∃ ξ ∈ O, h (σ ξ) ≠ 0 ∧
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det ≠ 0 := by
  have H : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) ≠ 0 := fun j => by
    simpa using (al n X U h hU hh).2 f _ (fun _ => 1) hf hi (mvpoly_poly_eq_lem_316 (MvPolynomial.X j)) (polynomial_rings_eq_lem_2060 1)
      (hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩)
  choose Q hQ hQ' using H
  have hp : ∀ j, U.MatrixLinearNs1264 fun x => U.p x j := fun j => by simpa using mvpoly_poly_eq_lem_316 (U := U) (MvPolynomial.X j)
  choose N G hG hG' using fun j => mvpoly_poly_eq_lem_1192 hf hh (hp j) (Q j).derivative
  obtain ⟨x₀, hx₀, h₀, -⟩ := hi 1 one_ne_zero
  obtain ⟨x, hx, coeff_ne_zero_of_val_lem⟩ := convex_measure_exists_lem_124 sh hU (F := fun o : Option (Fin n) => o.elim h G)
    (fun o => by
      cases o with
      | none => exact hh.1
      | some j => exact (hG j).1)
    (fun o => by
      cases o with
      | none => exact ⟨x₀, hx₀, h₀⟩
      | some j =>
        obtain ⟨y, hy, hy0, hy'⟩ := hQ' j
        exact ⟨y, hy, (hG' j y hy hy0).trans_ne (mul_ne_zero (pow_ne_zero _ hy0) hy')⟩)
  obtain ⟨r, hr, σ, hσ, e⟩ := convex_measure_exists_lem_188 sh hU.1 hx
  have hb := ball_mem_nhds (U.p x) hr
  have hx0 : h (σ (U.p x)) ≠ 0 := e.symm ▸ coeff_ne_zero_of_val_lem none
  have hd := (hh.1 _ _ hσ).differentiableAt hb
  refine ⟨_, σ, hσ, U.p x, mem_ball_self hr, hx0, det_deriv_ne_zero_of_mvpoly_poly_lem
    (differentiableAt_pi.2 fun i => ?_) Q (fun j => ?_) fun j => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (((hf i).1 _ _ hσ).differentiableAt hb).mul (hd.inv hx0)
  · filter_upwards [hb, hd.continuousAt.eventually_ne hx0] with ζ hζ h0
    simpa only [(hσ.2.2 ζ hζ).2] using hQ j _ (hσ.2.2 ζ hζ).1 h0
  · rw [e]
    exact right_ne_zero_of_mul ((hG' j x hx (coeff_ne_zero_of_val_lem none)).symm.trans_ne (coeff_ne_zero_of_val_lem (some j)))

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
