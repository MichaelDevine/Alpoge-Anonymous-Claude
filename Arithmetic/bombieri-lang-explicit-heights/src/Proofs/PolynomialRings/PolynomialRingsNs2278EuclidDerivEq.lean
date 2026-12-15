import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs2278

open Arithmetic2.Hyperbolic

variable {n N : ℕ}

theorem euclid_deriv_eq_of_mvpoly_poly_lem_8 (G : MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    HasFDerivAt (fun z : Space2 N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : Space2 N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem deriv_eq_zero_of_mvpoly_poly_lem_26 (G : MvPolynomial (Fin N) ℂ) {χ : Space2 n → Space2 N}
    {y : Space2 n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : Space2 n) :
    deriv_sum_eq_lem_42 G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (euclid_deriv_eq_of_mvpoly_poly_lem_8 G (χ y)).comp y hχ.hasFDerivAt
  have h_deriv_hyp_28 : HasFDerivAt (fun z => eval (χ z) G) (0 : Space2 n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : Space2 n →L[ℂ] ℂ => L v) (hG.unique h_deriv_hyp_28)
  simpa [deriv_sum_eq_lem_42, dotProduct] using h1

theorem mvpoly_poly_eq_lem_2518 {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : Space2 N) :
    deriv_sum_eq_lem_42 G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [deriv_sum_eq_lem_42, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem diff_eq_of_mvpoly_poly_lem_12 (Z : CombinatoricsGraphNs30 n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (Space2 n)} {τ : Space2 n → ℂ} (hU : Z.IsDiffOnDiffMemPred U τ) {y : Space2 n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => abelianHeightsDef_36 S (z, τ z) / eval z Z.matrix_linear_eq_lem_10600) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.matrix_linear_eq_lem_10600 ≠ 0 := (hU.2.2 y hy).2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : Space2 n => eval z P) y :=
    fun P => (euclid_deriv_eq_of_mvpoly_poly_lem_8 P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => abelianHeightsDef_36 S (z, τ z)) y := by
    simp only [abelianHeightsDef_36, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (matrix_linear_eq_of_mvpoly_poly_lem_12 _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((matrix_linear_eq_of_mvpoly_poly_lem_12 Z.matrix_linear_eq_lem_10600).fun_inv hd)

theorem deriv_eq_of_diff_lem_78 {χ : Space2 n → Space2 N} {y : Space2 n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : Space2 n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end Arithmetic2.Hyperbolic.PolynomialRingsNs2278
