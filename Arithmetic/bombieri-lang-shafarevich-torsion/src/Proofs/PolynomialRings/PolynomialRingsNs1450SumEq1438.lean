import Proofs.MatrixLinear.MatrixLinearNs2896MatrixLinearEq

noncomputable section

open Metric
open scoped ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1450

open Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960 Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2896

variable {N n : ℕ}

theorem sum_eq_lem_1438 (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space2 C.R) (y : Space2 N)
    (z : ℂ) : C.mvpolyPolyCoeffDef y (finrankSubmoduleSubmoduleDef U c z) =
      Fin.cons (C.mvpolyPolyCoeffDef y (c z) 0) fun j => ∑ a, U z j a • C.mvpolyPolyCoeffDef y (c z) a.succ := by
  unfold Pair.mvpolyPolyCoeffDef
  congr 1
  funext j
  simp only [finrankSubmoduleSubmoduleDef, sum_eq_of_mvpoly_poly_lem_66, Fin.cons_succ]

theorem polynomial_rings_prop_of_matrix_det_lem {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (diff_det_eq_of_matrix_lem_6 : (Matrix.of (U z)).det ≠ 0) : C.LinearRecurrenceNs4 (X z) (finrankSubmoduleSubmoduleDef U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [sum_eq_lem_1438, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have coeff_ne_zero_of_val_lem : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [coeff_ne_zero_of_val_lem, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero diff_det_eq_of_matrix_lem_6 hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem matrix_eq_lem_964 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space2 C.R) (z : ℂ)
    (y : Space2 N) (ξ : Space2 C.P) : (fun j => ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value y (finrankSubmoduleSubmoduleDef U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value y (c z a))
  simp only [finrankSubmoduleSubmoduleDef, sum_eq_of_mvpoly_poly_lem_66, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_656 (hPL : IsSumIffPred8) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ h) {T : ℝ}
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (diff_det_eq_of_matrix_lem_6 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_mem_hyp_4184 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (finrankSubmoduleSubmoduleDef U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X z) (finrankSubmoduleSubmoduleDef U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (finrankSubmoduleSubmoduleDef U c z) := fun z hz =>
    polynomial_rings_prop_of_matrix_det_lem hX hz (diff_det_eq_of_matrix_lem_6 z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (finrankSubmoduleSubmoduleDef U c z) (hbasis z hz') fun ξ hξ => ?_
  have h_eq_hyp_6184 : PolynomialRingsNs1856.mvpolyPolyMatrixDef_26 h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [PolynomialRingsNs1856.mvpolyPolyMatrixDef_26, hn1, Complex.ofReal_one, div_one]
  rw [matrix_eq_lem_964, matrix_linear_eq_of_matrix_lem_520, h_mem_hyp_4184 z hz, ← h_eq_hyp_6184, mvpoly_poly_eq_lem_1382 hPL hX hz' hξ]
  exact matrix_linear_eq_of_matrix_lem_496 _ _ _

end Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1450
