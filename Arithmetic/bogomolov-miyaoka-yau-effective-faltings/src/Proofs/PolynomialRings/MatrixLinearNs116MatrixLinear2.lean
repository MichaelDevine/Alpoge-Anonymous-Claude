import Proofs.ComplexAnalytic.MatrixLinearNs116LengthPolynomialRingsLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ}

def matrix_linear_prop_lem_2 (a : Space2 (n + 1)) (z : Space2 n) : Space2 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem diff_eq_lem_82 (a : Space2 (n + 1)) (z : Space2 n) : Fin.tail (matrix_linear_prop_lem_2 a z) = z := by
  simp [matrix_linear_prop_lem_2]

theorem diff_eq_lem_8 (a : Space2 (n + 1)) : Differentiable ℂ (matrix_linear_prop_lem_2 a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [matrix_linear_prop_lem_2, Fin.cons_zero]; fun_prop
  · simp only [matrix_linear_prop_lem_2, Fin.cons_succ]; fun_prop

theorem polynomial_rings_eq_of_diff_lem (z : Space2 n) : Differentiable ℂ fun a : Space2 (n + 1) => matrix_linear_prop_lem_2 a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [matrix_linear_prop_lem_2, Fin.cons_zero]; fun_prop
  · simp only [matrix_linear_prop_lem_2, Fin.cons_succ]; fun_prop

theorem sum_eq_lem_1644 (ξ : Space2 (n + 1)) : matrix_linear_prop_lem_2 (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [matrix_linear_prop_lem_2]

theorem sum_eq_lem_1210 (a : Space2 (n + 1)) (u v : Space2 n) (s : ℂ) : matrix_linear_prop_lem_2 a (u + s • v) =
    matrix_linear_prop_lem_2 a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : Space2 (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [matrix_linear_prop_lem_2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [matrix_linear_prop_lem_2]

theorem polynomial_rings_exists_lem_524 (a : Space2 (n + 1)) (z : Space2 n) : matrixNormSumDef z ≤ matrixNormSumDef (matrix_linear_prop_lem_2 a z) := by
  simp [matrix_linear_prop_lem_2, matrixNormSumDef, Fin.sum_univ_succ]

theorem norm_sum_exists_lem_10 (a : Space2 (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + matrixNormSumDef (matrix_linear_prop_lem_2 a z) ≤ K * (1 + matrixNormSumDef z) := by
  refine ⟨1 + matrixNormSumDef a, by linarith [polynomial_rings_le_lem_1180 a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + matrixNormSumDef z := by
    simp [matrixNormSumDef, Fin.sum_univ_succ]
  have h4 : matrixNormSumDef (matrix_linear_prop_lem_2 a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + matrixNormSumDef z := by
    simp [matrix_linear_prop_lem_2, matrixNormSumDef, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ matrixNormSumDef a * _ at h5
  linarith

variable {X : Type} (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1))

theorem mvpoly_poly_sum_eq_lem_36 (z : Space2 n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (matrix_linear_prop_lem_2 a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      matrix_linear_prop_lem_2 a z j := Fin.cases (by simp [matrix_linear_prop_lem_2]) (by simp [matrix_linear_prop_lem_2])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem polynomial_rings_iff_lem_272 (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ matrix_linear_prop_lem_2 a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : matrix_linear_prop_lem_2 a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem polynomial_rings_eq_lem_830 (z : Space2 n) : (U.slice a).abs_le_lem_6 z = U.abs_le_lem_6 (matrix_linear_prop_lem_2 a z) := by
  ext x
  simp only [MatrixLinearNs626.abs_le_lem_6, mem_inter_iff, polynomial_rings_iff_lem_272, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', diff_eq_lem_82]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem polynomial_rings_prop_lem_938 [TopologicalSpace X] {O : Set (Space2 (n + 1))} {σ : Space2 (n + 1) → X} (h : U.IsDiffOnDiffMemPred O σ) :
    (U.slice a).IsDiffOnDiffMemPred (matrix_linear_prop_lem_2 a ⁻¹' O) (σ ∘ matrix_linear_prop_lem_2 a) := by
  have hc := (diff_eq_lem_8 a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (matrix_linear_prop_lem_2 a z) ∈ (U.slice a).abs_le_lem_6 z := by
    rw [polynomial_rings_eq_lem_830]
    exact h.2.2 _ hz
  exact this

end Arithmetic2.MilnorWood.MatrixLinearNs116
