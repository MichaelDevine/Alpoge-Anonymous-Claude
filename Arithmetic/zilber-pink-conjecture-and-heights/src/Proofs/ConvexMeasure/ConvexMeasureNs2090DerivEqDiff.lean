import Mathlib
import Proofs.ConvexMeasure.ConvexMeasureNs2090MatrixLinearNs2330
import Proofs.ConvexMeasure.KCoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2598CompactAbsLe

set_option autoImplicit false

namespace CoreArithmeticNs1418.ConvexMeasureNs2090

open MatrixLinearNs610.K MatrixLinearNs610.K.CoreArithmeticNs1292 MatrixLinearNs610.K.MatrixLinearNs2240 MatrixLinearNs610.K.CoreArithmeticNs2598 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_ne_zero_hyp_520 μ ι : Type} [Fintype κ] [Fintype h_ne_zero_hyp_520] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem deriv_eq_of_diff_lem_28 {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem convex_measure_eq_lem_2312 {X : Type} {C : CoreArithmeticNs812 X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, MatrixLinearNs2040 C d fun x => F x i) : IsCoreArithmeticEqPred2632 C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (sum_mem_lem_332 Finset.univ fun i => matrix_linear_eq_lem_13268 (h i) _)

theorem convex_measure_eq_lem_2906 {H : X → h_ne_zero_hyp_520 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem deriv_eq_of_diff_lem_8 {H : X → h_ne_zero_hyp_520 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [deriv_eq_of_diff_lem_28 (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(deriv_eq_of_diff_lem_28 h ζ i).symm, (deriv_eq_of_diff_lem_28 h' ζ i).symm]

structure MatrixLinearNs1560 (C : CoreArithmeticNs812 X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  artin_galois_mem_lem_526 : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, IsCoreArithmeticEqPred2632 C M fun x => m x (fderiv ℝ l x (ξ x e))
  matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ j, MatrixLinearNs2040 C M (ψ j)
  IsMvpolyPolyCardExistsPred10 : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end CoreArithmeticNs1418.ConvexMeasureNs2090
