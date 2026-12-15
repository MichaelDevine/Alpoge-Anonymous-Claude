import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyIdeal
import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyNorm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs1474

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : MatrixLinearNs626 X n} {W : Fin r → X → ℂ}

private theorem polynomial_rings_eq_lem_5396 (hW : ∀ i, U.MatrixLinearNs1264 (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.MatrixLinearNs1264 fun x => l fun i => W i x := by
  refine polynomial_rings_eq_lem_742 (sum_eq_lem_1558 (s := Finset.univ) fun i _ =>
    polynomial_rings_eq_lem_1782 (hW i) (polynomial_rings_eq_lem_2060 (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem norm_exists_lem_50 (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(matrixNormSumDef v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_le_lem_1186 v)) (norm_nonneg _)

private theorem mvpoly_poly_norm_exists_lem_28 (sh : IsMvpolyPolyDerivNeZeroPred) (li : Liouville) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hW : ∀ i, U.MatrixLinearNs1264 (W i)) (h : ∀ x ∈ U.Ω, 0 < cont_measurable_norm_eq_lem W x) {ξ : Space2 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(cont_measurable_norm_eq_lem W x) := by
  have : Finite (U.abs_le_lem_6 ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.abs_le_lem_6 ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((lin_indep_iff_lem_6 _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := mvpoly_poly_norm_exists_lem_12 sh li hU (polynomial_rings_eq_lem_5396 hW l)
  obtain ⟨K, -, hK⟩ := norm_exists_lem_50 l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end PolynomialRingsNs1474

open PolynomialRingsNs1474 in
theorem polynomial_rings_eq_lem_4716 : IsPolynomialRingsEqPred90 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_46 U (g := fun x => √(cont_measurable_norm_eq_lem W x))
    fun ξ hξ => mvpoly_poly_norm_exists_lem_28 sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : artin_galois_eq_lem_56 U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * cont_measurable_norm_eq_lem W x := by
    have := pow_le_pow_left₀ (pow_nonneg (mvpoly_poly_iff_lem_110 _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (mvpoly_poly_tot_deg_iff_lem_22 _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end Arithmetic2.MilnorWood.MatrixLinearNs116
