import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem det_eq_of_matrix_lem_182 {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.MatrixLinearNs1264 fun x => A x i j) :
    U.MatrixLinearNs1264 fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact sum_eq_lem_1558 fun s _ => polynomial_rings_eq_lem_1782 (polynomial_rings_eq_lem_2060 _) (prod_mem_lem_52 fun i _ => hA _ _)

theorem diff_cont_matrix_ne_zero_lem (A : Space2 n →L[ℂ] Space2 n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem deriv_eq_of_diff_lem_14 {u v : Space2 n → ℂ} {ξ : Space2 n} (hu : DifferentiableAt ℂ u ξ)
    (core_arithmetic_eq_lem_15176 : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ core_arithmetic_eq_lem_15176.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem det_deriv_exists_lem (pa : IsDerivExistsPred6) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h) :
    ∃ K, U.MatrixLinearNs1264 K ∧ ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, h_exp_le_hyp_114⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    det_eq_of_matrix_lem_182 fun i j => polynomial_rings_eq_lem_5256 (polynomial_rings_eq_lem_1782 hh (hD i j)) (polynomial_rings_eq_lem_1782 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => deriv_eq_of_diff_lem_14 (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, h_exp_le_hyp_114 O σ hσ ξ hξ j]
  rw [diff_cont_matrix_ne_zero_lem, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
