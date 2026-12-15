import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private theorem deriv_sum_eq_of_matrix_det_lem {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : IsAnalyticMatrixMatrixEqPred ℂ c D)
    (diff_det_eq_of_matrix_lem_6 : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    convexMeasureDef_96 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (diff_det_eq_of_matrix_lem_6 _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • convexMeasureDef_96 ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [artinGaloisDef_26, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have core_arithmetic_eq_lem_15176 : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [convexMeasureDef_96, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, core_arithmetic_eq_lem_15176, map_sum]
  simp [map_smul]

theorem core_arithmetic_eq_lem_7454 : IsMatrixLinearEqPred1404 := by
  intro val_fld_4958 polynomial_rings_le_lem_644 d n _ _ _ _ c D _ hc diff_det_eq_of_matrix_lem_6
  obtain ⟨h1, h2, h3⟩ := val_fld_4958 ℂ (d → ℂ) D
  have hom : ∀ i, artinGaloisDef_26 c i = fun w => convexMeasureDef_96 ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have h_step_hyp_17704 : IsAnalyticMatrixMatrixEqPred ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 diff_det_eq_of_matrix_lem_6
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => deriv_sum_eq_of_matrix_det_lem c D hc diff_det_eq_of_matrix_lem_6 a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 h_step_hyp_17704).1
  · have h_step_hyp_22396 : IsAnalyticMatrixMatrixEqPred ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, convexMeasureDef_96 ℂ (artinGaloisDef_26 c l) w (Pi.single k 1) =
        convexMeasureDef_96 ℂ (fun y => convexMeasureDef_96 ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          artinGaloisDef_26 c l w * artinGaloisDef_26 c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 h_step_hyp_17704).2 w hw (Pi.single k 1),
        (polynomial_rings_le_lem_644 ℂ (d → ℂ) n c w (Pi.single k 1) h_step_hyp_22396 (diff_det_eq_of_matrix_lem_6 w hw)).1]
      simp only [artinGaloisDef_26]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end MatrixLinearNs2372.MatrixLinearNs1428
