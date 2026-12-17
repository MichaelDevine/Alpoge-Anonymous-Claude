import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private theorem complex_deriv_eq_of_matrix_lem_5 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : matrixDef_329 ℂ c D)
    (aux_sym_6395 : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    aux_sym_1133 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (aux_sym_6395 _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • aux_sym_1133 ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_sym_165, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have aux_sym_6589 : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [aux_sym_1133, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, aux_sym_6589, map_sum]
  simp [map_smul]

theorem aux_lem_9571 : auxDef_10136 := by
  intro aux_sym_8118 aux_sym_3777 d n _ _ _ _ c D _ hc aux_sym_6395
  obtain ⟨h1, h2, h3⟩ := aux_sym_8118 ℂ (d → ℂ) D
  have hom : ∀ i, aux_sym_165 c i = fun w => aux_sym_1133 ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have h_step_15609 : matrixDef_329 ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 aux_sym_6395
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => complex_deriv_eq_of_matrix_lem_5 c D hc aux_sym_6395 a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 h_step_15609).1
  · have h_step_19795 : matrixDef_329 ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, aux_sym_1133 ℂ (aux_sym_165 c l) w (Pi.single k 1) =
        aux_sym_1133 ℂ (fun y => aux_sym_1133 ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          aux_sym_165 c l w * aux_sym_165 c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 h_step_15609).2 w hw (Pi.single k 1),
        (aux_sym_3777 ℂ (d → ℂ) n c w (Pi.single k 1) h_step_19795 (aux_sym_6395 w hw)).1]
      simp only [aux_sym_165]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end aux_sym_9078.aux_sym_5475
