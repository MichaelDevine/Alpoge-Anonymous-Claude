import Mathlib
import Proofs.Measure.MeasurableMeasureIntegral11
import Proofs.Measure.MeasureDerivDistLe
import Proofs.Calculus.ComplexDerivFilterLe

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_step_15108 μ ι : Type} [Fintype κ] [Fintype h_step_15108] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem deriv_eq_lem_7 {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem aux_lem_10107 {X : Type} {C : AuxStruct76 X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, aux_sym_7951 C d fun x => F x i) : normDef_36 C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (sum_lem_34 Finset.univ fun i => aux_lem_31517 (h i) _)

theorem aux_lem_12790 {H : X → h_step_15108 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem deriv_eq_lem {H : X → h_step_15108 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [deriv_eq_lem_7 (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(deriv_eq_lem_7 h ζ i).symm, (deriv_eq_lem_7 h' ζ i).symm]

structure aux_sym_6093 (C : AuxStruct76 X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  aux_sym_4494 : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, normDef_36 C M fun x => m x (fderiv ℝ l x (ξ x e))
  aux_sym_5331 : ∀ j, aux_sym_7951 C M (ψ j)
  aux_sym_2926 : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end aux_sym_3620.aux_sym_10360
