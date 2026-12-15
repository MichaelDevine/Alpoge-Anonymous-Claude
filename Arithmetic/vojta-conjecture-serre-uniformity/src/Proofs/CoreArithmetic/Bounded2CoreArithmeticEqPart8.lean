import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2440

private theorem core_arithmetic_eq_lem_20548 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → convexMeasureDef_52) (p : ℝ) :
    MatrixLinearNs2764 (convexMeasureDef_90 1 (Z ∘ Prod.map f id)) (matrix_linear_exists_lem_20 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, convexMeasureDef_90 1 (Z ∘ Prod.map f id) x ω ≠ matrix_linear_exists_lem_20 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [convexMeasureDef_90, matrix_linear_exists_lem_20, MatrixLinearNs370.convex_measure_iff_lem_130.mpr (one_mem _)]
    rfl
  simp only [MatrixLinearNs2764, Nat.cast_zero, zero_mul]
  exact (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 h).le

end CoreArithmeticNs2440

theorem core_arithmetic_eq_lem_16714 : IsCoreArithmeticEqPred506 := by
  intro val_fld_2900 val_fld_4502 val_fld_5506 val_fld_6054 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c IsConvexMeasureExistsPred82 hf hint hab
    witt_subspace_eq_zero_lem_174 hrep
  have hrows := (val_fld_6054 K).1 σ
  have hsub : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ ∘ f) b y e i c := by
    have h := (val_fld_5506 K hK (Z ∘ Prod.map f id) (K.polynomial_rings_eq_lem_4394 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.polynomial_rings_eq_lem_4394 σ ∘ f) 1 b y e i 0 c (fun _ => IsConvexMeasureExistsPred82 _) (CoreArithmeticNs2440.core_arithmetic_eq_lem_20548 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (val_fld_2900 K.S).mono hsub.2 le_rfl fun P hP h_step_hyp_11990 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((val_fld_4502 K.S P (K.polynomial_rings_eq_lem_4394 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab witt_subspace_eq_zero_lem_174).2]
  exact h_step_hyp_11990.2 E hE

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
