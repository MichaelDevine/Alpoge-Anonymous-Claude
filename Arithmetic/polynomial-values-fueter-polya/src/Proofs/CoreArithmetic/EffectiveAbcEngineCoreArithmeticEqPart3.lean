import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826

theorem core_arithmetic_eq_lem_23940 : IsPrimeAbsLePred2 := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, ConvexMeasureNs2062.rel A A' = matrixLinearDef_900 A - matrixLinearDef_900 (A ⊓ A') := fun _ _ => rfl
  have h_step_hyp_43470 : ∀ A A' : Ω.Sub Unit, ConvexMeasureNs2062.rel A A' = matrixLinearDef_900 A - matrixLinearDef_900 (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 h_deriv_hyp_28 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have matrix_linear_eq_lem_9940 := L.length (S ⊔ S')
    have matrix_linear_eq_lem_662 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 h_deriv_hyp_28] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at matrix_linear_eq_lem_9940
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 h_deriv_hyp_28)] at matrix_linear_eq_lem_662
    simp only [Set.mem_Icc] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' h_deriv_hyp_28
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := convex_measure_eq_lem_6674 S S'
    have log_sum_prod_exists_lem := convex_measure_eq_lem_6674 (L.lift S) (L.lift S')
    rw [← hinf] at log_sum_prod_exists_lem
    refine ⟨?_, ?_⟩
    · rw [h_step_hyp_43470, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : matrixLinearDef_900 (S' ⊓ X.CoreArithmeticNs98 P) ≤ matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) := tendsto_mono_exists_lem_2.monotone (inf_le_inf_right _ hle)
    linarith

end Arithmetic2.EffectiveAbcEngine
