module

public import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExists

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062

def CoreArithmeticNs918 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : ArtinGaloisJoinNs α),
  x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ absPrimeAbsDef x * (4 + absPrimeAbsDef x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      convexMeasureDef_34 (A.red P (x.eval f)) (x.eval V) ≤ IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + absPrimeAbsDef x * η

theorem core_arithmetic_prop_of_matrix_lem_116 (r2 : ArtinGaloisNs2232) (log_sum_prod_exists_lem : CoreArithmeticNs180) : CoreArithmeticNs918 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := log_sum_prod_exists_lem A d α f D η x hx hη
  exact ⟨B, hB, fun P h_le_hyp_15198 V => (r2 A d P α f V x (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P h_le_hyp_15198))⟩

end Arithmetic2.E.CoreArithmeticNs908
