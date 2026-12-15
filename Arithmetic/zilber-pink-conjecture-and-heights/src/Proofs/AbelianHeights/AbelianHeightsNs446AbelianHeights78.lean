import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446

noncomputable section

def abelianHeightsDef_78 : ℝ := 10 ^ 1800

def abelianHeightsDef_546 : ℝ := 180

def IsAbelianHeightsEqPred36 : Prop := FinrankStruct126 abelianHeightsDef_78 abelianHeightsDef_546

def IsFinrankLePred34 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
        (N : ℝ) ≤ 6 * abelianHeightsDef_78 ^ 2 * (2 * abelianHeightsDef_546 * (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ (linear_recurrence_eq_lem_486 + 2)) ^ (2 * abelianHeightsDef_546)

theorem abelian_heights_eq_lem_836 (hA : IsFinrankLePred68) (hIE : IsAbelianHeightsEqPred36) : IsFinrankLePred34 := by
  intro A B hA1 hU K _ _ W _ N abs_eq_lem_1044 hs
  exact hA A B abelianHeightsDef_78 abelianHeightsDef_546 hA1 hU (by unfold abelianHeightsDef_78; exact one_le_pow₀ (by norm_num)) (by unfold abelianHeightsDef_546; norm_num) hIE K W N abs_eq_lem_1044 hs

end

end AbelianHeightsNs446
