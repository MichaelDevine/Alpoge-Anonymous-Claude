import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446AbelianHeights78

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446

noncomputable section

def FinrankStruct78 (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + finrankLogDef_8 F t + discrFinrankLogDef F)

def IsFinrankLogLePred10 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], FinrankStruct78 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), IsAbelianHeightsExistsPred120 W N →
        N ≤ MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486 ∨
          affineHeight W.j ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ linear_recurrence_eq_lem_486 * Real.log (6 * N)

def IsFinrankLePred18 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → FinrankStruct126 c κ →
    ∀ (K : Type) [Field K] [NumberField K], FinrankStruct78 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ (linear_recurrence_eq_lem_486 + 2)) ^ (2 * κ)

def IsFinrankLePred66 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], FinrankStruct78 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
        (N : ℝ) ≤ 6 * abelianHeightsDef_78 ^ 2 * (2 * abelianHeightsDef_546 * (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ (linear_recurrence_eq_lem_486 + 2)) ^ (2 * abelianHeightsDef_546)

theorem abelian_heights_eq_lem_618 {A : ℝ} {B : ℕ} (h : FinrankStruct54 A B) (D : ℕ) : FinrankStruct78 D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem abelian_heights_eq_lem_3088 (h : IsFinrankLogLePred10) : IsFinrankLogLePred4 := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (abelian_heights_eq_lem_618 hU _) W N hs

theorem abelian_heights_eq_lem_2908 (h : IsFinrankLePred18) : IsFinrankLePred68 := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N abs_eq_lem_1044 hs
  exact h A B c κ hA hc hκ hIE K (abelian_heights_eq_lem_618 hU _) W N abs_eq_lem_1044 hs

theorem abelian_heights_eq_lem_1200 (h : IsFinrankLePred66) : IsFinrankLePred34 := by
  intro A B hA hU K _ _ W _ N abs_eq_lem_1044 hs
  exact h A B hA K (abelian_heights_eq_lem_618 hU _) W N abs_eq_lem_1044 hs

end

end AbelianHeightsNs446
