module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3406

def IsCoreArithmeticIffPred82 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def convexMeasureDef_308 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0

def convexMeasureDef_146 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def matrixLinearDef_20 (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (convexMeasureDef_308 γ e om i + convexMeasureDef_146 e om i) / 2

def card_exists_lem_2 (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (matrixLinearDef_20 γ e)^[N] 0

end AnalyticZeroFree.CoreArithmeticNs3406
