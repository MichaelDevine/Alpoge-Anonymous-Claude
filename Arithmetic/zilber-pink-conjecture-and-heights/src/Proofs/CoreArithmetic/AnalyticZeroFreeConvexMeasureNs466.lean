module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

structure ConvexMeasureNs466 (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  prop_fld_982 : ∀ x, e x ≤ 1 / 2
  IsSumZmodLePred8 : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def expDef_44 (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def coreArithmeticDef_400 (η h : ℝ) : ℕ := ⌈η / h⌉₊

def sumDef_574 (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(coreArithmeticDef_400 η h : ℤ)) (coreArithmeticDef_400 η h), expDef_44 e h r

def sumDef_582 (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, expDef_44 e h (t - j)) / sumDef_574 e η h

def IsLogLtPred2 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then sumDef_582 e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def coreArithmeticDef_1768 (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end AnalyticZeroFree
