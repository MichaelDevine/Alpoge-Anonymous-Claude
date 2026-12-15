module

public import Proofs.CoreArithmetic.CoreArithmeticNs3244CardLePred124

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96

open AnalyticZeroFree ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

def coreArithmeticDef_1720 (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def coreArithmeticDef_2400 (β : ℝ) (r h₀ : ℕ) : ℕ := (convexMeasureDef_68 β r + 1) * 2 ^ h₀

def coreArithmeticDef_1258 (β : ℝ) (r h₀ : ℕ) : Fin (coreArithmeticDef_2400 β r h₀) ≃ Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def coreArithmeticDef_484 (η β : ℝ) (r h₀ : ℕ) (t : Fin (coreArithmeticDef_2400 β r h₀)) : ℤ → ℕ :=
  IsCardLePred124 η β r h₀ (coreArithmeticDef_1258 β r h₀ t)

def logDef_48 (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96
