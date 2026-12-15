module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open ArtinDedekindLSeries.CoreArithmeticNs2200

variable {σ : Type}

def coreArithmeticDef_1222 (P : σ → AbelianHeightsNs136) : σ ⊕ σ → AbelianHeightsNs136 :=
  Sum.elim (convexMeasureDef_692 2 (convexMeasureDef_368 (1 / 2) P)) (convexMeasureDef_692 2 (convexMeasureDef_176 (1 / 2) P))

def coreArithmeticDef_1118 (h₀ : ℕ) (P : σ → AbelianHeightsNs136) : σ × Fin (2 ^ h₀) → AbelianHeightsNs136 := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def IsCoreArithmeticLePred38 (h₀ : ℕ) (P : σ → AbelianHeightsNs136) : σ × Fin (2 ^ h₀) → AbelianHeightsNs136 := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80
