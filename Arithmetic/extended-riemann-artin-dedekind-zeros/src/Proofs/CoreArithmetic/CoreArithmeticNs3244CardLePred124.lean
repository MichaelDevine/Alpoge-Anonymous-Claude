module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

def IsCardLePred124 (η β : ℝ) (r h₀ : ℕ) (x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (x.1 : ℕ) ν k).card

def CoreArithmeticStruct448 (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * convexMeasureDef_68 β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (CoreArithmeticStruct448 β r h₀) := by
  unfold CoreArithmeticStruct448; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (CoreArithmeticStruct448 β r h₀) := by
  unfold CoreArithmeticStruct448; infer_instance

abbrev CoreArithmeticStruct498 (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × CoreArithmeticStruct448 β r h₀

def coreArithmeticDef_1922 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : CoreArithmeticStruct498 Φ β r h₀) : ℤ → ℕ :=
  IsCardLePred124 η β r h₀ α.2.1

def logDef_8 (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def coreArithmeticDef_1580 {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : CoreArithmeticStruct448 β r h₀) :
    CoreArithmeticStruct498 Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
