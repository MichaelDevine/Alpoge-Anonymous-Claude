module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

abbrev AbelianHeightsNs136 : Type := ℕ → ℤ → ℝ≥0

namespace AbelianHeightsNs136

def convex_measure_eq_lem_2594 (P : AbelianHeightsNs136) (h η : ℝ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if 0 < μ then P j (⌈Real.log (μ / h) / η⌉ - 1) else 0

def ConvexMeasureSitesNs2 (P : AbelianHeightsNs136) (m : ℕ) (k₀ k₁ : ℤ) : Prop :=
  (∀ k, Antitone fun j => P j k) ∧ (∀ j k, P j k ≤ 1) ∧ (∀ j k, m ≤ j → P j k = 0) ∧
    ∀ j k, P j k ≠ 0 → k₀ ≤ k ∧ k < k₁

def wt (P : AbelianHeightsNs136) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
    (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))

def IsCoreArithmeticLtPred22 (f : ℤ → ℕ) : AbelianHeightsNs136 := fun j k => if j < f k then 1 else 0

open Classical in
def artinGaloisDef_40 (P : AbelianHeightsNs136) (m : ℕ) (θ : ℝ≥0) (k : ℤ) : ℕ :=
  ((Finset.range m).filter fun j => θ < P j k).card

def CoreArithmeticNs908 (P : AbelianHeightsNs136) (ν : ℝ) : Prop :=
  ∀ j k, 0 < P (j + 1) k → 1 / ν ≤ (P j k : ℝ) - P (j + 1) k

end AbelianHeightsNs136

end ArtinDedekindLSeries
