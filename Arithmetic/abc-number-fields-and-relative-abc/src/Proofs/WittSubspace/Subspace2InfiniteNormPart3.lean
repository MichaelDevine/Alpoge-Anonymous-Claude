import Mathlib

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def finPlaceIdealNormIdealDef_4 (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def complexAnalyticDef_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)

end Arithmetic2.Roth.Subspace2
