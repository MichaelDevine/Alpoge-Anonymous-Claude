module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.Pair

open ArtinDedekindLSeries.ConvexMeasureNs188

variable {Φ : Type} {r : ℕ}

def absZmodZmodDef_2 {m : ℕ} (v : Node2) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => sumDef_528 (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end ArtinDedekindLSeries.Pair
