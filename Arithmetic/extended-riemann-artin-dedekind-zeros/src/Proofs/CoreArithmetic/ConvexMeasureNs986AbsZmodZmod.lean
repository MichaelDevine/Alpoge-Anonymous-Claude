module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986

variable {σ : Type}

def IsAbsZmodZmodEqPred4 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def IsAbsZmodZmodEqPred2 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
