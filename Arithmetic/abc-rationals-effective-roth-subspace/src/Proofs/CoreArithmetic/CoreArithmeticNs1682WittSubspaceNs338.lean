import Proofs.ArtinGalois.CoreArithmeticNs1682GaloisStruct14
import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1682

abbrev WittSubspaceNs338 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def WittSubspaceNs338.combinatoricsGraphDef_18 (f : WittSubspaceNs338 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def WittSubspaceNs338.shift (f : WittSubspaceNs338 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def WittSubspaceNs338.sumDef_100 (l c W : ℕ) (f : WittSubspaceNs338 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.combinatoricsGraphDef_18 = 0 then 0 else min (l + c + ∑ i, (f.combinatoricsGraphDef_18 i).natAbs) W)
  else W

abbrev coreArithmeticDef_836 (γ Φ B : Type) (s A : ℕ) :=
  WittSubspaceNs940.WittSubspaceNs1032 γ (Fin s ⊕ WittSubspaceNs338 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (WittSubspaceNs338 B s A)

end ExplicitBounds.CoreArithmeticNs1682

end
