import Proofs.NumberField.NumberFieldMatrixDet15

namespace AuxNs4304

open SchemeGaloisNs NumberField CategoryTheory

def AuxNs6453 {K : AuxStruct297} (A B : AuxNs4256 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : AuxStruct92 A →+ AuxStruct92 B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def AuxNs4185 (g d n N : ℕ) : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : Fin (N + 1) → AuxNs4256 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 (A i) w) → ∃ a b, a ≠ b ∧ AuxNs6453 (A a) (A b)

def computableDef_37 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, AuxNs4185 g n n (B n)

def computableDef_163 : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, AuxNs4185 g d n (B n)

end AuxNs4304
