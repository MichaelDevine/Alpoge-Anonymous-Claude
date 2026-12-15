import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField CategoryTheory

def Isomorphic {K : AlgClosureLoc10} (A B : SchemesCurvesNs602 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def CoreArithmeticNs2442 (g d n N : ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : Fin (N + 1) → SchemesCurvesNs602 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 (A i) w) → ∃ a b, a ≠ b ∧ Isomorphic (A a) (A b)

def IsComputableExistsPred44 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, CoreArithmeticNs2442 g n n (B n)

def IsComputableExistsPred192 : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, CoreArithmeticNs2442 g d n (B n)

end CoreArithmeticNs2522
