module
public import Proofs.Polynomial.PolyCoeff2
public import Proofs.Polynomial.PolyCoeff6
public import Proofs.Polynomial.PolyComplexNorm4
public import Proofs.Polynomial.Poly8
public import Mathlib.Computability.Partrec

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

def polyCoeffDef_35 (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(polyFinsetCardDef_6 f k X : ℝ) - polySumDef_29 f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - auxDef_898 f.natDegree (A f.natDegree) / 2)

def auxDef_4717 (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def auxDef_11879 (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  auxDef_11166 auxDef_11682 auxDef_12077 r H k (auxDef_4717 T r)

def AuxNs1122 : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => auxDef_12077 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def computableDef_103 : Prop := Computable fun x : ℕ × ℕ × ℕ => auxDef_11682 x.1 x.2.1 x.2.2

def AuxNs4278 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => auxDef_11879 T x.1 x.2.1 x.2.2

def AuxNs5950 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (auxDef_6347 T) ∧ Computable (auxDef_4717 T)

end aux_sym_5167.AuxNs6011.AuxNs3439
