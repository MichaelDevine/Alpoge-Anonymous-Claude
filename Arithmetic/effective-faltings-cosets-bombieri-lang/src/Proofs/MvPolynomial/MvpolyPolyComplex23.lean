module
public import Proofs.MvPolynomial.MvpolyPolyRingHom54

@[expose] public section

open Polynomial

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_13261 : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → polyCoeffDef_39 g ≤ auxDef_5010 f.natDegree (polyCoeffDef_39 f)

def polyComplexDef_23 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def polyDef_121 : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → polyCoeffDef_39 f ≤ h → polyCoeffDef_39 g ≤ h →
    (f.resultant g m n).natAbs ≤ auxDef_822 m n h

def mvpolyPolyDef_15 : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    polyCoeffDef_39 (aux_sym_2441 n D f) = mvpolyCoeffDef_19 f ∧ (aux_sym_2441 n D f).natDegree ≤ (D + 1) ^ n ∧ (aux_sym_2441 n D f = 0 → f = 0)

def mvpolyDef_107 : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    mvpolyCoeffDef_19 g ≤ auxDef_5010 ((D + 1) ^ n) (mvpolyCoeffDef_19 f)

def AuxNs6358 : Prop :=
  Computable₂ auxDef_521 ∧ Computable₂ auxDef_5010 ∧ Computable fun a : ℕ × ℕ × ℕ => auxDef_822 a.1 a.2.1 a.2.2

end aux_sym_5167.aux_sym_10678.AuxNs3439
