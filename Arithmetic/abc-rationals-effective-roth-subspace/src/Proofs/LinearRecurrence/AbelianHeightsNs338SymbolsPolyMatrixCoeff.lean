import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def polyMatrixCoeffDef_2 (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def derivDef_54 (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def coeffAbsDef_4 (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (polyMatrixCoeffDef_2 n (derivDef_54 n g)) (hasseDeriv k g)).charpoly

def coeffAbsDef : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ coeffAbsDef n (derivDef_54 n g) ++
      (List.range (n + 1)).flatMap fun k => coeffAbsDef n (coeffAbsDef_4 n k g)

def sumDef_18 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def linearRecurrenceDef_122 {d : ℕ} (t : Fin d → R) : List R :=
  coeffAbsDef d (sumDef_18 t) ++ coeffAbsDef d ((-1) ^ d * (sumDef_18 t).comp (1 - X))
end Symbols

def PolynomialRingsNs2050 : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), linearRecurrenceDef_122 (φ ∘ t) = (linearRecurrenceDef_122 t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, WittSubspaceNs940.ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def CombinatoricsGraphNs658 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def coeffDef_40 {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def ProdStruct6 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (polyMatrixCoeffDef_2 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def CoeffNatDegProdStruct : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ coeffAbsDef n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def PrimeCoeffNatDegStruct : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ coeffAbsDef n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_40 s) ≤ 1) →
    w (coeffDef_40 x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ coeffAbsDef n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (coeffDef_40 s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (coeffDef_40 x - ρ * e) < 1

def CoeffNatDegStruct4 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ coeffAbsDef n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_40 s) ≤ 1) → w (coeffDef_40 x) ≤ 1

def LinearRecurrenceNs122 : Prop := PolyDerivStruct → ProdStruct6 → CoeffNatDegProdStruct
def IsLinearRecurrenceEqPred182 : Prop := ProdStruct6 → CoeffNatDegProdStruct → CombinatoricsGraphNs658 → PrimeCoeffNatDegStruct ∧
    CoeffNatDegStruct4

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
