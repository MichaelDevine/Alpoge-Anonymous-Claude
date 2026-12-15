module
public import Proofs.AbelianHeights.CorollariesCardZmod

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

section WittMvpolyPolyStruct18

variable {A : Type} [CommRing A]

def IsAbelianHeightsEqZeroPred10 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def abelianHeightsDef_640 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def IsDerivEqZeroPred4 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * abelianHeightsDef_640 W P = PowerSeries.derivative P.1

def IsAbelianHeightsExistsPred234 (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end WittMvpolyPolyStruct18

def AbelianHeightsStruct24 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, IsAbelianHeightsEqZeroPred10 W (t, w)

def AbelianHeightsStruct56 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), IsAbelianHeightsEqZeroPred10 W P →
    IsAbelianHeightsEqZeroPred10 W Q → ∃ S, IsAbelianHeightsEqZeroPred10 W S ∧ IsAbelianHeightsExistsPred234 W P Q S

def AbelianHeightsStruct136 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    IsAbelianHeightsEqZeroPred10 W P → IsAbelianHeightsEqZeroPred10 W Q → IsAbelianHeightsEqZeroPred10 W S → IsAbelianHeightsExistsPred234 W P Q S →
    IsDerivEqZeroPred4 W P φ → IsDerivEqZeroPred4 W Q ψ → IsDerivEqZeroPred4 W S (-φ - ψ)

def CoeffStruct14 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, IsAbelianHeightsEqZeroPred10 W P → ∃! φ, IsDerivEqZeroPred4 W P φ) ∧
    ∀ P Q φ ψ, IsAbelianHeightsEqZeroPred10 W P → IsAbelianHeightsEqZeroPred10 W Q → IsDerivEqZeroPred4 W P φ → IsDerivEqZeroPred4 W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def PolynomialRingsRepresentsNs {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def InjStruct56 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, IsAbelianHeightsEqZeroPred10 W P → (∃! Q, PolynomialRingsRepresentsNs W ι P Q) ∧
      ∀ x y h, PolynomialRingsRepresentsNs W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def InjStruct54 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', IsAbelianHeightsEqZeroPred10 W P → IsAbelianHeightsEqZeroPred10 W Q →
      IsAbelianHeightsEqZeroPred10 W S → IsAbelianHeightsExistsPred234 W P Q S → PolynomialRingsRepresentsNs W ι P P' → PolynomialRingsRepresentsNs W ι Q Q' →
      PolynomialRingsRepresentsNs W ι S S' → P' + Q' + S' = 0

def IsPolyPropPred10 {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def PolyNatDegStruct6 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      IsPolyPropPred10 ξ Q (N 0) (D 0) → IsPolyPropPred10 ξ R (N 1) (D 1) → IsPolyPropPred10 ξ (Q + R) (N 2) (D 2) →
      IsPolyPropPred10 ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def PolyCoprimeNatDegStruct2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def primeZmodDef_34 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def IsPolyPrimeZmodExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        IsPolyPropPred10 x (primeZmodDef_34 W φ i j l (.some x y h)) N D

def IsPrimeCardZmodEqZeroPred : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // primeZmodDef_34 (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * cardZmodDef W p

def IsPrimeZmodLePred10 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → cardZmodDef W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((primeZmodDef_34 (W.map (Int.castRingHom (ZMod p))) φ p (-cardZmodDef W p) 1
          (.some x y h)).xRep 0)

def IsAbelianHeightsEqPred294 : Prop :=
  PolyNatDegStruct6 → PolyCoprimeNatDegStruct2 → IsPolyPrimeZmodExistsPred → IsPrimeCardZmodEqZeroPred → IsPrimeZmodLePred10

def IsPrimeZmodEqZeroPred2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (cardZmodDef W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      primeZmodDef_34 (W.map (Int.castRingHom (ZMod p))) φ p (-cardZmodDef W p) 0 P = 0

def IsAbelianHeightsEqPred538 : Prop := IsPrimeZmodLePred10 → IsPrimeZmodEqZeroPred2 → IsPrimeLePred22

def IsAbelianHeightsEqPred682 (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  IsAbelianHeightsEqZeroPred10 W P ∧ IsDerivEqZeroPred4 (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def IsPrimeCoeffDvdPred2 (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then cardZmodDef W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then abelianHeightsDef_278 W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def IsPrimeCoeffDvdPred : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → IsAbelianHeightsEqPred682 W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def IsAbelianHeightsEqPred136 : Prop := AbelianHeightsStruct24 → IsPrimeCoeffDvdPred

def IsAbelianHeightsEqPred870 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), IsAbelianHeightsEqPred682 W P φ → IsPrimeCoeffDvdPred2 W φ

def IsAbelianHeightsEqPred744 : Prop :=
  AbelianHeightsStruct56 → AbelianHeightsStruct136 → InjStruct56 → InjStruct54 → IsPrimeZmodLePred10 → IsPrimeZmodEqZeroPred2 →
    IsPrimeCoeffDvdPred → IsAbelianHeightsEqPred870

def IsAbelianHeightsExistsPred82 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → IsPrimeCoeffDvdPred2 W φ →
    ∃ P, IsAbelianHeightsEqPred682 W P φ

def IsAbelianHeightsEqPred836 : Prop := AbelianHeightsStruct24 → CoeffStruct14 → IsAbelianHeightsEqPred870 → IsAbelianHeightsExistsPred82

def IsAbelianHeightsEqPred1074 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), IsPrimeEqZeroPred6 W a →
    IsPrimeCoeffDvdPred2 W (PowerSeries.mk fun n => (a n : ℚ) / n)

def IsHasSumCoeffEventuallyPred : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, IsAbelianHeightsEqZeroPred10 W P ∧ IsDerivEqZeroPred4 W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (derivDef_30 W L (g q))

def IsAbelianHeightsEqPred1154 : Prop :=
  IsAbelianHeightsExistsPred82 → IsAbelianHeightsEqPred1074 → IsHasSumCoeffEventuallyPred → CoeffStruct14 → AbelianHeightsStruct24 →
    LinearRecurrenceNs114 → IsHasSumEventuallyPred2

end Corollaries
