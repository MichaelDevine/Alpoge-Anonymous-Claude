module
public import Proofs.Weierstrass.MeasureIntegralWeierstrass2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve

section auxDef_6098

variable {A : Type} [CommRing A]

def weierstrassPowerSeriesDef_6 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def weierstrassPowerSeriesDef_11 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def weierstrassPowerSeriesDef_4 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * weierstrassPowerSeriesDef_11 W P = PowerSeries.derivative P.1

def weierstrassPowerSeriesDef_9 (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end auxDef_6098

def weierstrassPowerSeriesDef : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, weierstrassPowerSeriesDef_6 W (t, w)

def weierstrassPowerSeriesDef_3 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), weierstrassPowerSeriesDef_6 W P →
    weierstrassPowerSeriesDef_6 W Q → ∃ S, weierstrassPowerSeriesDef_6 W S ∧ weierstrassPowerSeriesDef_9 W P Q S

def weierstrassPowerSeriesDef_7 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    weierstrassPowerSeriesDef_6 W P → weierstrassPowerSeriesDef_6 W Q → weierstrassPowerSeriesDef_6 W S → weierstrassPowerSeriesDef_9 W P Q S →
    weierstrassPowerSeriesDef_4 W P φ → weierstrassPowerSeriesDef_4 W Q ψ → weierstrassPowerSeriesDef_4 W S (-φ - ψ)

def weierstrassCoeffDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, weierstrassPowerSeriesDef_6 W P → ∃! φ, weierstrassPowerSeriesDef_4 W P φ) ∧
    ∀ P Q φ ψ, weierstrassPowerSeriesDef_6 W P → weierstrassPowerSeriesDef_6 W Q → weierstrassPowerSeriesDef_4 W P φ → weierstrassPowerSeriesDef_4 W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def AuxNs352 {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def weierstrassPowerSeriesAlgHomDef_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, weierstrassPowerSeriesDef_6 W P → (∃! Q, AuxNs352 W ι P Q) ∧
      ∀ x y h, AuxNs352 W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def weierstrassPowerSeriesAlgHomDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', weierstrassPowerSeriesDef_6 W P → weierstrassPowerSeriesDef_6 W Q →
      weierstrassPowerSeriesDef_6 W S → weierstrassPowerSeriesDef_9 W P Q S → AuxNs352 W ι P P' → AuxNs352 W ι Q Q' →
      AuxNs352 W ι S S' → P' + Q' + S' = 0

def weierstrassPolyAevalDef {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def weierstrassPolyDef_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      weierstrassPolyAevalDef ξ Q (N 0) (D 0) → weierstrassPolyAevalDef ξ R (N 1) (D 1) → weierstrassPolyAevalDef ξ (Q + R) (N 2) (D 2) →
      weierstrassPolyAevalDef ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def polyAevalDef_22 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def weierstrassAlgHomZmodDef_9 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def weierstrassPolyAlgHomDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        weierstrassPolyAevalDef x (weierstrassAlgHomZmodDef_9 W φ i j l (.some x y h)) N D

def weierstrassAlgHomZmodDef_7 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // weierstrassAlgHomZmodDef_9 (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * aux_sym_1277 W p

def weierstrassAlgHomZmodDef_11 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → aux_sym_1277 W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((weierstrassAlgHomZmodDef_9 (W.map (Int.castRingHom (ZMod p))) φ p (-aux_sym_1277 W p) 1
          (.some x y h)).xRep 0)

def auxDef_3642 : Prop :=
  weierstrassPolyDef_2 → polyAevalDef_22 → weierstrassPolyAlgHomDef → weierstrassAlgHomZmodDef_7 → weierstrassAlgHomZmodDef_11

def weierstrassAlgHomZmodDef_10 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (aux_sym_1277 W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      weierstrassAlgHomZmodDef_9 (W.map (Int.castRingHom (ZMod p))) φ p (-aux_sym_1277 W p) 0 P = 0

def auxDef_6234 : Prop := weierstrassAlgHomZmodDef_11 → weierstrassAlgHomZmodDef_10 → weierstrassPrimeDef_13

def weierstrassPowerSeriesDef_8 (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  weierstrassPowerSeriesDef_6 W P ∧ weierstrassPowerSeriesDef_4 (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def weierstrassPowerSeriesPrimeDef_2 (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then aux_sym_1277 W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then aux_sym_3242 W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def weierstrassPowerSeriesPrimeDef : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → weierstrassPowerSeriesDef_8 W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def auxDef_1726 : Prop := weierstrassPowerSeriesDef → weierstrassPowerSeriesPrimeDef

def weierstrassPowerSeriesDef_10 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), weierstrassPowerSeriesDef_8 W P φ → weierstrassPowerSeriesPrimeDef_2 W φ

def auxDef_8832 : Prop :=
  weierstrassPowerSeriesDef_3 → weierstrassPowerSeriesDef_7 → weierstrassPowerSeriesAlgHomDef_2 → weierstrassPowerSeriesAlgHomDef → weierstrassAlgHomZmodDef_11 → weierstrassAlgHomZmodDef_10 →
    weierstrassPowerSeriesPrimeDef → weierstrassPowerSeriesDef_10

def weierstrassPowerSeriesDef_5 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → weierstrassPowerSeriesPrimeDef_2 W φ →
    ∃ P, weierstrassPowerSeriesDef_8 W P φ

def auxDef_10186 : Prop := weierstrassPowerSeriesDef → weierstrassCoeffDef → weierstrassPowerSeriesDef_10 → weierstrassPowerSeriesDef_5

def weierstrassPowerSeriesDef_12 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), weierstrassPrimeDef_23 W a →
    weierstrassPowerSeriesPrimeDef_2 W (PowerSeries.mk fun n => (a n : ℚ) / n)

def weierstrassPowerSeriesComplexDef : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, weierstrassPowerSeriesDef_6 W P ∧ weierstrassPowerSeriesDef_4 W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (weierstrassComplexDef_5 W L (g q))

def auxDef_13758 : Prop :=
  weierstrassPowerSeriesDef_5 → weierstrassPowerSeriesDef_12 → weierstrassPowerSeriesComplexDef → weierstrassCoeffDef → weierstrassPowerSeriesDef →
    AuxNs4869 → weierstrassComplexEventuallyDef_2

end AuxNs3019
