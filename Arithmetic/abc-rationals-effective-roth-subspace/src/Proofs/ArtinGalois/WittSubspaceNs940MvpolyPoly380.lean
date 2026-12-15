import Proofs.LinearRecurrence.WittSubspaceNs940SymbolsMvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open MvPolynomial IntermediateField

abbrev mvpolyPolyDef_380 (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev artinGaloisDef_1536 (s : ℕ) := FractionRing (mvpolyPolyDef_380 s)

abbrev artinGaloisDef_666 (s : ℕ) := AlgebraicClosure (artinGaloisDef_1536 s)

abbrev artinGaloisDef_1112 (s : ℕ) := integralClosure (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)

abbrev artinGaloisDef_462 (s : ℕ) := IntermediateField (artinGaloisDef_1536 s) (artinGaloisDef_666 s)

abbrev artinGaloisDef_46 {s : ℕ} : mvpolyPolyDef_380 s →+* artinGaloisDef_1112 s := algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)

def mvpolyPolyDef_882 {s : ℕ} (K : artinGaloisDef_462 s) (i : Fin s) : K :=
  algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X i))

def PolynomialRingsNs56 (X b : ℕ) {s : ℕ} (y : artinGaloisDef_1112 s) : Prop :=
  ∀ (χ : artinGaloisDef_1112 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (artinGaloisDef_46 (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def ArtinGaloisClosureNs (X b : ℕ) {s : ℕ} {K : artinGaloisDef_462 s} (f : K) : Prop :=
  ∃ y z : artinGaloisDef_1112 s, (y : artinGaloisDef_666 s) ∈ K ∧ (z : artinGaloisDef_666 s) ∈ K ∧ PolynomialRingsNs56 X b y ∧ PolynomialRingsNs56 X b z ∧
    z ≠ 0 ∧ (f : artinGaloisDef_666 s) * z = y

structure ArtinGaloisNs1078 {s : ℕ} (K : artinGaloisDef_462 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (mvpolyPolyDef_882 K j) = if i = j then 1 else 0

def ArtinGaloisNs1078.polynomialRingsDef_408 {s : ℕ} {K : artinGaloisDef_462 s} (𝒟 : ArtinGaloisNs1078 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def MvpolyPolyDerivStruct30 : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (ConvexMeasurePermNs X a P → a ≤ b → ConvexMeasurePermNs X b P) ∧ (ConvexMeasurePermNs X b P → ConvexMeasurePermNs X b (-P)) ∧
    (ConvexMeasurePermNs X a P → ConvexMeasurePermNs X b P' → ConvexMeasurePermNs X (max a b + 1) (P + P')) ∧
    (ConvexMeasurePermNs X a P → ConvexMeasurePermNs X b P' → ConvexMeasurePermNs X (a + b) (P * P')) ∧
    (∀ i, ConvexMeasurePermNs X b P → ConvexMeasurePermNs X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), ConvexMeasurePermNs X a P → (∀ i, ConvexMeasurePermNs X b (Q i)) →
      ConvexMeasurePermNs X (a + a * b) (aeval Q P)

def IsMvpolyPolyLePred26 : Prop :=
  ∀ (s X a b : ℕ) (y y' : artinGaloisDef_1112 s), 2 ≤ X →
    (PolynomialRingsNs56 X a y → a ≤ b → PolynomialRingsNs56 X b y) ∧ (PolynomialRingsNs56 X b y → PolynomialRingsNs56 X b (-y)) ∧
    (PolynomialRingsNs56 X a y → PolynomialRingsNs56 X b y' → PolynomialRingsNs56 X (max a b + 1) (y + y')) ∧
    (PolynomialRingsNs56 X a y → PolynomialRingsNs56 X b y' → PolynomialRingsNs56 X (a + b) (y * y')) ∧
    (∀ P : mvpolyPolyDef_380 s, ConvexMeasurePermNs X b P → PolynomialRingsNs56 X b (artinGaloisDef_46 P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → artinGaloisDef_1112 s), ConvexMeasurePermNs X a P →
      (∀ i, PolynomialRingsNs56 X b (v i)) → PolynomialRingsNs56 X (a + a * b) (aeval v P)) ∧
    ∀ (φ : artinGaloisDef_666 s ≃ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s) (hφ : IsIntegral (mvpolyPolyDef_380 s) (φ y)), PolynomialRingsNs56 X b y →
      PolynomialRingsNs56 X b (⟨φ y, hφ⟩ : artinGaloisDef_1112 s)

def CombinatoricsGraphNs1104 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : artinGaloisDef_1112 s →+* ℂ, ∀ i, χ (artinGaloisDef_46 (MvPolynomial.X i)) = t i

def IsPolyCoeffLePred : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (artinGaloisDef_1112 s)) (y : artinGaloisDef_1112 s), 2 ≤ X → q.Monic →
    (∀ k, PolynomialRingsNs56 X b (q.coeff k)) → q.IsRoot y → PolynomialRingsNs56 X (b + 1) y

def IsPolyProdExistsPred2 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (artinGaloisDef_1112 s)) (χ : artinGaloisDef_1112 s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → artinGaloisDef_1112 s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def WittSubspaceNs704 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (artinGaloisDef_1112 s)) (χ : artinGaloisDef_1112 s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def IsCoeffTotDegLePred : Prop :=
  ∀ (X b s : ℕ) (P : mvpolyPolyDef_380 s), 2 ≤ X → PolynomialRingsNs56 X b (artinGaloisDef_46 P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ ConvexMeasurePermNs X (b + s * b) P

def PolynomialRingsNs774 : Prop := CombinatoricsGraphNs1104 → IsCoeffTotDegLePred

def IsFinrankNatDegExistsPred6 : Prop :=
  ∀ (X b N s : ℕ) (K : artinGaloisDef_462 s) [FiniteDimensional (artinGaloisDef_1536 s) K] (y : artinGaloisDef_1112 s)
    (hy : (y : artinGaloisDef_666 s) ∈ K),
    2 ≤ X → Module.finrank (artinGaloisDef_1536 s) K ≤ N → PolynomialRingsNs56 X b y →
    MatrixLinearNs2674 X ((s + 1) * (N * b + N)) (minpoly (mvpolyPolyDef_380 s) y) ∧
    (minpoly (mvpolyPolyDef_380 s) y).natDegree ≤ N ∧
    (∃ P : mvpolyPolyDef_380 s, algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) P = Algebra.trace (artinGaloisDef_1536 s) K ⟨y, hy⟩ ∧
      PolynomialRingsNs56 X (b + N) (artinGaloisDef_46 P)) ∧
    ∃ (P : mvpolyPolyDef_380 s) (y' : artinGaloisDef_1112 s), (y' : artinGaloisDef_666 s) ∈ K ∧ artinGaloisDef_46 P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      PolynomialRingsNs56 X (2 * (N * b + N)) (artinGaloisDef_46 P) ∧ PolynomialRingsNs56 X (2 * (N * b + N)) y'

def IsPolyDerivNatDegExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : artinGaloisDef_1112 s), 2 ≤ X → s ≤ b → PolynomialRingsNs56 X b Θ → (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b →
    ∃ ν : mvpolyPolyDef_380 s, ν ≠ 0 ∧ ConvexMeasurePermNs X (G b) ν ∧
      (∃ e : Polynomial (mvpolyPolyDef_380 s),
        Polynomial.aeval Θ (minpoly (mvpolyPolyDef_380 s) Θ).derivative * Polynomial.aeval Θ e =
          artinGaloisDef_46 (ν ^ 2)) ∧
      ∀ y : artinGaloisDef_1112 s, (y : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ → PolynomialRingsNs56 X b y →
        ∃ e : Polynomial (mvpolyPolyDef_380 s), MatrixLinearNs2674 X (G b) e ∧ artinGaloisDef_46 ν * y = Polynomial.aeval Θ e

def IsArtinGaloisEqPred860 : Prop :=
  ∀ (s : ℕ) (K : artinGaloisDef_462 s) [FiniteDimensional (artinGaloisDef_1536 s) K], Nonempty (ArtinGaloisNs1078 K)

def CoreArithmeticRingNs : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def ArtinGaloisHouseNs (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : artinGaloisDef_462 s) [FiniteDimensional (artinGaloisDef_1536 s) K] (𝒟 : ArtinGaloisNs1078 K), 2 ≤ X → s ≤ b →
    Module.finrank (artinGaloisDef_1536 s) K ≤ b →
    (∀ f : K, ArtinGaloisClosureNs X b f → ArtinGaloisClosureNs X b f⁻¹ ∧ ∀ i, ArtinGaloisClosureNs X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, ArtinGaloisClosureNs X b (v a)) → ArtinGaloisClosureNs X (G b) (𝒟.polynomialRingsDef_408 v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, ArtinGaloisClosureNs X b (v i)) → ConvexMeasurePermNs X b P → ArtinGaloisClosureNs X (G b) (aeval v P)

def IsDetDerivNatDegExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : artinGaloisDef_1112 s) (𝒟 : ArtinGaloisNs1078 (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯)
    (v : Option (Fin s) → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → PolynomialRingsNs56 X b Θ → (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b →
    (∀ o, ArtinGaloisClosureNs X b (v o)) → 𝒟.polynomialRingsDef_408 (fun i => v (some i)) ≠ 0 →
    𝒟.polynomialRingsDef_408 (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, ConvexMeasurePermNs X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def IsArtinGaloisEqPred1632 : Prop := IsMvpolyPolyLePred26 → IsCoeffTotDegLePred → IsFinrankNatDegExistsPred6

end ExplicitBounds.WittSubspaceNs940
