module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs324
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section

namespace Corollaries

namespace AbelianHeightsNs166

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement AbelianHeightsNs338 Arithmetic2.V.EffectiveForm

def abelianHeightsDef_92 (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def abelianHeightsDef_60 (E m : ℕ) : ℕ := E * abelianHeightsDef_92 E m ^ (E + 1)

def IsMvpolyPolyAbsExistsPred18 {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), PolynomialRingsNs1488 E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def IsAbelianHeightsLtPred44 {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def coreArithmeticDef_2198 (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def abelianHeightsDef_310 {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def absDef_182 {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (absDef_182 d y w) / absDef_182 d y w

def abelianHeightsDef_780 (a : ℕ) : ℕ := a * a + a

def abelianHeightsDef_28 (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def PrimeSpectrumStruct8 (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (MatrixLinearNs1282 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → core_arithmetic_eq_lem_1110 MatrixLinearNs1282 ≤ κ * V →
      IsSumExistsPred108 (primeSpectrumDef_56 (n := n) MatrixLinearNs1282 V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def IsAbelianHeightsEqPred380 : Prop := ∀ G : ℕ → ℕ, PrimeSpectrumStruct8 G → PrimeSpectrumStruct30

def IsAbelianHeightsEqPred1104 : Prop :=
  ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 4 G G' → IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G) → PolynomialRingsNs10.CoreArithmeticNs134 G → Field.ArtinGaloisMainNs4 →
    Field.PolynomialRingsNs2248 → Field.PolynomialRingsStruct82 → PrimeSpectrumStruct8 G'

def CardNcardStruct2 : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (IsMvpolyPolyAbsExistsPred18 E y).Finite ∧ (IsMvpolyPolyAbsExistsPred18 E y).ncard ≤ abelianHeightsDef_60 E (Fintype.card σ)

def SumStruct156 : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ IsSumExistsPred108 T (abelianHeightsDef_60 E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ IsMvpolyPolyAbsExistsPred18 E (IsAbelianHeightsLtPred44 p j)) → ∑ i, c i * p j i ≠ 0

def IsAbelianHeightsEqPred728 : Prop := CardNcardStruct2 → SumStruct156

def FinrankNcardAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | logHeightDef_6 t ≤ H}.Finite ∧
      (({t : Fin n → F | logHeightDef_6 t ≤ H}.ncard : ℕ) : ℝ) ≤ coreArithmeticDef_2198 n (finrank ℚ F) H

def MatrixDetSumStruct22 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => abelianHeightsDef_310 d (α l) (u i)).det ≠ 0

def MvpolyPolySumStruct12 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, Bounded2 (abelianHeightsDef_780 (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          abelianHeightsDef_310 d α y = y * aeval (absDef_182 d y) P

def PrimeSpectrumLogHeightFinrankStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (MatrixLinearNs1282 : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, AbelianHeightsNs324 MatrixLinearNs1282 (y l)) →
      IsPrimeSpectrumIdealNormIdealExistsPred18 y ≤ core_arithmetic_eq_lem_1110 MatrixLinearNs1282 + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def MvpolyPolyLogHeightStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, Bounded2 b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        logHeightDef_6 t ≤ abelianHeightsDef_28 n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end AbelianHeightsNs166

end Corollaries
