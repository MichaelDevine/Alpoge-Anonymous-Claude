module
public import Proofs.ArtinGalois.CoreArithmeticNs3564ZmodEqPred26

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

open AbcStatement Real Module Matrix Complex
open scoped Classical

def FinrankMatrixPrimeStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W), 5 ≤ p → IsInjZmodEqZeroPred W p e → ¬ IsMatrixZmodExistsPred4 W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ IsMatrixZmodExistsPred A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, schemesCurvesDef_452 W σ (e a) = e (a ᵥ* g)

def ArtinGaloisNs2160 : Prop := IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → FinrankMatrixPrimeStruct2

def FinrankMatrixPrimeStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    IsAbelianHeightsExistsPred52 W → 5 ≤ p → ¬ IsMatrixZmodExistsPred4 W p →
      ∃ (L : IntermediateField ℚ Algebraic2) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (jInv W) ∧ ArtinGaloisNs2306 Λ ∧ IsArtinGaloisExistsPred470 Λ ∧ IsMatrixZmodExistsPred A ∧
        IsMatrixZmodPropPred4 L j Λ A

def IsAbelianHeightsEqPred936 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → PrimeProdZmodStruct → FinrankMatrixPrimeStruct2 → FinrankMatrixPrimeStruct4

def MatrixLinearNs2258 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    IsAbelianHeightsExistsPred46 W p → ¬ IsMatrixZmodExistsPred4 W p

def AbelianHeightsNs500 : Prop := FinrankMatrixPrimeStruct4 → IsFinrankMatrixPrimeLePred2 → MatrixLinearNs2258 → IsZmodEqPred26

def AbelianHeightsStruct8 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def AbelianHeightsNs540 : Prop :=
  ∀ Λ : PeriodPair, ArtinGaloisNs2306 Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def IsExpNormAbsNeZeroPred : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def IsNormEqZeroPred : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def IsAbelianHeightsEqPred354 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → IsNormNeZeroPred2 → AbelianHeightsNs540 → IsExpNormAbsNeZeroPred → IsNormEqZeroPred

def IsMvpolyPolyFinrankExistsPred42 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → ArtinGaloisNs2306 Λ →
    IsMatrixZmodPropPred4 L j Λ A → l = tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∨
          val i = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a)) →
        ((γ : Algebraic2) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : Algebraic2) : ℂ)‖

def IsAbelianHeightsEqPred356 : Prop :=
  IsSurjIffPred2 → IsNormNeZeroPred2 → IsExpNormAbsNeZeroPred → AbelianHeightsStruct8 → IsNormEqZeroPred →
    IsMvpolyPolyFinrankExistsPred42

def IsFinrankPrimeZmodNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), ArtinGaloisNs2306 Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    IsMatrixZmodPropPred4 L j Λ (IsMatrixAbsZmodExistsPred2 fun i => (ν i : ZMod p)) →
    tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def IsAbelianHeightsEqPred1182 : Prop := IsExpNormAbsNeZeroPred → IsMvpolyPolyFinrankExistsPred42 → IsFinrankPrimeZmodNeZeroPred

def TensorLiouvilleNs20 : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def sumZmodDef_8 {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2)

def IsMatrixPrimeNcardExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    ArtinGaloisNs2306 Λ → IsMatrixZmodExistsPred A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = IsMatrixAbsZmodExistsPred2 (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => sumZmodDef_8 Λ (S i m)

def IsAbelianHeightsEqPred60 : Prop := TensorLiouvilleNs20 → AbelianHeightsNs540 → IsMatrixPrimeNcardExistsPred2

def AbelianHeightsNs464 : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def IsMatrixPrimeAbsLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → ArtinGaloisNs2306 Λ → IsMatrixZmodPropPred4 L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • fun m => sumZmodDef_8 Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • fun m => sumZmodDef_8 Λ (S i m)) ![1, (a : ℕ)] k‖

def IsAbelianHeightsEqPred674 : Prop := AbelianHeightsNs464 → IsMvpolyPolyFinrankExistsPred42 → IsMatrixPrimeAbsLePred

def AbelianHeightsNs434 : Prop :=
  AbelianHeightsNs540 → IsNormNeZeroPred2 → IsMvpolyPolyFinrankExistsPred42 → IsFinrankPrimeZmodNeZeroPred → IsMatrixPrimeNcardExistsPred2 → IsMatrixPrimeAbsLePred →
    IsMatrixPrimeNormLePred2 → IsPrimeSuppAbsExistsPred → IsFinrankMatrixPrimeLePred2

def CombinatoricsGraphNs1050 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def IsMatrixLinearLePred108 : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def IsAnalyticExpNormExistsPred : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → ArtinGaloisNs2306 Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + polynomialRingsDef_88 Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + polynomialRingsDef_88 Λ a))

def AbelianHeightsNs336 : Prop := AbelianHeightsNs540 → IsAnalyticExpNormExistsPred

def CombinatoricsGraphNs680 : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def CoreArithmeticNs1338 : Prop := CombinatoricsGraphNs1050 → IsMatrixLinearLePred108 → IsAnalyticExpNormExistsPred → CombinatoricsGraphNs680 → IsMatrixPrimeNormLePred2

end Corollaries.CoreArithmeticNs3564
