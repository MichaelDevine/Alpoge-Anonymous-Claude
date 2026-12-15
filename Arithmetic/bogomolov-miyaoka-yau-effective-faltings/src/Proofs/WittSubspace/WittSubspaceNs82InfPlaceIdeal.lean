import Proofs.WittSubspace.WittSubspaceNs82WittSubspace454

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

def InfPlaceIdealNormIdealStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def InfPlaceIdealNormIdealStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F

def InfPlaceFinrankLogStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ AbcStatement.ht ((x : F) / y) + discrLogAbsDef_6 F) →
  ∀ w : InfinitePlace F, AbcStatement.ht ((x : F) / y) - finrank ℚ F * discrLogAbsDef_6 F ≤ Real.log (max (w (x : F)) (w (y : F)))

def CombinatoricsGraphNs912 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ coeffSumDef_4 G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def PolynomialRingsNs1438 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (wittSubspaceDef_454 j G).IsHomogeneous q) ∧
  (∀ x y : R, coeffSumDef_4 (wittSubspaceDef_454 j G) (x + j * y) y = coeffSumDef_4 G x y) ∧
  coeffSumDef_4 (wittSubspaceDef_454 j G) 0 1 = coeffSumDef_4 G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (wittSubspaceDef_454 j G) = wittSubspaceDef_454 (f j) (map f G)) ∧
  wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j G) = G

def MvpolyPolyStruct60 : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (wittSubspaceDef_454 j G)

def MvpolyPolyLogStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) →
    ∀ i, logHeightFinrankDef_2 ((wittSubspaceDef_454 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def PolynomialRingsNs1514 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (polyMvpolyPolyDef_2 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polyMvpolyPolyDef_2 (map f G) = (polyMvpolyPolyDef_2 G).map f

def MvpolyPolySeparableStruct : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → coeffSumDef_4 G 0 1 ≠ 0 →
    (polyMvpolyPolyDef_2 G).natDegree = q ∧ (polyMvpolyPolyDef_2 G).Separable

def PolyDerivSeparableStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, logHeightFinrankDef_2 (f.coeff i) ≤ B') →
    ∃ (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_hyp_61374 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C h_step_hyp_61374 ∧
      logHeightFinrankDef_2 h_step_hyp_61374 ≤ 8 * q ^ 2 * (B' + 1)

def FinrankLogAbsStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 α ≤ (logHeightFinrankDef_2 y - logNorm y / finrank ℚ F) / r + finrank ℚ F * discrLogAbsDef_6 F

def PolynomialRingsNs380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → coeffSumDef_4 G x y ≠ 0 →
    idealNormIdealLogDef_2 (Ideal.span {coeffSumDef_4 G x y}) ≤
      finrank ℚ F * IsPrimeSpectrumIdealNormIdealLtPred10 q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def AbelianHeightsNs418 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    IsPrimeSpectrumIdealNormIdealLtPred10 q G a₁ μ = IsPrimeSpectrumIdealNormIdealLtPred10 q G a b

def MvpolyPolyStruct32 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), IsPrimeSpectrumIdealNormIdealLtPred10 q (wittSubspaceDef_454 (j : 𝓞 F) G) (x + j * y) y = IsPrimeSpectrumIdealNormIdealLtPred10 q G x y

def PolynomialRingsNs354 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) →
    logHeightFinrankDef_2 (coeffSumDef_4 G x y) ≤ B + Real.log (q + 1) + q * max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y)

def WittSubspaceNs280 : Prop := InfPlaceIdealNormIdealStruct22 → InfPlaceIdealNormIdealStruct14
def IsWittSubspaceEqPred302 : Prop := InfPlaceIdealNormIdealStruct2 → InfPlaceIdealNormIdealStruct14 → InfPlaceIdealNormIdealStruct8
def WittSubspaceNs220 : Prop := InfPlaceIdealNormIdealStruct14 → InfPlaceFinrankLogStruct8
def PolynomialRingsNs1796 : Prop := PolynomialRingsNs1438 → MvpolyPolyStruct60
def WittSubspaceNs336 : Prop := InfPlaceIdealNormIdealStruct2 → IsMvpolyPolyLePred26 → FinrankLogAbsStruct2
def AbelianHeightsNs272 : Prop := PolynomialRingsNs1438 → MvpolyPolyStruct32

end Arithmetic2.WittSubspaceNs82
