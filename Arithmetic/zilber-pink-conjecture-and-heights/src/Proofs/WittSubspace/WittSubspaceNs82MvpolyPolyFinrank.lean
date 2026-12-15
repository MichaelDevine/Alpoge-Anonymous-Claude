import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def MvpolyPolyFinrankStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) → b ≠ 0 → coeffSumDef_4 G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      coeffSumDef_4 (wittSubspaceDef_454 (j : 𝓞 F) G) num den ≠ 0 ∧ coeffSumDef_4 (wittSubspaceDef_454 (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, logHeightFinrankDef_2 ((wittSubspaceDef_454 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, AbcStatement.ht ((a : F) / b) - finrank ℚ F * discrLogAbsDef_6 F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      logHeightFinrankDef_2 num ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F + Real.log (finrank ℚ F + q + 1) ∧
      logHeightFinrankDef_2 den ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F

def MvpolyPolyDerivStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → coeffSumDef_4 G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B') →
    ∃ (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_hyp_61374 ≠ 0 ∧
      u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 ∧
      logHeightFinrankDef_2 h_step_hyp_61374 ≤ 8 * q ^ 2 * (B' + 1)

def MvpolyPolyCoeffStruct30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) → b ≠ 0 → coeffSumDef_4 G a b ≠ 0 → ∃ R : WittSubspaceNs1016 F r, R.CoreArithmeticNs3170 q G a b B

def PolynomialRingsNs1880 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : WittSubspaceNs1016 F r), R.CoreArithmeticNs3170 q G a b B →
    ∀ i, eval (R.IsCardAbsSumLePred2 G K') (mvpolyPolyAbsDef_2 (𝓞 F) r K' (R.sum_eq_lem_32 G) R.val_fld_2662 R.abelianHeightsDef_632 R.val_fld_4300 i) = 0

def WittSubspaceNs706 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : WittSubspaceNs1016 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.CoreArithmeticNs3170 q G a b B →
  (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
    (∀ i, logHeightFinrankDef_2 ((R.sum_eq_lem_32 G).coeff i) ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) ∧
    r * artinGaloisDef R.val_fld_2662 ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    artinGaloisDef R.abelianHeightsDef_632 ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    artinGaloisDef R.val_fld_4300 ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    logHeightFinrankDef_2 (R.mvpolyPolyDef_34 G) ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    R.num ≠ 0 ∧ R.mvpolyPolyDef_34 G ≠ 0 ∧
    logHeightFinrankDef_2 R.num ≤ AbcStatement.ht ((a : F) / b) + wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    logHeightFinrankDef_2 R.den ≤ AbcStatement.ht ((a : F) / b) + wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    finrank ℚ F * (AbcStatement.ht ((a : F) / b) - wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) ≤
      artinGaloisDef (Algebra.norm ℤ R.num)

def MvpolyPolyFinrankStruct40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : WittSubspaceNs1016 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.CoreArithmeticNs3170 q G a b B →
  (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
    0 ≤ logNorm (R.value_2 G) / finrank ℚ F ∧
    logNorm (R.value_2 G) / finrank ℚ F ≤
      q * AbcStatement.ht ((a : F) / b) + wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) ∧
    logHeightFinrankDef_2 R.beta ≤ (q * AbcStatement.ht ((a : F) / b) - logNorm (R.value_2 G) / finrank ℚ F +
      wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) / r ∧
    logHeightFinrankDef_2 (R.value_2 G * R.zeta ^ r) ≤
      logNorm (R.value_2 G) / finrank ℚ F + wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)

def MvpolyPolyFinrankStruct20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : WittSubspaceNs1016 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.CoreArithmeticNs3170 q G a b B →
  (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
    finrank ℚ F * (K' * (AbcStatement.ht ((a : F) / b) - wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) +
      (1 - 2 / (r : ℝ)) * (logNorm (R.value_2 G) / finrank ℚ F) - IsPrimeSpectrumIdealNormIdealLtPred10 q G a b -
      wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) ≤ artinGaloisDef (Algebra.norm ℤ (R.num ^ K' * R.wittSubspaceDef_534))

def MvpolyPolyFinrankStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : WittSubspaceNs1016 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.CoreArithmeticNs3170 q G a b B →
  (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
    ∀ x, logHeightFinrankDef_2 (R.IsCardAbsSumLePred2 G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * AbcStatement.ht ((a : F) / b)

def WittSubspaceNs734 : Prop :=
  InfPlaceIdealNormIdealStruct8 → InfPlaceFinrankLogStruct8 → CombinatoricsGraphNs912 → PolynomialRingsNs1438 → MvpolyPolyLogStruct8 → IsMvpolyPolyLePred26 → MvpolyPolyFinrankStruct24
def PolynomialRingsNs418 : Prop := PolynomialRingsNs1514 → MvpolyPolySeparableStruct → PolyDerivSeparableStruct → MvpolyPolyDerivStruct46
def PolynomialRingsNs1954 : Prop := MvpolyPolyFinrankStruct24 → MvpolyPolyDerivStruct46 → PolynomialRingsNs1438 → MvpolyPolyStruct60 → AbelianHeightsNs418 → MvpolyPolyStruct32 →
  FinrankLogAbsStruct2 → PolynomialRingsNs380 → MatrixLinearNs30 → IdealNormIdealFinrankStruct → MvpolyPolyCoeffStruct30
def PolynomialRingsNs324 : Prop := PolynomialRingsNs354 → IsMvpolyPolyLePred26 → MvpolyPolyFinrankStruct40
def WittSubspaceNs906 : Prop := IsMvpolyPolyLePred26 → MvpolyPolyFinrankStruct20
def PolynomialRingsNs1656 : Prop := PolynomialRingsNs354 → IsMvpolyPolyLePred26 → MvpolyPolyFinrankStruct46

end Arithmetic2.WittSubspaceNs82
