import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyStruct418
import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def logDef_42 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExpDef_4 F)

def mvpolyPolyFinrankDef (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F

def mvpolyPolyDef_1154 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : MvpolyPolyStruct418 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvpolyPolyMvpolyDef_28 j G)

def FinrankLogStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ discrFinrankLogDef_4 F ∧ 2 ≤ finrankExpDef_4 F ∧
  logDef_42 F ≤ 2 * mvpolyPolyFinrankDef F ∧ 1 ≤ mvpolyPolyFinrankDef F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def CoreArithmeticNs1100 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ logHeightFinrankDef_2 x ∧ logNorm (x * y) = logNorm x + logNorm y ∧
  (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x

def CoreArithmeticNs1412 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ finrankLogDef_2 q r F H

def WittSubspaceNs840 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logDef_42 F

def WittSubspaceStruct282 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ logHeightFinrankDef_2 s₀ ≤ 2 * logDef_42 F ∧
    r * logHeightFinrankDef_2 β ≤ logHeightFinrankDef_2 y - logNorm y + r * logDef_42 F ∧ logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y + 2 * r * logDef_42 F

def WittSubspaceNs446 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    logHeightFinrankDef_2 n₀ ≤ (r ^ 4 + 1) * logDef_42 F ∧ logHeightFinrankDef_2 y' ≤ logHeightFinrankDef_2 y + (r ^ 4 + 1) * logDef_42 F ∧
    (∀ j, logHeightFinrankDef_2 (u j) ≤ logNorm y + logDef_42 F) ∧ logHeightFinrankDef_2 (∏ j, u j ^ (ex r j - 1)) ≤ logNorm y + r ^ 4 * logDef_42 F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic2.F.idealNormIdealLogDef_2 (Ideal.span {y}) / finrank ℚ F ≤
      logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def WittSubspaceNs146 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    logHeightFinrankDef_2 ζ' ≤ logHeightFinrankDef_2 φ + logDef_42 F ∧ logHeightFinrankDef_2 ρ' ≤ logHeightFinrankDef_2 β + logHeightFinrankDef_2 s₀ + logDef_42 F

def WittSubspaceNs822 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ 2 * logDef_42 F ∧ logHeightFinrankDef_2 t' ≤ logHeightFinrankDef_2 x + logDef_42 F ∧
    logHeightFinrankDef_2 s' ≤ logHeightFinrankDef_2 y + 3 * logDef_42 F

def MvpolyPolyInfPlaceStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvpolyPolyMvpolyDef_28 j G) ≠ 0 ∧ eval ![x, y] (mvpolyPolyMvpolyDef_28 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    logHeightFinrankDef_2 x ≤ AbcStatement.ht ((a : F) / b) + logDef_42 F + Real.log (finrank ℚ F + q + 1) ∧
    logHeightFinrankDef_2 y ≤ AbcStatement.ht ((a : F) / b) + logDef_42 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F ∧
    logHeightFinrankDef_2 (eval ![x, y] (mvpolyPolyMvpolyDef_28 j G)) ≤ H + Real.log (q + 1) + q * (AbcStatement.ht ((a : F) / b) + logDef_42 F) ∧
    Arithmetic2.F.idealNormIdealLogDef_2 (Ideal.span {eval ![x, y] (mvpolyPolyMvpolyDef_28 j G)}) / finrank ℚ F ≤ IsMvpolyPolyPrimeSpectrumLtPred q G a b + logDef_42 F ∧
    ∀ i, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_28 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure PolynomialRingsNs1980 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyPolyMvpolyDef_270 r K (mvpolyPolyMvpolyDef_28 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvpolyPolyMvpolyDef_28 j G) ≠ 0
  schemes_curves_iff_lem_148 : mvpolyPolyDef_1154 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_28 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : logHeightFinrankDef_2 s₀ ≤ 2 * logDef_42 F ∧ logHeightFinrankDef_2 n₀ ≤ (r ^ 4 + 1) * logDef_42 F ∧ logHeightFinrankDef_2 M ≤ 2 * logDef_42 F
  value : logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) ≤ H + Real.log (q + 1) + q * (h + logDef_42 F)
  point : logHeightFinrankDef_2 (z (.inl 0)) ≤ h + logDef_42 F + Real.log (finrank ℚ F + q + 1) ∧ logHeightFinrankDef_2 (z (.inl 1)) ≤ h + logDef_42 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm (z (.inl 0))
  unit : r * logHeightFinrankDef_2 (z (.inl 2)) ≤ logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) - logNorm (mvpolyPolyDef_1154 j G z) + r * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 3)) ≤ logNorm (mvpolyPolyDef_1154 j G z) + 2 * r * logDef_42 F
  wittSubspaceDef_534 : K * logNorm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm (mvpolyPolyDef_1154 j G z) - N - logDef_42 F) ≤
    logNorm (z (.inl 7))
  val_fld_6106 : logHeightFinrankDef_2 (z (.inl 7)) ≤ K * logHeightFinrankDef_2 (z (.inl 0)) + logNorm (mvpolyPolyDef_1154 j G z) + r ^ 4 * logDef_42 F
  sizes : logHeightFinrankDef_2 (z (.inl 4)) ≤ logHeightFinrankDef_2 (z (.inl 7)) + logDef_42 F ∧ logHeightFinrankDef_2 (z (.inl 5)) ≤ logHeightFinrankDef_2 (z (.inl 2)) + 3 * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 6)) ≤ logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) + (r ^ 4 + 1) * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 8)) ≤ logHeightFinrankDef_2 (z (.inl 1)) + 3 * logDef_42 F ∧ logHeightFinrankDef_2 (z (.inl 9)) ≤ logHeightFinrankDef_2 (z (.inl 0)) + logDef_42 F ∧
    ∀ i, logHeightFinrankDef_2 (z (.inr i)) ≤ logNorm (mvpolyPolyDef_1154 j G z) + logDef_42 F

def MvpolyPolyFinrankStruct48 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    PolynomialRingsNs1980 q r K G H (AbcStatement.ht ((a : F) / b)) (IsMvpolyPolyPrimeSpectrumLtPred q G a b) j z s₀ n₀ M

def MvpolyPolyStruct228 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → finrankLogDef_2 q r F H ≤ h →
  PolynomialRingsNs1980 q r K G H h N j z s₀ n₀ M →
  MvpolyPolyStruct354 q r K (mvpolyPolyMvpolyDef_28 j G) h N (logNorm (mvpolyPolyDef_1154 j G z)) (finrankLogDef_2 q r F H) z s₀ n₀ M

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
