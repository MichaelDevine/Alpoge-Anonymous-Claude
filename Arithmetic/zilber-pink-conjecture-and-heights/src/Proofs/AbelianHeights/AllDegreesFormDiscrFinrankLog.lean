import Proofs.AbelianHeights.AbcStatementNaturalRadical

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField IsDedekindDomain Module

def discrFinrankLogDef_4 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def artinGaloisDef_10 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + discrFinrankLogDef_4 F)

def PolynomialRingsStruct104 (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + artinGaloisDef_10 B F

def IsAbelianHeightsEqPred190 (B : ℕ → ℕ) : Prop := ∀ n : ℕ, PolynomialRingsStruct104 (1 / (n + 1)) (B n)

def IsAbelianHeightsEqPred268 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.ArtinGaloisNs1958 d (1 / (n + 1)) (A n)

def AllDegrees : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcStatement.ArtinGaloisNs1958 d ε A

def IsMvpolyPolyComputableExistsPred4 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ IsAbelianHeightsEqPred268 A

def IsMvpolyPolyPrimeSpectrumLtPred {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def MvpolyPolyExpStruct2 (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + artinGaloisDef_10 B F ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ IsMvpolyPolyPrimeSpectrumLtPred q G a b

def IsAbelianHeightsLePred88 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → MvpolyPolyExpStruct2 q (1 / (n + 1)) (B q n)

def IsAbelianHeightsEqPred750 : Prop := ∀ n B : ℕ, MvpolyPolyExpStruct2 3 (1 / ((n + 1 : ℕ) + 1)) B → PolynomialRingsStruct104 (1 / (n + 1)) B

def IsDiscrLogAbsLePred : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  artinGaloisDef_10 B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def FinrankLogStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ discrFinrankLogDef_4 F ∧
  (∀ B B' : ℕ, B ≤ B' → artinGaloisDef_10 B F ≤ artinGaloisDef_10 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ artinGaloisDef_10 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + discrFinrankLogDef_4 F) ≤ artinGaloisDef_10 B F) ∧
  ∀ B c : ℕ, c * artinGaloisDef_10 B F ≤ artinGaloisDef_10 (c * B) F

theorem abelian_heights_eq_lem_2276 (h : IsDiscrLogAbsLePred) {B : ℕ → ℕ} (hB : IsAbelianHeightsEqPred190 B) :
    IsAbelianHeightsEqPred268 fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end Arithmetic2.AllDegreesForm
