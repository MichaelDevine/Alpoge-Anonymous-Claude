module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsNs460
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def abelianHeightsDef_2 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def abelianHeightsDef_500 (a b c u : Fin 2 → F) : F := abelianHeightsDef_2 a u * abelianHeightsDef_2 b c / (abelianHeightsDef_2 a b * abelianHeightsDef_2 u c)
def IsAbelianHeightsNeZeroPred70 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → abelianHeightsDef_2 (x i) (x j) ≠ 0
def abelianHeightsDef_292 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := abelianHeightsDef_500 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def prodDef_50 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, abelianHeightsDef_2 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure AbelianHeightsNs180 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace AbelianHeightsNs180
variable {δ : ℕ} (f : AbelianHeightsNs180 F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def IsAbelianHeightsExistsPred148 (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ abelianHeightsDef_2 (f.lift^[i] x) (f.lift^[j] x) = 0
def IsNcardAbsLePred4 (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def ArtinGaloisNs4 (g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def CoreArithmeticNs2054 : Prop := f.IsAbelianHeightsExistsPred148 ![0, 1] ∧ f.IsAbelianHeightsExistsPred148 ![1, 1] ∧ f.IsAbelianHeightsExistsPred148 ![1, 0]
def IsAbelianHeightsLePred : Prop := f.CoreArithmeticNs2054 ∧ ∀ g M, f.ArtinGaloisNs4 g M → g.CoreArithmeticNs2054 → f.size ≤ g.size
def PolynomialRingsNs74 : Prop := f.IsAbelianHeightsLePred ∧ IntermediateField.adjoin ℚ {t : F | f.IsAbelianHeightsExistsPred148 ![t, 1]} = ⊤
end AbelianHeightsNs180

def PolynomialRingsNs518 : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 B
def IsAbelianHeightsExistsPred270 : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 B
def NcardAbsStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def IsMvpolyPolyFinrankExistsPred26 : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def IsPrimeSpectrumIdealNormIdealExistsPred46 (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (abelianHeightsDef_292 x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def logHeightSumDef (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (abelianHeightsDef_292 x q)
def IsWeightedHomogMvpolyPolyNeZeroPred (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def IsMvpolyPolyLogHeightExistsPred14 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + ε * logHeightSumDef x + log |(discr F : ℝ)| + C
def IsMvpolyPolyLogHeightExistsPred18 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + ε * logHeightSumDef x + C * (1 + log |(discr F : ℝ)|)
def IsLogHeightFinrankExistsPred : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  IsAbelianHeightsNeZeroPred70 x → logHeightSumDef x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_50 x) - IsPrimeSpectrumIdealNormIdealExistsPred46 x) +
    10 * k ^ 2 * IsPrimeSpectrumIdealNormIdealExistsPred46 x + C * finrank ℚ F
def MatrixLinearNs112 : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : AbelianHeightsNs180 F δ, f.PolynomialRingsNs74 → f.IsNcardAbsLePred4 B) → PolynomialRingsNs518
def AbelianHeightsStruct64 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : AbelianHeightsNs180 F δ, f.IsAbelianHeightsLePred → f.IsNcardAbsLePred4 B) → ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 B
def IsLogHeightExistsPred8 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ) x,
  f.IsAbelianHeightsExistsPred148 x → logHeight x ≤ C * f.size
def CombinatoricsGraphNs18 : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def IsPolynomialRingsExistsPred426 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), IsAbelianHeightsNeZeroPred70 x → (∀ i, f.IsAbelianHeightsExistsPred148 (x i)) → IsPrimeSpectrumIdealNormIdealExistsPred46 x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : AbelianHeightsNs180 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def CoreArithmeticNs48 : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ),
  f.IsAbelianHeightsLePred → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) →
    (∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightSumDef (choice f u s)
def ArtinGaloisNs1996 : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogMvpolyPolyNeZeroPred G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ), ¬ f.IsNcardAbsLePred4 B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) ∧ ∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def IsLogHeightFinrankNcardExistsPred : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def ArtinGaloisNs760 : Prop := IsMvpolyPolyLogHeightExistsPred14 → IsLogHeightFinrankExistsPred → MatrixLinearNs112 → IsLogHeightExistsPred8 → CombinatoricsGraphNs18 → IsPolynomialRingsExistsPred426 → CoreArithmeticNs48 → ArtinGaloisNs1996 →
  IsLogHeightFinrankNcardExistsPred → PolynomialRingsNs518
def IsAbelianHeightsEqPred98 : Prop := IsMvpolyPolyLogHeightExistsPred18 → IsLogHeightFinrankExistsPred → AbelianHeightsStruct64 → IsLogHeightExistsPred8 → IsPolynomialRingsExistsPred426 → CoreArithmeticNs48 → ArtinGaloisNs1996 →
  IsLogHeightFinrankNcardExistsPred → IsAbelianHeightsExistsPred270
def IsAbelianHeightsEqPred714 : Prop := (AbcStatement.IsAbelianHeightsExistsPred258 → IsMvpolyPolyLogHeightExistsPred14) ∧ (AbcStatement.IsAbelianHeightsExistsPred142 → IsMvpolyPolyLogHeightExistsPred18)
def NcardAbsStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : AbelianHeightsNs180 F 4, f.IsNcardAbsLePred4 B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end Arithmetic2.AbelianHeightsNs460
