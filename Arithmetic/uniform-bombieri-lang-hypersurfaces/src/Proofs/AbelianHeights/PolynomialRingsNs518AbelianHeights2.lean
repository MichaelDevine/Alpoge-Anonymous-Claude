module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def abelianHeightsDef_2 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def abelianHeightsDef_500 (a b c u : Fin 2 → F) : F := abelianHeightsDef_2 a u * abelianHeightsDef_2 b c / (abelianHeightsDef_2 a b * abelianHeightsDef_2 u c)

def IsAbelianHeightsNeZeroPred70 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → abelianHeightsDef_2 (x i) (x j) ≠ 0

def abelianHeightsDef_292 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  abelianHeightsDef_500 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def prodDef_50 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, abelianHeightsDef_2 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure AbelianHeightsNs180 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace AbelianHeightsNs180

variable {δ : ℕ} (f : AbelianHeightsNs180 F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def IsAbelianHeightsExistsPred148 (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ abelianHeightsDef_2 (f.lift^[i] x) (f.lift^[j] x) = 0

def IsNcardAbsLePred4 (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep}.encard ≤ B

def ArtinGaloisNs4 (g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def CoreArithmeticNs2054 : Prop := f.IsAbelianHeightsExistsPred148 ![0, 1] ∧ f.IsAbelianHeightsExistsPred148 ![1, 1] ∧ f.IsAbelianHeightsExistsPred148 ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def PolynomialRingsNs74 : Prop :=
  f.CoreArithmeticNs2054 ∧ (∀ g M, f.ArtinGaloisNs4 g M → g.CoreArithmeticNs2054 → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.IsAbelianHeightsExistsPred148 ![t, 1]} = ⊤

end AbelianHeightsNs180

def choice {δ k : ℕ} (f : AbelianHeightsNs180 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def IsWeightedHomogMvpolyPolyNeZeroPred {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def IsPrimeSpectrumIdealNormIdealExistsPred46 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (abelianHeightsDef_292 x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def logHeightSumDef (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (abelianHeightsDef_292 x q)

def IsFinrankExistsPred76 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 B

end Arithmetic2.PolynomialRingsNs518
