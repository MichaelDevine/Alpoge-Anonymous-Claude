module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def artinGaloisDef_1062 (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def ArtinGaloisStruct478 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), CoreArithmeticNs42 F t y g H a → CoreArithmeticNs42 F t y g H b →
    CoreArithmeticNs42 F t y (artinGaloisDef_1062 g) (artinGaloisDef_1062 g * (1 + H)) (a + b) ∧
      CoreArithmeticNs42 F t y (artinGaloisDef_1062 g) (artinGaloisDef_1062 g * (1 + H)) (a * b)

def ArtinGaloisStruct324 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), IsModel P t y → DegreeLe P g → height_2 P ≤ H →
    CoreArithmeticNs42 F t y g H a → CoreArithmeticNs42 F t y (artinGaloisDef_1062 g) (artinGaloisDef_1062 g * (1 + H)) a⁻¹

def ArtinGaloisStruct16 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), IsModel P t y → D t = 1 →
    DegreeLe P g → height_2 P ≤ H → CoreArithmeticNs42 F t y g H a →
      CoreArithmeticNs42 F t y (artinGaloisDef_1062^[3] (g + 1)) (artinGaloisDef_1062^[3] (g + 1) * (1 + H)) (D a)

def FinrankStruct72 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → CoreArithmeticNs42 F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def NcardAbsStruct12 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → CoreArithmeticNs42 F t y g H a →
    {O : points_2 F K | ¬ (a ∈ O.1 ∧ ht (value_2 O a) ≤
      artinGaloisDef_1062 g * (1 + H + ht (value_2 O t) + ht (value_2 O y)))}.encard ≤ artinGaloisDef_1062 g

def NcardAbsStruct28 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → CoreArithmeticNs42 F t y g H a →
    a ≠ 0 → {O : points_2 F K | value_2 O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def NcardAbsStruct16 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), IsModel P t y →
    D t = 1 → DegreeLe P g → height_2 P ≤ H → CoreArithmeticNs42 F t y g H a → CoreArithmeticNs42 F t y g H b → D a ≠ 0 →
      {O : points_2 F K | (artinGaloisDef_1062^[2] g : ℝ) * (1 + H + ht (value_2 O a)) <
        ht (value_2 O b)}.encard ≤ artinGaloisDef_1062^[2] g

def NcardAbsStruct4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), IsModel P t y → D t = 1 → DegreeLe P g →
    {O : points_2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ artinGaloisDef_1062 g

def IsArtinGaloisEqPred1618 : Prop := ArtinGaloisStruct478 → ArtinGaloisStruct324 → ArtinGaloisStruct16
def IsArtinGaloisEqPred784 : Prop := SchemesCurvesNs258 → NcardAbsStruct12
def IsArtinGaloisEqPred970 : Prop := SchemesCurvesNs258 → FinrankStruct72 → NcardAbsStruct28
def IsArtinGaloisEqPred910 : Prop := SchemesCurvesNs258 → FinrankStruct72 → NcardAbsStruct16
def IsArtinGaloisEqPred1260 : Prop := SchemesCurvesNs258 → NcardAbsStruct28 → NcardAbsStruct4

def IsArtinGaloisEqPred592 : Prop := ArtinGaloisStruct478 → ArtinGaloisStruct324 → ArtinGaloisStruct16 → NcardAbsStruct12 →
  NcardAbsStruct28 → NcardAbsStruct16 → NcardAbsStruct4 → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G'

end Corollaries.Curves
