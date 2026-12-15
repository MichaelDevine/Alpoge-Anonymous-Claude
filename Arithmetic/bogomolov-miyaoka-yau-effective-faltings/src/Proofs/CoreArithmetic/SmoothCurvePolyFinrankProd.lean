import Proofs.AbelianHeights.SmoothCurveAbelianHeightsStruct198

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module NumberField Polynomial

def Pair.PolyFinrankProdStruct {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.IsSchemesCurvesIffPred52 u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → IsArtinGaloisIffPred116 P.x j → P.IsIdealIffPred j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)

def IsCoreArithmeticExistsPred378 (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : AbelianHeightsNs544) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple Φ.π Φ.log_eq_lem_2 → 0 < k → IsPresentation Φ.log_eq_lem_2 s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus = g → Φ.IsAbelianHeightsPropPred18 s r k n P w → Q P w c

def IsCoreArithmeticLePred448 : Prop := ∀ g n, 2 < 2 * g + n → IsCoreArithmeticExistsPred378 g n fun P w c => ∀ h, P.PolyFinrankProdStruct h → w ≤ h + c

def IsCoreArithmeticLtPred32 : Prop := ∀ g n, 2 < 2 * g + n → IsCoreArithmeticExistsPred378 g n fun P w c => P.PolyFinrankProdStruct (w + c)

def DiscMordell (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus + P.degree_2 ≤ s → P.PolyFinrankProdStruct ((1 + 1 / (s + 1)) * P.conductor_2 + G s)

def SharpMordellWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPrimeSpectrumAbsExistsPred10 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree_2 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor_2 + G s + c

end Arithmetic2.SmoothCurve
