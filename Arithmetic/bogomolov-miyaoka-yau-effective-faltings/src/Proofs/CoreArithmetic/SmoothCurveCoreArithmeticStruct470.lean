import Proofs.AbelianHeights.SmoothCurveAbelianHeightsStruct198

noncomputable section
namespace Arithmetic2.SmoothCurve
open Module NumberField

structure CoreArithmeticStruct470 : Type 1 extends AbelianHeightsNs544 where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  core_arithmetic_eq_lem_17060 : IsAmple π toAbelianHeightsNs544.log_eq_lem_2
  pos : 0 < k
  presentation : IsPresentation toAbelianHeightsNs544.log_eq_lem_2 s r k

def CompleteVarieties : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → CoreArithmeticStruct470), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus = g → P.degree_2 = m → ∃ i w, (Φ i).IsAbelianHeightsPropPred18 (Φ i).s (Φ i).r (Φ i).k m P w

def IsAbsExistsPred194 (γ n : ℕ) (h : AbelianHeightsStruct198) : Prop := ∀ Φ : CoreArithmeticStruct470, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus = γ → Φ.IsAbelianHeightsPropPred18 Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def IsAbsIffPred36 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, IsAbsExistsPred194 γ n h ∧ ∀ h', IsAbsExistsPred194 γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = γ → P.degree_2 = n - 1 → |h' F P - h F P| ≤ c

def IsFinrankExistsPred12 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsAbsExistsPred194 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree_2 = n - 1 →
    h F P ≤ (1 + ε) * P.conductor_2 + C

def IsCoreArithmeticExistsPred12 : Prop := ∀ (Φ Φ' : CoreArithmeticStruct470) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus = g → Φ.IsAbelianHeightsPropPred18 Φ.s Φ.r Φ.k m P w →
    Φ'.IsAbelianHeightsPropPred18 Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def SharpMordellAllWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsAbsExistsPred194 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree_2 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor_2 + G s + c

def IsCoreArithmeticLePred256 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPrimeSpectrumAbsExistsPred10 γ n h → IsAbsExistsPred194 γ n h

end Arithmetic2.SmoothCurve
