import Proofs.CoreArithmetic.FixedDegreeDiscrFinrankLog

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
  Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

def coreArithmeticDef_2110 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def coreArithmeticDef_2668 (d L : ℕ) : ℕ := artinGaloisDef_40 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def absDef_480 (d n L : ℕ) : ℕ := wittSubspaceDef_362 (Arithmetic2.One.wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def IsAbsPropPred10 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => artinGaloisDef_40 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ absDef_480 d n L * (coreArithmeticDef_2668 d L + 1) ^ (d + 1) *
      IsAbsPropPred10 d n s (L + coreArithmeticDef_2110 d)

def IsAbsPropPred50 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ absDef_480 d n L) (IsAbsPropPred50 d n s (L + coreArithmeticDef_2110 d))

def PolynomialRingsNs1694 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (g g' : ℕ), g ≤ g' → 𝓛.PolynomialRingsNs10 g →
  𝓛.PolynomialRingsNs10 g'

def CoreArithmeticNs3058 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : PolynomialRingsNs116 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.PolynomialRingsNs10 0 ∧ height_2 c = 1 ∧ ∀ a, IsMvpolyPolyPropPred234 𝓛 c a

def IsCoreArithmeticLePred194 : Prop := ∀ d b : ℕ, b ≤ artinGaloisDef_40 d 3 b

def IsCoreArithmeticLePred12 : Prop := ∀ d b b' : ℕ, b ≤ b' → artinGaloisDef_40 d 3 b ≤ artinGaloisDef_40 d 3 b'

def IsCoreArithmeticLePred160 : Prop := ∀ d L : ℕ, (coreArithmeticDef_2668 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d)

def WittSubspaceNs278 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  (2 ^ 2 ^ absDef_480 d n L : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ absDef_480 d n L) k) ≤
    ht x₀ →
  ∃ (h_step_hyp_10992 : PolynomialRingsNs116 (Fin d) 0) (c' : h_step_hyp_10992.γ → k), h_step_hyp_10992.s = s ∧ h_step_hyp_10992.PolynomialRingsNs10 (2 ^ 2 ^ (L + coreArithmeticDef_2110 d)) ∧
    IsMvpolyPolyPropPred234 h_step_hyp_10992 c' (coeffDef_90 k d x₀) ∧ height_2 c' ≤ ((coreArithmeticDef_2668 d L + 1) ^ (d + 1) : ℕ) *
      height_2 c

def FinrankStruct132 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  (IsAbsPropPred10 d n s L : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n s L) k) ≤ ht x₀ → False

def DiscrFinrankLogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ ∧ Y < ht x₀

def IsCoreArithmeticEqPred2804 : Prop := ∀ r n : ℕ,
  DiscrFinrankLogStruct44 r n (2 * IsAbsPropPred10 r n r (r + n + 2)) (IsAbsPropPred50 r n r (r + n + 2))

def IsCoreArithmeticLePred262 : Prop := ∀ d n s L : ℕ,
  IsAbsPropPred10 d n s L ≤ 2 ^ 2 ^ (absDef_480 d n (L + (s + 1) * coreArithmeticDef_2110 d) + s + 2)

def CoreArithmeticNs3242 : Prop := ∀ d n s L : ℕ, IsAbsPropPred50 d n s L ≤ 2 ^ absDef_480 d n (L + s *
  coreArithmeticDef_2110 d)

def IsCoreArithmeticLePred326 : Prop := ∀ d n : ℕ, 1 ≤ d →
  absDef_480 d n (d + n + 2 + (d + 1) * coreArithmeticDef_2110 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def IsCoreArithmeticEqPred1258 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred194
def IsCoreArithmeticEqPred700 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred12
def IsCoreArithmeticEqPred776 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred160
def AbelianHeightsNs58 : Prop := WittSubspaceStruct50 → IsCardExistsPred100 → AbelianHeightsNs122 → IsCoreArithmeticLePred194 → IsCoreArithmeticLePred160 →
  PolynomialRingsNs1694 → WittSubspaceNs278
def IsCoreArithmeticEqPred1770 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred194 → WittSubspaceNs278 → (∀ d, SumStruct66 d (artinGaloisDef_40 d 3)) →
  MvpolyPolyFinrankStruct4 → FinrankStruct132
def IsCoreArithmeticEqPred414 : Prop := WittSubspaceStruct50 → CoreArithmeticNs3058 → PolynomialRingsNs1694 → DiscrFinrankLogStruct2 →
  FinrankStruct132 →
  IsCoreArithmeticEqPred2804
def IsCoreArithmeticEqPred1118 : Prop := IsCoreArithmeticLePred12 → IsCoreArithmeticLePred160 → IsCoreArithmeticLePred262
def IsCoreArithmeticEqPred2164 : Prop := WittSubspaceStruct50 → IsCoreArithmeticEqPred2804 → IsCoreArithmeticLePred262 → CoreArithmeticNs3242 →
  IsCoreArithmeticLePred326 →
  IsCoreArithmeticEqPred1762

end Arithmetic2.FixedDegree
