import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn
import Proofs.AbelianHeights.OneMvpolyPolyEq
import Proofs.WittSubspace.RelativeFormDefsCoeff90
import Proofs.CoreArithmetic.RelativeFormRelativeAt

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def IsMvpolyPolyPropPred234 : Prop := IsMvpolyPolyPropPred238 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsDerivSumMatrixEqZeroPred (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def PolynomialRingsStruct82 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  IsMvpolyPolyPropPred234 𝓛 c a → ∃ v, IsDerivSumMatrixEqZeroPred 𝓛 c a v

def PolynomialRingsNs1140 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  IsMvpolyPolyPropPred238 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def IsCardExistsPred100 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a → IsMvpolyPolyExistsPred246 g h (a ∘ 𝓛.e) → ∃ (h_step_hyp_10992 : PolynomialRingsNs116 (Fin d) 0) (c' : h_step_hyp_10992.γ → k),
    h_step_hyp_10992.PolynomialRingsNs10 ((g + 2) ^ (d + 3)) ∧ IsMvpolyPolyPropPred234 h_step_hyp_10992 c' a ∧ h_step_hyp_10992.s + 1 = 𝓛.s ∧ height_2 c' ≤ height_2 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def SumStruct66 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height_2 c

def MvpolyPolyMatrixStruct8 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a →
  IsDerivSumMatrixEqZeroPred 𝓛 c a v → (∀ i, Bounded2 g (ξ i)) → IsMvpolyPolyExistsPred246 (G g) (G g * height_2 c) (a ∘ 𝓛.e) ∨ IsMvpolyPolyFinPlaceExistsPred ξ a v

def MvpolyPolyMatrixStruct52 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.PolynomialRingsNs10 g →
  IsMvpolyPolyPropPred234 𝓛 c a → IsDerivSumMatrixEqZeroPred 𝓛 c a v → (∀ i, Bounded2 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_step_hyp_10992 : PolynomialRingsNs116 (Fin 𝓛.s) r) (c' : h_step_hyp_10992.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_step_hyp_10992.s = 𝓛.s ∧ h_step_hyp_10992.PolynomialRingsNs10 (2 * g + 1) ∧
    height_2 c' = height_2 c ∧ ArtinGaloisNs1958 h_step_hyp_10992 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ x l = aeval a P

def MvpolyPolyFinrankStruct4 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (coeffDef_90 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded2 e P → ht (aeval (coeffDef_90 k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def IsMatrixLePred4 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → IsInfPlaceFinPlaceFinrankExistsPred4 (x ∘ f) (V.submatrix id f) g → IsInfPlaceFinPlaceFinrankExistsPred4 x V g'

def AbelianHeightsNs122 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) →
  IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ 2 ^ abelianHeightsDef_446 d n L) k) ≤ ht x₀ →
  IsMvpolyPolyExistsPred246 (2 ^ 2 ^ abelianHeightsDef_446 d n L) (ht x₀ / (Q + 1)) (coeffDef_90 k d x₀ ∘ 𝓛.e)

def mvpolyPolyDef_6 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => artinGaloisDef_40 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ abelianHeightsDef_446 d n L + 1) ^ d * mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3) + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L

def polynomialRingsDef_342 (d n : ℕ) : ℕ := 2 * mvpolyPolyDef_6 d n d (d + n + 2)
def polynomialRingsDef_644 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2)

def IsWittSubspaceEqPred1272 : Prop := PolynomialRingsNs70.CutOutInWeight → IsCardExistsPred100
def AbelianHeightsNs42 : Prop := ∀ b G G', WittSubspaceNs66.CoreArithmeticNs24 b G G' → Lang.AbelianHeightsNs158 G → PolynomialRingsNs1758 b G → SumStruct66 b G'
def PolynomialRingsNs902 : Prop := PolynomialRingsNs1140 → ∀ b G G', WittSubspaceNs66.CoreArithmeticNs24 b G G' → IsSumLePred28 G → PolynomialRingsNs1758 b G →
  MvpolyPolyMatrixStruct8 b G'
def MatrixLinearNs1966 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → PolynomialRingsStruct82 → (∀ d, MvpolyPolyMatrixStruct8 d (artinGaloisDef_40 d 3)) → MvpolyPolyMatrixStruct52 →
  MvpolyPolyFinrankStruct4 → IsMatrixLePred4 → CoreArithmeticNs138 → SumStruct158 → AbelianHeightsNs122
def AbelianHeightsNs386 : Prop := WittSubspaceStruct50 → IsCardExistsPred100 → (∀ d, SumStruct66 d (artinGaloisDef_40 d 3)) → MvpolyPolyFinrankStruct4 → AbelianHeightsNs122 →
  ∀ d n : ℕ, RelativeAt d n (polynomialRingsDef_342 d n) (polynomialRingsDef_644 d n)
def IsPolynomialRingsLePred50 : Prop := IsCoreArithmeticLePred296 → ∀ d n : ℕ,
  polynomialRingsDef_342 d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  polynomialRingsDef_644 d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end Arithmetic2.RelativeForm
