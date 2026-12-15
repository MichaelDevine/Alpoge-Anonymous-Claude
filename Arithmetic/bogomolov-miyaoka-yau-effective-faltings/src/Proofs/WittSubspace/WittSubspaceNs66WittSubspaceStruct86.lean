module
public import Proofs.AbelianHeights.WittSubspaceNs66PolynomialRingsNs116
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyInf
public import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn
public import Proofs.WittSubspace.TensorLiouvilleTellNsPolyFinrankTendsto

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def WittSubspaceStruct86 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → (IsMvpolyPolyExistsPred246 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (h_step_hyp_10992 : PolynomialRingsNs116 σ r) (A' : _), h_step_hyp_10992.PolynomialRingsNs10 (G g) ∧ h_step_hyp_10992.ArtinGaloisNs1958 x V A' ∧ h_step_hyp_10992.s < 𝓛.s ∧ h_step_hyp_10992.height_2 ≤ 𝓛.height_2 + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → h_step_hyp_10992.ρ i = rename .inr f

def SumStruct64 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.height_2

def MvpolyPolyTotDegStruct8 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded2 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent2 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  IsInfPlaceFinPlaceFinrankExistsPred4 x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def IsInfPlaceFinPlaceFinrankNeZeroPred18 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDetDef_4 x v (a w) ≠ 0) →
  (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
    IsInfPlaceFinPlaceFinrankExistsPred4 x' (Matrix.of v') (infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b - card σ ^ 2)

def MvpolyPolyTotDegStruct24 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, Bounded2 g (ρ i)) → Tangent2 ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded2 (2 * g) (ρ' i)) ∧ Tangent2 ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def IsWittSubspaceLePred202 : Prop := ∀ g : ℕ, let Z := ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5)

def IsWittSubspaceEqPred542 : Prop := PolynomialRingsNs70.CutOutInWeight → ∀ a G G', CoreArithmeticNs24 a G G' → WittSubspaceStruct86 a G'
def AbelianHeightsNs422 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → Lang.AbelianHeightsNs158 G → PolynomialRingsNs1758 a G → SumStruct64 a G'
def AbelianHeightsNs290 : Prop := ∀ a G, WittSubspaceNs1180 a G → (AbelianHeightsNs502 a G fun g => 2 ^ G g) → TotDegSumStruct a G → WittSubspaceStruct86 a G →
  SumStruct64 a G → MvpolyPolyTotDegStruct8 a G
def WittSubspaceNs732 : Prop := MatrixLinearNs1664.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2 → MatrixLinearNs1664.TensorLiouvilleTellNs.CombinatoricsGraphNs708 → IsInfPlaceFinPlaceFinrankNeZeroPred18
def WittSubspaceNs790 : Prop := IsCoreArithmeticLePred296 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → MatrixLinearNs1300 IsSumLePred28 → MatrixLinearNs1300 IsMvpolyPolyCardLePred28 → IsInfPlaceFinPlaceFinrankNeZeroPred18 → MvpolyPolyTotDegStruct24 →
  IsWittSubspaceLePred202 → (∀ a, MvpolyPolyTotDegStruct8 a (coreArithmeticDef_1626 a)^[9 ^ 9]) → IsWittSubspaceEqPred1190
def IsWittSubspaceEqPred582 : Prop := IsWittSubspaceEqPred1190 → IsWittSubspaceEqPred1576

end Arithmetic2.V.WittSubspaceNs66
