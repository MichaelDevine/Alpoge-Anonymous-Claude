module
public import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceStruct86

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs70
open MvPolynomial AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Fintype (card)

def MatrixLinearNs1008 : Prop := MatrixLinearNs1300 IsMvpolyPolyCardLePred28

def MvpolyPolyMatrixStruct30 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, Bounded2 g (ρ i)) → (∀ l, x l ≠ 0) → Tangent2 ρ x v →
    ∃ (𝓛 : PolynomialRingsNs116 σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.PolynomialRingsNs10 g ∧ 𝓛.ArtinGaloisNs1958 x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.height_2 = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def IsAbelianHeightsExistsPred14 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def IsSubmodulePrimeExistsPred4 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → (AbelianHeightsNs502 a G fun g => 2 ^ G g) → TotDegSumStruct a G →
  WittSubspaceStruct86 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → ∑ i, logHeight₁ (x i) = H → IsInfPlaceFinPlaceFinrankExistsPred4 x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.height_2 ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_step_hyp_10992 : PolynomialRingsNs116 σ r) (A' : Matrix (Fin h_step_hyp_10992.s) (σ ⊕ Fin r) ℚ),
      h_step_hyp_10992.PolynomialRingsNs10 (G^[3] g) ∧ h_step_hyp_10992.ArtinGaloisNs1958 x V A' ∧ h_step_hyp_10992.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_step_hyp_10992.ρ i = rename .inr f) ∧
      h_step_hyp_10992.height_2 ≤ 𝓛.height_2 + G^[3] g * max (2 ^ G g * 𝓛.height_2) (H / ((Q : ℝ) + 1))

def IsAbelianHeightsEqPred1010 : Prop := MvpolyPolyMatrixStruct30 → IsAbelianHeightsExistsPred14 → IsSubmodulePrimeExistsPred4 → AbelianHeightsNs290

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs70
