module
public import Proofs.NumberField.NumberFieldPlaceMvpoly51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs279
open MvPolynomial aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open Fintype (card)

def AuxNs2603 : Prop := AuxNs3273 mvpolyCardDef_13

def mvpolyMatrixCardDef_6 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, aux_sym_388 g (ρ i)) → (∀ l, x l ≠ 0) → AuxNs332 ρ x v →
    ∃ (𝓛 : AuxNs455 σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.AuxNs32 g ∧ 𝓛.aux_sym_6738 x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.aux_decl_136 = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def auxDef_1094 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def auxDef_5819 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → (AuxNs5910 a G fun g => 2 ^ G g) → mvpolyCardSumDef a G →
  cardDef_37 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : AuxNs455 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → ∑ i, logHeight₁ (x i) = H → matrixDetLogDef x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.aux_decl_136 ≤ H →
    aux_sym_6190 (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_step_9654 : AuxNs455 σ r) (A' : Matrix (Fin h_step_9654.s) (σ ⊕ Fin r) ℚ),
      h_step_9654.AuxNs32 (G^[3] g) ∧ h_step_9654.aux_sym_6738 x V A' ∧ h_step_9654.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_step_9654.ρ i = rename .inr f) ∧
      h_step_9654.aux_decl_136 ≤ 𝓛.aux_decl_136 + G^[3] g * max (2 ^ G g * 𝓛.aux_decl_136) (H / ((Q : ℝ) + 1))

def auxDef_12259 : Prop := mvpolyMatrixCardDef_6 → auxDef_1094 → auxDef_5819 → AuxNs3412

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs279
