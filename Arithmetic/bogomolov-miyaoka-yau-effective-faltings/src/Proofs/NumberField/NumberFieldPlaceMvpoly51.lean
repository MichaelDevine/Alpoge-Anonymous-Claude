module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs7
public import Proofs.NumberField.NumberFieldPlaceMvpoly48
public import Proofs.NumberField.NumberFieldMvpolyFinrank48
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def cardDef_37 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → (mvpolyDef_257 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (h_step_9654 : AuxNs455 σ r) (A' : _), h_step_9654.AuxNs32 (G g) ∧ h_step_9654.aux_sym_6738 x V A' ∧ h_step_9654.s < 𝓛.s ∧ h_step_9654.aux_decl_136 ≤ 𝓛.aux_decl_136 + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → h_step_9654.ρ i = rename .inr f

def cardSumDef_7 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.aux_decl_136

def mvpolyMatrixCardDef_2 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ aux_sym_388 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → AuxNs332 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  matrixDetLogDef x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → aux_sym_6190 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def matrixDef_355 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDetDef_2 x v (a w) ≠ 0) →
  (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
    matrixDetLogDef x' (Matrix.of v') (aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b - card σ ^ 2)

def mvpolyCardSumDef_2 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, aux_sym_388 g (ρ i)) → AuxNs332 ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ aux_sym_388 (2 * g) (ρ' i)) ∧ AuxNs332 ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def auxDef_13710 : Prop := ∀ g : ℕ, let Z := ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5)

def auxDef_4566 : Prop := AuxNs279.AuxNs200 → ∀ a G G', AuxNs57 a G G' → cardDef_37 a G'
def AuxNs4883 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs5666.AuxNs1919 G → AuxNs5243 a G → cardSumDef_7 a G'
def AuxNs3412 : Prop := ∀ a G, AuxNs6762 a G → (AuxNs5910 a G fun g => 2 ^ G g) → mvpolyCardSumDef a G → cardDef_37 a G →
  cardSumDef_7 a G → mvpolyMatrixCardDef_2 a G
def AuxNs4308 : Prop := aux_sym_6479.AuxNs370.placeIdealDef_3 → aux_sym_6479.aux_sym_340.AuxNs4491 → matrixDef_355
def AuxNs4605 : Prop := auxDef_8382 → AuxNs296.numberFieldSumDef_6 → AuxNs3273 numberFieldSumDef_3 → AuxNs3273 mvpolyCardDef_13 → matrixDef_355 → mvpolyCardSumDef_2 →
  auxDef_13710 → (∀ a, mvpolyMatrixCardDef_2 a (aux_sym_6031 a)^[9 ^ 9]) → auxDef_10475
def auxDef_4912 : Prop := auxDef_10475 → auxDef_14047

end aux_sym_5167.V.AuxNs391
