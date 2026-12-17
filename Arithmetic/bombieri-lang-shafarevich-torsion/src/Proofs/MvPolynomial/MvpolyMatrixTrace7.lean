import Proofs.Convex.ConvexMvpolyPoly4

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_7418 {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def matrixDef_73 {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def sumDef_219 (τ : aux_sym_3628 g) : ℝ := ∑ i, (τ i i).im
def aux_sym_6206 (X Y : Set (aux_sym_3628 g)) : Set (Set (aux_sym_3628 g)) :=
  {Z | (∃ γ : aux_sym_5458 g, Z = aux_sym_47 γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def AuxNs238 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), aux_sym_7418 c Q χ → Q.PosDef ∧ aux_sym_7418 c' Q⁻¹ fun i => (χ i)⁻¹
def aux_sym_7370 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), aux_sym_7418 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def aux_sym_9301 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → aux_sym_7418 c Q χ → (∀ c', 0 < c' → c' ≤ c → aux_sym_7418 c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), aux_sym_7418 c Q' χ' →
    aux_sym_7418 (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    aux_sym_7418 c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def aux_sym_448 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c τ →
  aux_sym_7418 c' (aux_sym_9137 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(aux_sym_822 τ + aux_sym_209 (τ.map im)) i j| ≤ 1
def aux_sym_7618 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), aux_sym_7418 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixDef_73 A)ᵀ * Q * matrixDef_73 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixDef_73 A)ᵀ * Q ∈ Submodule.span ℝ (matrixDef_73 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def auxDef_7988 : Prop := AuxNs382 → aux_sym_6390 → aux_sym_3740 → AuxNs238 → aux_sym_9301 → aux_sym_448 → aux_sym_7618 → auxDef_1901
def aux_sym_8303 : Prop := ∀ g (c : ℝ), 0 < c → {γ : aux_sym_5458 g | ∃ τ, AuxNs143 c τ ∧ AuxNs143 c (aux_sym_47 γ.1 τ)}.Finite
def aux_sym_6087 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : aux_sym_5458 g, ∀ τ,
    aux_sym_47 γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : aux_sym_3628 g), 0 < c' → c' ≤ c → AuxNs143 c τ → AuxNs143 c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : aux_sym_3628 g | AuxNs143 c τ ∧ sumDef_219 τ ≤ R}) ∧
  (∀ K ⊆ aux_sym_5808 g, IsCompact K → ∃ (c : ℝ) (G : Finset (aux_sym_5458 g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, AuxNs143 c (aux_sym_47 γ.1 τ)) ∧
  ∀ τ ∈ aux_sym_5808 g, ∃ O K : Set (aux_sym_3628 g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ aux_sym_5808 g ∧ O ∩ aux_sym_5808 g ⊆ K
def auxDef_4529 : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N ∧ ∃ τ, AuxNs143 c τ ∧ aux_sym_5787 𝔩 τ}.Finite
def AuxNs6806 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : AuxNs196 g ℝ), aux_sym_5787 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (aux_sym_9137 τ₀)⁻¹ * zᵀ * aux_sym_9137 τ₀ * toR A = toR A * ((aux_sym_9137 τ₀)⁻¹ * zᵀ * aux_sym_9137 τ₀)) ∧
  ∀ τ ∈ aux_sym_179 𝔩 τ₀, (aux_sym_9137 τ)⁻¹ * zᵀ * aux_sym_9137 τ = (aux_sym_9137 τ₀)⁻¹ * zᵀ * aux_sym_9137 τ₀
def auxDef_3095 : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → aux_sym_5787 𝔩 τ₀ → (aux_sym_6206 (aux_sym_179 𝔩 τ₀) {τ | AuxNs143 c τ}).Finite
def compactDef_3 : Prop := ∀ g (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ →
  (∀ K ⊆ aux_sym_5808 g, IsCompact K → (aux_sym_6206 (aux_sym_179 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (aux_sym_5458 g),
  (∀ τ ∈ aux_sym_5808 g, τ ∈ closure (aux_sym_1032 Γ (aux_sym_179 𝔩 τ₀)) → τ ∈ aux_sym_1032 Γ (aux_sym_179 𝔩 τ₀)) ∧
  (∀ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' → aux_sym_179 h_step_24355 τ' ⊆ aux_sym_1032 Γ (aux_sym_179 𝔩 τ₀) → ∃ γ ∈ Γ, aux_sym_179 h_step_24355 τ' ⊆ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)
def auxDef_1449 : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (aux_sym_3628 g)), aux_sym_5787 𝔩 τ₀ → IsOpen O → (O ∩ aux_sym_179 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ aux_sym_179 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ aux_sym_179 𝔩 τ₀, ∀ γ : aux_sym_5458 g,
    aux_sym_47 γ.1 τ ∈ aux_sym_179 𝔩 τ₀ → aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 𝔩 τ₀

end aux_sym_9078
