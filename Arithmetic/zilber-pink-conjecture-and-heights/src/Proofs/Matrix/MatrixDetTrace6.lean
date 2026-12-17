import Mathlib
import Proofs.Matrix.MatrixDetSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop)

def aux_sym_223 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def auxDef_14139 (W : Set A) : Prop :=
  aux_sym_223 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def aux_decl_20 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, auxDef_14139 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (aux_decl_20 X 𝓕 W)
def aux_sym_3781 (W : Set A) : ℤ := (sInf {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def auxDef_1201 (V W : Set A) : Prop := auxDef_14139 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', auxDef_14139 X 𝓕 W' → W ⊂ W' → W' ⊆ V → aux_sym_3781 X 𝓕 aux_sym_1043 W < aux_sym_3781 X 𝓕 aux_sym_1043 W'
def auxDef_552 (S V W : Set A) : Prop :=
  ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def auxDef_7149 : Prop := ∀ V, auxDef_14139 X 𝓕 V → {W | auxDef_1201 X 𝓕 aux_sym_1043 V W}.Finite
def auxDef_13087 : Prop :=
  ∀ S V, aux_sym_1043 S → auxDef_14139 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, auxDef_552 X 𝓕 aux_sym_1043 S V Q) ∧ ∀ W, auxDef_552 X 𝓕 aux_sym_1043 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def aux_decl_443 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def AuxNs6434 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, auxDef_14139 X 𝓕 (aux_decl_443 R {p})) ∧ (∀ W, aux_sym_223 X 𝓕 W → aux_decl_443 R W = W) ∧
    (∀ S, aux_sym_1043 S → auxDef_14139 X 𝓕 S) ∧ IsGreatest (aux_decl_20 X 𝓕 X) N ∧
    ∀ W, auxDef_14139 X 𝓕 W → ∃ S, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S) ∧
  auxDef_7149 X 𝓕 aux_sym_1043 ∧ auxDef_13087 X 𝓕 aux_sym_1043
end

def aux_sym_2758 (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev complexDef_126 (g n : ℕ) := aux_sym_3628 g × (Fin g → ℂ) × (Fin n → ℂ)
def aux_decl (g n : ℕ) : Set (complexDef_126 g n) := {p | p.1 ∈ aux_sym_5808 g ∧ ∀ j, p.2.2 j ≠ 0}
def aux_sym_5201 (τ : aux_sym_3628 g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : aux_sym_3628 g) (-τ) *ᵥ fun i => (v i : ℂ)
def complexDef_180 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def subgroupDef_53 (Γ : Subgroup (aux_sym_5458 g)) (p q : complexDef_126 g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (aux_sym_47 γ.1 p.1, complexDef_180 γ.1 p.1 (p.2.1 + aux_sym_5201 p.1 fun i => (l i : ℝ)), p.2.2)

structure MatrixDetSubgroupStruct (Γ : Subgroup (aux_sym_5458 g)) (k m : ℕ) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ aux_sym_5808 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ aux_sym_5808 g, ∀ z, f (aux_sym_47 γ.1 τ) (complexDef_180 γ.1 τ z) = (den γ.1 τ).det ^ k *
    aux_sym_2758 (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  aux_sym_3447 : ∀ τ ∈ aux_sym_5808 g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      aux_sym_2758 (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : aux_sym_5458 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (aux_sym_47 γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((aux_sym_47 γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def subgroupComplexFinsetDef (Γ : Subgroup (aux_sym_5458 g)) (n : ℕ) : Set (complexDef_126 g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → aux_sym_3628 g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, MatrixDetSubgroupStruct Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def submoduleDef_84 (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def submoduleSubgroupComplexDef (Γ : Subgroup (aux_sym_5458 g)) (S : Set (complexDef_126 g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (aux_sym_108 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = aux_decl_443 (subgroupDef_53 Γ) {p | p.1 ∈ aux_sym_108 𝔥 ∧
        (∃ v ∈ submoduleDef_84 ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = aux_sym_5201 p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ submoduleDef_84 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => aux_sym_2758 ((w₀ j : ℂ) + w j)}

def subgroupDef_17 : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (aux_sym_5458 g)), AuxNs248 Γ →
    AuxNs6434 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) (subgroupDef_53 Γ) (g * (g + 1) / 2 + g + n)

def aux_sym_10858 (g r : ℕ) : Set (aux_sym_3628 (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ aux_sym_5808 g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def AuxNs3229 (γ : aux_sym_5458 (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def aux_sym_161 (g : ℕ) (S : aux_sym_3628 r) : aux_sym_3628 (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure MatrixDetTraceStruct (Γ : Subgroup (aux_sym_5458 (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : aux_sym_3628 (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ aux_sym_10858 g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ aux_sym_10858 g r, f (aux_sym_47 γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ aux_sym_10858 g r, ∀ S : aux_sym_3628 r, S.IsSymm →
    f (T + aux_sym_161 g S) = aux_sym_2758 (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ aux_sym_10858 g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (aux_sym_47 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def aux_decl_776 (Γ : Subgroup (aux_sym_5458 (g + r))) : Set (aux_sym_3628 (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → aux_sym_3628 (g + r) → ℂ),
    (∀ μ ∈ s, MatrixDetTraceStruct Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def complexDef_382 (T : aux_sym_3628 (g + r)) (J : AuxNs196 (g + r) ℂ) : Prop :=
  J * fromRows T (1 : aux_sym_3628 (g + r)) = I • fromRows T (1 : aux_sym_3628 (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : aux_sym_3628 (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : aux_sym_3628 (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def submoduleComplexDef_7 (𝔥 : LieSubalgebra ℚ (AuxNs196 (g + r) ℚ)) : Set (aux_sym_3628 (g + r)) :=
  {T ∈ aux_sym_10858 g r | ∃ J ∈ Submodule.span ℂ ((fun A : AuxNs196 (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (AuxNs196 (g + r) ℚ))), complexDef_382 T J}

def subgroupDef_14 (Γ : Subgroup (aux_sym_5458 (g + r))) (T T' : aux_sym_3628 (g + r)) : Prop := ∃ γ ∈ Γ, T' = aux_sym_47 γ.1 T
def subgroupDef_45 (Γ : Subgroup (aux_sym_5458 (g + r))) (S : Set (aux_sym_3628 (g + r))) : Prop :=
  ∃ 𝔥, (submoduleComplexDef_7 𝔥).Nonempty ∧ S = aux_decl_443 (subgroupDef_14 Γ) (submoduleComplexDef_7 𝔥)
def subgroupDef_7 (Γ : Subgroup (aux_sym_5458 (g + r))) : Prop :=
  (∀ γ ∈ Γ, AuxNs3229 γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def subgroupDef_41 : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (aux_sym_5458 (g + r))), subgroupDef_7 Γ →
    AuxNs6434 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) (subgroupDef_14 Γ) ((g + r) * (g + r + 1) / 2)

end aux_sym_2832
