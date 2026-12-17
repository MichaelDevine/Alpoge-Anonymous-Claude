import Proofs.Matrix.MatrixDetSubgroup7
import Proofs.Matrix.MatrixLinIndepSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281
open Matrix Complex AuxNs383 AuxNs383.AuxNs4960
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_decl_268 (τ : aux_sym_3628 g) : ℝ := 1 + ((aux_sym_822 τ)ᵀ * aux_sym_822 τ).trace
def aux_sym_4913 (𝔥 : Lie g) : Set (aux_sym_3628 g → ℂ) := {f | aux_sym_8435 (aux_sym_108 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ aux_sym_108 𝔥, ‖f τ‖ ≤ C * aux_decl_268 τ ^ n}
def aux_sym_1148 (𝔥 : Lie g) : Subgroup (aux_sym_5458 g) := Subgroup.closure {δ | AuxStruct196 𝔥 (aux_sym_833 δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) (j : G → aux_sym_3628 g → ℂ) (ν : aux_sym_3628 g → ℝ)
def aux_sym_10408 : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ aux_sym_1148 𝔥, ∀ τ ∈ aux_sym_108 𝔥, a γ τ = aux_sym_47 δ.1 τ
def aux_sym_10647 : Prop := ∃ Λ : Subgroup (aux_sym_1148 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ aux_sym_108 𝔥, a γ τ = aux_sym_47 δ.1.1 τ
def aux_sym_4414 : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ aux_sym_108 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * aux_decl_268 τ ^ n ∧ ν τ ^ n * aux_decl_268 τ ≤ C
structure AuxStruct249 : Prop where
  sp : aux_sym_9078.auxDef_7669 𝔥
  ne : (aux_sym_108 𝔥).Nonempty
  mul : ∀ τ ∈ aux_sym_108 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ aux_sym_108 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  aux_sym_5811 : ∀ γ, aux_sym_8435 (aux_sym_108 𝔥) (j γ) ∧ ∀ p q, aux_sym_8435 (aux_sym_108 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ aux_sym_108 𝔥, aux_sym_822 (a γ τ) = ψ (aux_sym_822 τ)
  aux_sym_3790 : ∀ γ, ∀ τ ∈ aux_sym_108 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : aux_sym_4414 𝔥 ν
  ker : {γ | ∀ τ ∈ aux_sym_108 𝔥, a γ τ = τ}.Finite
  up : aux_sym_10408 𝔥 a
def subgroupComplexNormDef (Γ : Subgroup G) : Set (aux_sym_3628 g → ℂ) := {f | ∃ k : ℕ, aux_sym_8435 (aux_sym_108 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ aux_sym_108 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ aux_sym_108 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def complexDef_17 : Prop := ∀ g (𝔥 : Lie g) τ₀, aux_sym_7570 𝔥 τ₀ → (∀ f, aux_sym_8435 (aux_sym_108 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ aux_sym_108 𝔥}) ∧
  ∀ (ι : Type) (f : ι → aux_sym_3628 g → ℂ), (∀ i, aux_sym_8435 (aux_sym_108 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ aux_sym_108 𝔥, aux_decl_268 τ ≤ R → ‖f i τ‖ ≤ u i) →
      aux_sym_8435 (aux_sym_108 𝔥) fun τ => ∑' i, f i τ
def auxDef_11677 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j ν, AuxStruct249 𝔥 a j ν → ∀ Γ W,
  aux_sym_223 (aux_sym_108 𝔥) (subgroupComplexNormDef 𝔥 a j ν Γ) W ↔ aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4913 𝔥) W ∧ aux_decl_279 a Γ W = W
def auxDef_3304 : Prop := complexDef_17 → auxDef_11677
def auxDef_13782 : Prop := ∀ g (𝔥 : Lie g) τ₀, aux_sym_7570 𝔥 τ₀ →
  aux_sym_2482 𝔥 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4913 𝔥) W ∧ aux_decl_279 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) Γ W = W
def aux_decl_889 : Prop := auxDef_8036 → auxDef_11677 → auxDef_13782
def aux_sym_5238 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j w, aux_sym_2482 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → aux_sym_9078.F.AuxStruct322 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) ∧ ∀ τ ∈ aux_sym_108 𝔥,
    AuxNs6434 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (AuxNs5216 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (aux_sym_5355 𝔥 τ)
def auxDef_8430 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) j ν, AuxStruct249 𝔥 a j ν → aux_sym_10647 𝔥 a →
  ∀ τ ∈ aux_sym_108 𝔥, AuxNs6434 (aux_sym_108 𝔥) (subgroupComplexNormDef 𝔥 a j ν ⊤) (AuxNs5216 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (aux_sym_5355 𝔥 τ)
def auxDef_6071 : Prop := auxDef_11677 → auxDef_13782 → aux_sym_5238 → auxDef_8430

namespace aux_sym_280
variable {n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ} (c : aux_sym_280 L J₀ g m)
def aux_sym_7793 (R : Type) [Field R] (x : Fin n → R) : AuxNs196 g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def aux_sym_180 (x : Fin n → ℝ) : AuxNs196 g ℝ := (2 : ℝ) • c.aux_sym_7793 ℝ x + ∑ k, c.t k • toR (c.z k)
def aux_sym_260 : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def aux_sym_9773 (τ : aux_sym_3628 g) (x : Fin n → ℝ) : Prop := τ ∈ aux_sym_108 c.aux_sym_260 ∧ aux_sym_9078.aux_sym_822 τ = c.aux_sym_180 x
def AuxStruct247 {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → aux_sym_3628 g → aux_sym_3628 g) : Prop := ∀ γ τ x, c.aux_sym_9773 τ x → c.aux_sym_9773 (a γ τ) (aux_sym_6671.aux_sym_47 γ.1 x)
end aux_sym_280
def AuxNs366 (P : ∀ {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}, aux_sym_280 L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : MatrixSumStruct n) J₀ (c : aux_sym_280 L J₀ g m), J₀ ∈ aux_sym_8060 L → P c

def auxDef_3558 : Prop := AuxNs366 fun {_ n m L J₀} c => aux_sym_7570 c.aux_sym_260 c.τ₀ ∧ c.aux_sym_9773 c.τ₀ J₀ ∧ aux_sym_3558 L J₀ = aux_sym_5355 c.aux_sym_260 c.τ₀ ∧ (aux_sym_9261 L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.aux_sym_260 ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.aux_sym_7793 ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.aux_sym_7793 R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.aux_sym_7793 R (ad L R x *ᵥ y) = c.aux_sym_7793 R x * c.aux_sym_7793 R y - c.aux_sym_7793 R y * c.aux_sym_7793 R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ aux_sym_9261 L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * aux_sym_9261 L R + aux_sym_9261 L R * ad L R x = 0
def auxDef_2992 : Prop := AuxNs366 fun {_ _ _ L J₀} c => ∀ τ ∈ aux_sym_108 c.aux_sym_260, ∃ x ∈ aux_sym_94 L J₀, c.aux_sym_9773 τ x
def auxDef_3747 : Prop := AuxNs366 fun {_ _ _ L J₀} c => ∀ x ∈ aux_sym_94 L J₀, ∃ τ, c.aux_sym_9773 τ x
def auxDef_12162 : Prop := AuxNs366 fun {g _ _ L J₀} c => ∃ (B : aux_sym_3628 g → aux_sym_2504 L J₀) (T : aux_sym_2504 L J₀ → Fin g → Fin g → ℂ) (d : aux_sym_2504 L J₀ → ℂ),
  (∀ p q, aux_sym_8435 (aux_sym_108 c.aux_sym_260) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, AuxNs564 L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, AuxNs564 L J₀ x F} ∧ ∀ τ x, c.aux_sym_9773 τ x → AuxNs564 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B c.τ₀) ∧
    ∀ F, AuxNs564 L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def aux_sym_3030 : Prop := AuxNs366 fun {g _ _ L J₀} c => ∀ B : aux_sym_3628 g → aux_sym_2504 L J₀, (∀ τ x, c.aux_sym_9773 τ x → AuxNs564 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B c.τ₀)) →
  aux_sym_4414 c.aux_sym_260 fun τ => ‖((of (B τ))ᴴ * aux_sym_9261 L ℂ * of (B τ)).det‖
def subgroupDef_12 : Prop := AuxNs366 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → aux_sym_3628 g → aux_sym_3628 g),
  (∀ γ ∈ Γ, auxDef_4889 L J₀ γ) → c.AuxStruct247 a → aux_sym_10408 c.aux_sym_260 a ∧ {γ | ∀ τ ∈ aux_sym_108 c.aux_sym_260, a γ τ = τ}.Finite
def auxDef_14185 : Prop := AuxNs366 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → aux_sym_3628 g → aux_sym_3628 g),
  AuxNs326 L J₀ Γ → c.AuxStruct247 a → aux_sym_10647 c.aux_sym_260 a
def auxDef_4074 : Prop := AuxNs366 fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.aux_sym_260, ∀ τ x, c.aux_sym_9773 τ x → (τ ∈ aux_sym_108 𝔨 ↔ x ∈ aux_sym_6671.aux_sym_108 L J₀ U)) ∧
  (∀ 𝔨 ≤ c.aux_sym_260, (aux_sym_108 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.aux_sym_9773 τ x → (τ ∈ aux_sym_108 𝔨 ↔ x ∈ aux_sym_6671.aux_sym_108 L J₀ U)) ∧
  ∀ γ, auxDef_4889 L J₀ γ → ∃ (φ : c.aux_sym_260 ≃ₗ⁅ℚ⁆ c.aux_sym_260) (ψ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ), (∀ A : c.aux_sym_260, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.aux_sym_180 (aux_sym_6671.aux_sym_47 γ x) = ψ (c.aux_sym_180 x)
def auxDef_13864 : Prop := complexDef_17 → auxDef_8430 → auxDef_3558 → auxDef_2992 → auxDef_3747 → auxDef_12162 → aux_sym_3030 → subgroupDef_12 → auxDef_14185 → auxDef_4074 → auxDef_11364

end aux_sym_2281
