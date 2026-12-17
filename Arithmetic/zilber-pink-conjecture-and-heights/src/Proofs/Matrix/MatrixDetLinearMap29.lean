import Proofs.Convex.ConvexMatrixDetDefs2
import Proofs.Matrix.MatrixComplexFilterDefs3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix Complex aux_sym_6671
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_5458 aux_sym_345 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_10858 aux_sym_9323 aux_sym_358 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_13342 : Prop := aux_sym_2832.aux_sym_9184 fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (Γ : Subgroup (aux_sym_5527 n)) (ε : aux_sym_3628 (g + r) → aux_sym_3583 n ℂ),
  μ₀ ∈ aux_sym_8060 D ∧ AuxNs326 D μ₀ Γ ∧ Set.BijOn ε (aux_sym_10858 g r) (aux_sym_94 D μ₀) ∧ aux_sym_3558 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T)) ∧
  (∀ W ⊆ aux_sym_10858 g r, aux_sym_2832.aux_sym_223 (aux_sym_10858 g r) 𝒟.aux_sym_4243 W ↔ aux_sym_2832.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.aux_sym_1043 S → S ⊆ aux_sym_10858 g r ∧ AuxNs5216 D μ₀ Γ (ε '' S)) ∧ ∀ S', AuxNs5216 D μ₀ Γ S' → ∃ S, 𝒟.aux_sym_1043 S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : aux_sym_2832.Sub r) (D : aux_sym_2482 n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ)
structure aux_sym_5800 : Prop where
  inj : Function.Injective ρ
  aux_sym_4391 : ∀ A, aux_sym_2832.auxDef_2505 A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = aux_sym_7755 b) ↔ ∃ B, ρ x = aux_sym_345 B
  aux_sym_1028 : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -aux_sym_2832.aux_sym_237 g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ aux_sym_2832.aux_decl_215 g 𝔲
def aux_sym_332 (K : Type) [Field K] : aux_sym_3583 n K →ₗ[K] AuxNs196 (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def aux_sym_6738 (T : aux_sym_3628 (g + r)) (μ : aux_sym_3583 n ℂ) : Prop := T ∈ aux_sym_10858 g r ∧ aux_sym_2832.aux_sym_8744 T = (2 * I) • aux_sym_332 ρ ℂ μ
def aux_sym_7833 (K : Type) [Field K] (p : AuxNs196 (g + r) K) (a : aux_sym_5046 n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, aux_sym_332 ρ K (a *ᵥ x) * p = p * aux_sym_332 ρ K x
def aux_sym_7606 (Λ : Subgroup (aux_sym_5458 (g + r))) (Γ : Subgroup (aux_sym_5527 n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, aux_sym_7833 ρ ℚ (aux_sym_345 β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, aux_sym_7833 ρ ℚ (aux_sym_345 β.1) (γ.1.map Int.cast)
end
def auxDef_5044 (Q : ∀ {n g r : ℕ}, aux_sym_2832.Sub r → aux_sym_2482 n → (aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) → aux_sym_3628 (g + r) → aux_sym_3583 n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, aux_sym_5800 𝔲 D ρ → aux_sym_6738 ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def auxDef_8773 : Prop := ∀ g r (𝔲 : aux_sym_2832.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : aux_sym_2482 n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ), aux_sym_5800 𝔲 D ρ
def aux_sym_8415 : Prop := ∀ n g r (𝔲 : aux_sym_2832.Sub r) (D : aux_sym_2482 n) (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ), aux_sym_5800 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (aux_sym_332 ρ K) ∧
    (∀ A, (∃ x, aux_sym_332 ρ K x = A) ↔ ∃ c a v S, aux_sym_9078.aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_2832.aux_sym_241 c a v S) ∧
    (∀ x y, aux_sym_332 ρ K (ad D.L K x *ᵥ y) = aux_sym_332 ρ K x * aux_sym_332 ρ K y - aux_sym_332 ρ K y * aux_sym_332 ρ K x) ∧
    (∀ x, x ∈ aux_sym_8744 D.L D.w K 0 ↔ ∃ c a, aux_sym_332 ρ K x = aux_sym_2832.aux_sym_241 c a 0 0) ∧ (∀ x, x ∈ aux_sym_8744 D.L D.w K 1 ↔ ∃ v, aux_sym_332 ρ K x = aux_sym_2832.aux_sym_241 0 0 v 0) ∧
    ∀ x, x ∈ aux_sym_8744 D.L D.w K 2 ↔ ∃ S, aux_sym_332 ρ K x = aux_sym_2832.aux_sym_241 0 0 0 S
def auxDef_2992 : Prop := auxDef_5044 fun _ D ρ _ μ₀ => μ₀ ∈ aux_sym_8060 D ∧ ∀ μ, μ ∈ aux_sym_94 D μ₀ ↔ ∃ T, aux_sym_6738 ρ T μ
def auxDef_13247 : Prop := auxDef_5044 fun _ D ρ T₀ μ₀ => (∀ p a, aux_sym_7833 ρ ℝ p a → auxDef_4889 D μ₀ a) ∧
  (∀ T μ, aux_sym_6738 ρ T μ → (aux_sym_9323 T).map im = (aux_sym_9323 T₀).map im → ∃ p a, aux_sym_7833 ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, auxDef_4889 D μ₀ a → ∀ T μ T', aux_sym_6738 ρ T μ → aux_sym_6738 ρ T' (a.map ofReal *ᵥ μ) → (aux_sym_9323 T').map im = (aux_sym_9323 T).map im
def auxDef_12049 : Prop := auxDef_5044 fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (aux_sym_5458 (g + r)), (∀ β ∈ Λ, aux_sym_2832.AuxNs3229 β) →
  (∃ G : Finset (aux_sym_5458 (g + r)), ∀ β, aux_sym_2832.AuxNs3229 β → ∃ β' ∈ G, aux_sym_2832.AuxNs3229 β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, AuxNs326 D μ₀ Γ ∧ aux_sym_7606 ρ Λ Γ
def matrixDetLinearMapDef_4 : Prop := ∀ (G N : ℕ) (l : aux_sym_3628 G →ₗ[ℂ] aux_sym_3583 N ℂ) (l' : aux_sym_3583 N ℂ →ₗ[ℂ] aux_sym_3628 G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : aux_sym_3628 G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : aux_sym_3628 G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def auxDef_6409 : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ‖aux_sym_9078.aux_sym_9136 M τ‖ ≤ C * (1 + ∑ i, ∑ j, |aux_sym_9078.aux_sym_822 τ i j|) ^ N
def auxDef_12162 : Prop := auxDef_5044 fun {n g r} _ D ρ _ μ₀ => aux_sym_3558 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : aux_sym_3628 (g + r) → aux_sym_2504 D μ₀) (t : aux_sym_2504 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, aux_sym_6738 ρ T μ → AuxNs564 D μ₀ μ (B T) ∧ (∀ F, AuxNs564 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : aux_sym_5046 n ℂ) T', aux_sym_7833 ρ ℂ p a → aux_sym_6738 ρ T' (a *ᵥ μ) → ∃ (d : aux_sym_3628 (g + r)) (y : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ), p * aux_sym_1179 T = aux_sym_1179 T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def auxDef_10322 (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : aux_sym_2832.Sub r), aux_sym_2482 n → (aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) → aux_sym_3583 n ℂ → Subgroup (aux_sym_5527 n) → Prop) : Prop :=
  auxDef_5044 fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, aux_sym_2832.aux_sym_8606 g M c 𝒯 → aux_sym_7606 ρ (aux_sym_2832.aux_sym_5353 g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def AuxNs335 : Prop := auxDef_10322 fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ aux_sym_4531 D μ₀ Γ,
  aux_sym_2832.aux_sym_223 (aux_sym_10858 g r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2832.co M)) {T | ∃ μ, aux_sym_6738 ρ T μ ∧ F μ = 0}
def aux_sym_2246 : Prop := auxDef_10322 fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲, ∀ f ∈ 𝒟.aux_sym_4243, ∃ F ∈ aux_sym_4913 D μ₀, ∀ T μ, aux_sym_6738 ρ T μ → F μ = f T
def auxDef_8563 : Prop := auxDef_10322 fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', aux_sym_6738 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T), aux_sym_6738 ρ T' μ')) ∧
  ∀ S', AuxNs5216 D μ₀ Γ S' ↔ ∃ 𝔥 T, aux_sym_2832.aux_sym_7570 𝔥 T ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T), aux_sym_6738 ρ T' μ}

end AuxNs1671.AuxNs31
