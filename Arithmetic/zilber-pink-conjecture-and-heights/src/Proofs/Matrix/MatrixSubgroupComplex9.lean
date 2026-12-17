import Proofs.MvPolynomial.MvpolyRingHomComplex14
import Proofs.MvPolynomial.MvpolyPolyMatrix162

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_decl_957 auxDef_11244)
open aux_sym_3620 (AuxNs6792)
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_4243)

section
variable {n : ℕ} (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (Γ : Subgroup (aux_sym_5527 n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (aux_sym_1043 : Set P → Prop) (σ : aux_sym_3583 n ℂ → P)
def aux_decl_279 (W : Set (aux_sym_3583 n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, aux_sym_5591 (Θ (σ μ)) (Θ p)}
structure aux_sym_3340 : Prop where
  mem : Set.MapsTo σ (aux_sym_94 D μ₀) X
  sep : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, aux_sym_5591 (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  aux_sym_6591 : (∀ S, AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S → aux_sym_1043 (aux_decl_279 X Θ σ S)) ∧
    ∀ Z ⊆ aux_decl_279 X Θ σ (aux_sym_94 D μ₀), aux_sym_1043 Z → ∃ S, AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S ∧ Z = aux_decl_279 X Θ σ S
def aux_sym_10647 (c : ℕ → ℕ) : Prop := ∀ δ V, AuxNs200 D.aux_decl_417 μ₀ Γ δ V → AuxNs6792 X Θ Set.univ (c δ) (aux_decl_279 X Θ σ V)
def aux_sym_10408 (c : ℕ → ℕ) : Prop := ∀ δ Z, AuxNs6792 X Θ Set.univ δ Z → AuxNs200 D.aux_decl_417 μ₀ Γ (c δ) {μ ∈ aux_sym_94 D μ₀ | σ μ ∈ Z}
def auxDef_5357 : Prop := ∀ x ∈ aux_sym_8744 D.L D.w ℚ 0, (∀ v ∈ aux_sym_8744 D.L D.w ℚ 1 ∪ aux_sym_8744 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def complexCardDef_2 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 aux_sym_1043 σ b (c c' : ℕ → ℕ), AuxNs1671.AuxNs326 D μ₀ Γ →
  aux_sym_9078.F.AuxNs400 X Θ 𝒯 → aux_sym_9078.F.auxDef_10868 X (aux_sym_4243 Θ) aux_sym_1043 → aux_sym_3340 D μ₀ Γ X Θ aux_sym_1043 σ → aux_sym_6058 b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  aux_sym_10647 D μ₀ Γ X Θ σ c → aux_sym_10408 D μ₀ Γ X Θ σ c → auxDef_3351 X Θ aux_sym_1043 c' → AuxNs6479 D.aux_decl_417 μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def auxDef_3621 : Prop := auxDef_1665 fun _ D μ₀ _ r B _ e M _ _ Θ Γ => aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) ∧ aux_sym_3340 D μ₀ Γ (B.X r) Θ (aux_sym_1043 M ⊥) e.σ ∧
  ∀ c, aux_sym_5792 e Θ M Γ c → aux_sym_10647 D μ₀ Γ (B.X r) Θ e.σ c ∧ aux_sym_10408 D μ₀ Γ (B.X r) Θ e.σ c
def auxDef_12482 : Prop := auxDef_369 → auxDef_6233 → auxDef_14198 → complexDef_656 → complexCardDef_2 → auxDef_3621 → auxDef_6004 → auxDef_13616 → auxDef_1155 → ∀ S, auxDef_8754 S → subgroupDef_27
def auxDef_3325 (F : ℕ → ℕ) (S : aux_sym_10109) : Prop := ∀ g r M R (B : AuxNs6218 g), AuxNs893.AuxNs34 9 g M → AuxNs893.aux_sym_9622 g r M R → aux_sym_8460 B R →
  auxDef_3351 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) (aux_sym_1043 M ⊥) fun δ => F (δ + R)
def auxDef_6071 : Prop := complexDef_563 → complexCardDef_2 → auxDef_3621 → auxDef_6004 → auxDef_13616 → ∀ F S, aux_decl_957 F → (∀ R, aux_sym_6058 R → F R ≤ ack 23 R) → aux_sym_4729.AuxNs3439 F S →
  auxDef_9501 F → auxDef_13947 F → auxDef_10464 F S → auxDef_3325 F S → auxDef_3690

section
variable {n g r g' : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) (τ : aux_sym_3583 B.D.n ℝ → aux_sym_3628 g')
def aux_sym_178 (μ : aux_sym_3583 n ℂ) : aux_sym_3628 ((g + g') + (r + 0)) := aux_sym_2832.aux_sym_2836 (e.σ μ).1 (show aux_sym_3628 (g' + 0) from τ (e.σ μ).2)
def aux_sym_1288 (M : ℕ) (Γ : Subgroup (aux_sym_5527 n)) : Prop := AuxNs1671.AuxNs326 D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ, ∃ δ' ∈ aux_sym_9078.aux_sym_472 g' M, aux_sym_4729.B.aux_decl_789 τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def auxDef_9744 (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) (_ : AuxNs79 D μ₀ r B 𝔲) (g' : ℕ),
    (aux_sym_3583 B.D.n ℝ → aux_sym_3628 g') → ℕ → ℕ → Prop) : Prop :=
  auxDef_9058 fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : aux_sym_2281.aux_sym_280 B.D.L B.D.y₀ g' m) τ q M R, aux_sym_4141 e R → auxDef_11244 c R → aux_sym_4729.B.aux_sym_10258 c τ → 0 < q → q ≤ R →
    aux_sym_4729.B.AuxNs5827 c q → AuxNs893.AuxNs34 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def auxDef_10081 : Prop := auxDef_9058 fun _ D _ g _ B _ e => auxDef_5357 D → ∀ R, aux_sym_4141 e R → ∃ (m : ℕ) (c : aux_sym_2281.aux_sym_280 B.D.L B.D.y₀ g m), auxDef_11244 c (F R)
def auxDef_11598 : Prop := auxDef_9744 fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, aux_sym_1288 e τ M Γ ∧ AuxNs73 D μ₀ Γ (F (R + M)) ∧
  aux_sym_3340 D μ₀ Γ (aux_sym_2832.aux_sym_10858 (g + g') (r + 0)) (aux_sym_2832.co M) (aux_sym_2832.aux_sym_604.AuxNs576 M) (aux_sym_178 e τ)
def auxDef_12097 : Prop := auxDef_9744 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, aux_sym_1288 e τ M Γ →
  aux_sym_10408 D μ₀ Γ (aux_sym_2832.aux_sym_10858 (g + g') (r + 0)) (aux_sym_2832.co M) (aux_sym_178 e τ) fun δ => F (δ + R + M)
def auxDef_6101 : Prop := auxDef_9744 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, aux_sym_1288 e τ M Γ → aux_sym_3340 D μ₀ Γ (aux_sym_2832.aux_sym_10858 (g + g') (r + 0)) (aux_sym_2832.co M) (aux_sym_2832.aux_sym_604.AuxNs576 M) (aux_sym_178 e τ) →
  aux_sym_10647 D μ₀ Γ (aux_sym_2832.aux_sym_10858 (g + g') (r + 0)) (aux_sym_2832.co M) (aux_sym_178 e τ) fun δ => F (δ + R + M)
def auxDef_12655 : Prop := complexCardDef_2 → auxDef_6004 → auxDef_13616 → aux_sym_4729.B.auxDef_4466 → aux_sym_2832.aux_sym_604.auxDef_3406 → ∀ F, AuxStruct114 F → (∀ R, aux_sym_6058 R → F R ≤ ack 11 R) →
  auxDef_9501 F → auxDef_10081 F → auxDef_11598 F → auxDef_12097 F → auxDef_6101 F → subgroupComplexDef_6
end AuxNs5875
