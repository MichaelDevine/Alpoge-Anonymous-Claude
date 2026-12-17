import Proofs.MvPolynomial.MvpolyMatrixSubmodule51
import Proofs.Matrix.MatrixSubgroupComplex9

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_decl_957 aux_sym_7604)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
def AuxStruct245 {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := aux_sym_7604 R fun z => ∃ p ∈ W, aux_sym_5591 (Θ p) z
def aux_sym_3883 : Prop := ∀ (κ : Type) [Fintype κ] R, aux_sym_6058 R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), aux_sym_9507 R η → (∀ P ∈ 𝓔, aux_sym_1601 R P) →
    aux_sym_7604 (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, aux_sym_7604 R C → ∃ η, aux_sym_9507 (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, aux_sym_1601 (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def auxDef_11480 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → AuxNs1671.AuxNs326 D μ₀ Λ → AuxNs1671.AuxNs326 D μ₀ Γ →
  aux_sym_2832.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) V → aux_sym_2832.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D.aux_decl_417 μ₀ Λ) V ∧
    ∀ W, aux_sym_4123 D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, aux_sym_4123 D.aux_decl_417 μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def aux_sym_7695 : Prop := ∀ g r M R (B : AuxNs6218 g), AuxNs893.AuxNs34 9 g M → AuxNs893.aux_sym_9622 g r M R → aux_sym_8460 B R → let Θ := aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, aux_sym_7570 l x → AuxNs6218.aux_sym_1601 l R → AuxStruct245 Θ (F R) (aux_sym_1032 M (aux_sym_179 l x))) ∧ ∀ V, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 Θ) V → AuxStruct245 Θ R V →
    {W | aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) V W}.Finite ∧ {W | aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) V W → AuxStruct245 Θ (F R) W
def auxDef_12980 : Prop := complexDef_563 → aux_sym_10509 (fun F S => auxDef_14276 F S ∧ complexDef_620 F S ∧ auxDef_2178 F S) aux_sym_7695
def auxDef_4220 : Prop := auxDef_9058 fun n D μ₀ g r B _ e => ∀ R M Λ, aux_sym_4141 e R → AuxNs893.AuxNs34 9 g M → M ≤ R → e.subgroupDef_3 M Λ → ∀ μ₁ ∈ aux_sym_94 D μ₀, ∃ k ≤ F R,
  ∃ (χ : aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M) → aux_sym_3583 n ℚ) (f : _ → AuxNs1671.aux_sym_2504 D μ₀ → ℂ), (∀ i, aux_sym_4554 (F R) (χ i) ∧ AuxNs2025 D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, AuxNs564 D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M) (e.σ μ) i
def AuxNs4880 : Prop := auxDef_9058 fun _ _ _ g _ _ _ e => ∀ R N M Λ, aux_sym_4141 e R → AuxNs893.AuxNs34 9 g M → N * (F R).factorial ∣ M → e.subgroupDef_3 M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def auxDef_5043 : Prop := auxDef_9058 fun _ D μ₀ _ _ _ _ e => ∀ R (U : aux_sym_5898 _), aux_sym_4141 e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | aux_sym_4554 R x} → (aux_sym_108 D μ₀ U).Nonempty → AuxNs6218.aux_sym_1601 (e.aux_sym_6587 U) (F R)
def auxDef_3460 : Prop := aux_sym_3883 → auxDef_11480 → complexDef_563 → auxDef_3621 → ∀ F S, AuxStruct114 F → (∀ R, aux_sym_6058 R → F R ≤ ack 23 R) → aux_sym_4729.AuxNs3439 F S →
  auxDef_9501 F → auxDef_13947 F → auxDef_10464 F S → aux_sym_7695 F S → auxDef_4220 F S → AuxNs4880 F → auxDef_5043 F → AuxNs1028
end AuxNs5875.Q
