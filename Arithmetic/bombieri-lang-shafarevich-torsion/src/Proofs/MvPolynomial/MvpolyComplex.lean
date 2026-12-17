import Proofs.MvPolynomial.MvpolyPolyLinearMap
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs378
open MvPolynomial AuxNs5946 aux_sym_10601.A aux_sym_4970.AuxStruct245
def aux_sym_9950 (Γ : AuxStruct232) {N d : Γ.α → ℕ} (f : ∀ a, AuxNs1847 ℂ (N a) (d a)) : Prop := aux_sym_4937 Γ N ∧ aux_sym_4937 Γ d ∧ aux_sym_3715 (Γ.aux_sym_9982 fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def auxDef_5456 : Prop := AuxStruct41 → auxDef_11751 fun Γ ι _ _ => ∀ n, aux_sym_4937 Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ m, aux_sym_4937 Δ m → aux_sym_4950 Δ fun b => Φ (σ b) (m b)) → aux_sym_4950 Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, aux_decl_845 (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → aux_sym_360 (ι a)) → Prop), aux_sym_6522 Γ κ →
    (∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → aux_sym_360 (ι (σ b)), (aux_sym_3715 (Δ.aux_sym_9982 fun b => κ (σ b)) fun z => P z.1 z.2) → aux_sym_4950 Δ fun b => Φ (σ b) (P b)) →
      aux_sym_4950 Γ fun a => ∃ P : κ a → aux_sym_360 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), AuxStruct23 Γ U → (∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), AuxStruct23 Δ S → aux_sym_4950 Δ fun b => Φ (σ b) (S b)) →
    aux_sym_4950 Γ fun a => ∃ S, aux_sym_8737 (n a) (U a) S ∧ Φ a S
def auxDef_3535 : Prop := AuxStruct41 → (∀ Γ n F, aux_sym_4937 Γ n → aux_sym_2464 Γ F → aux_sym_4950 Γ fun a => AuxNs32 (n a) (F a)) ∧ (auxDef_11751 fun Γ ι _ _ => ∀ n (P : ∀ a, aux_sym_360 (ι a)), aux_sym_4937 Γ n → aux_sym_3715 Γ P →
    (aux_sym_4950 Γ fun a => P a = 0) ∧ (aux_sym_4950 Γ fun a => mvpolyCoeffDef_2 (n a) (P a)) ∧ aux_sym_4950 Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (aux_sym_3628 (N a))), aux_sym_4937 Γ n → aux_sym_4937 Γ N → AuxStruct23 Γ Z → (aux_sym_4950 Γ fun a => AuxNs302 (n a) (Z a)) ∧ AuxStruct23 Γ fun a => aux_decl_443 (n a) (Z a)) ∧
  ∀ k N (Y : Set (aux_sym_3628 N)), N ≤ k → AuxNs302 k Y → aux_sym_8737 ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def complexDef_437 : Prop := AuxStruct41 → ∀ (Γ : AuxStruct232) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, AuxNs1847 ℂ (N a) (d a) → Prop, aux_sym_4937 Γ N → aux_sym_4937 Γ d →
    (∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ f : ∀ b, AuxNs1847 ℂ (N (σ b)) (d (σ b)), aux_sym_9950 Δ f → aux_sym_4950 Δ fun b => Φ (σ b) (f b)) → aux_sym_4950 Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, AuxNs1847 ℂ (N a) (d a), aux_sym_9950 Γ f → (∀ Δ σ, aux_sym_328 Γ Δ σ → aux_sym_9950 Δ fun b => f (σ b)) ∧ ∀ n, aux_sym_4937 Γ n →
    (∀ x, aux_sym_3583 Γ x → aux_sym_3583 Γ fun a => (f a).aux_sym_387^[n a] (x a)) ∧ (AuxStruct23 Γ fun a => auxDef_2422 (f a) (n a)) ∧ (aux_sym_4950 Γ fun a => auxDef_9530 (n a) (f a)) ∧ aux_sym_4950 Γ fun a => AuxNs3319 (n a) (f a)
def complexDef_40 : Prop := AuxStruct41 → (auxDef_11751 fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), aux_sym_4937 Γ n → AuxStruct23 Γ U → AuxStruct23 Γ Z → (aux_sym_4950 Γ fun a => aux_sym_8737 (n a) (U a) (Z a)) ∧ aux_sym_4950 Γ fun a => auxDef_5201 (n a) (Z a)) ∧
  ∀ Γ n N M, aux_sym_4937 Γ n → aux_sym_4937 Γ N → aux_sym_4937 Γ M → (∀ Z : ∀ a, Set (aux_sym_3628 (N a)), AuxStruct23 Γ Z → aux_sym_4950 Γ fun a => aux_sym_8656 (n a) (Z a)) ∧ (AuxStruct23 Γ fun a => aux_sym_1882 ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (aux_sym_10649 (N a) (M a)), AuxStruct23 Γ Z → aux_sym_4950 Γ fun a => aux_sym_1942 (n a) (Z a)
def auxDef_9058 (Φ : ∀ (Γ : AuxStruct232) {N d : Γ.α → ℕ}, (∀ a, AuxNs1847 ℂ (N a) (d a)) → (∀ a, Set (aux_sym_3628 (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  AuxStruct41 → ∀ (Γ : AuxStruct232) (N d : Γ.α → ℕ) (f : ∀ a, AuxNs1847 ℂ (N a) (d a)) Z n, aux_sym_9950 Γ f → AuxStruct23 Γ Z → aux_sym_4937 Γ n → Φ Γ f Z n
def auxDef_11701 : Prop := auxDef_9058 fun Γ _ _ f Z n => aux_sym_4950 Γ fun a => mvpolyComplexEvalDef_24 (n a) (f a) (Z a)
def auxDef_3933 : Prop := auxDef_9058 fun Γ _ _ f Z n => (aux_sym_4950 Γ fun a => aux_sym_10453 (n a) (f a) (Z a)) ∧ aux_sym_4950 Γ fun a => aux_sym_3254 (n a) (f a) (Z a)
def complexDef_414 : Prop := AuxStruct41 → auxDef_11751 fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), aux_sym_4937 Γ n → aux_sym_4937 Γ Λ → aux_sym_3583 Γ y → aux_sym_4950 Γ fun a => AuxNs3832 (n a) (Λ a) (y a)
def AuxNs4243 : Prop := AuxStruct41 → aux_sym_10825 ∧ AuxNs222
end aux_sym_4970.AuxNs378
