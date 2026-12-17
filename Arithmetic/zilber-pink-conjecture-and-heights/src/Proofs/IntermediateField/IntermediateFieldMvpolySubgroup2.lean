import Proofs.Complex.ComplexMod18
import Proofs.Convex.ConvexIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6415
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial AuxNs6211
open AuxNs6332 (aux_sym_10149 AuxNs283 AuxNs262 complex_aux_2 complexDef_2 AuxStruct68)
open AuxStruct23 (aux_sym_4778)

def AuxNs2654 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (w : ℕ) {m : ℕ} (η : aux_sym_3583 D.n ℝ → Fin m → ℂ) : Prop := aux_sym_6445.aux_sym_7591 D η ∧
  (∀ i, (η · i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w (η · i)) ∧ ∀ φ ∈ D.aux_sym_4913, aux_sym_4778 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def AuxNs21 {n r' : ℕ} (L : MatrixSumStruct n) (J : Fin n → ℝ) (Θ : Fin r' → aux_sym_2504 L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), MvpolyComplexCardStruct2 L J Θ Λ R ξ ∧ AuxNs400 L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, AuxNs30 R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ aux_sym_94 L J, ∀ x ∈ aux_decl_194 L J Θ {y}, (∀ P ∈ 𝒬, AuxNs283 P x = 0 ∨ AuxNs283 P x ∈ aux_decl_194 L J θ {y}) ∧ ∃ P ∈ 𝒬, AuxNs283 P x ≠ 0

def complexDef_381 : Prop := ∀ (D : AuxStruct54) M w d, ∀ Γ ≤ D.aux_sym_5807 M, 3 ∣ M → Γ.relIndex (D.aux_sym_5807 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, aux_sym_10278.aux_sym_4509 D Γ 1 w (f · i)) → aux_sym_6445.aux_sym_7591 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.aux_sym_4913, aux_sym_4778 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.aux_sym_5807 M, β ∉ Γ → f (aux_sym_47 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ), ∃ o, aux_sym_8690 D M w u Γ o ∧ AuxNs2654 D Γ w (u · o)
def auxDef_2703 : Prop := auxDef_9744 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, aux_sym_6058 b → D.n + r + j + N + m ≤ b → subgroupDef_26 D M b →
  aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ) → aux_sym_8690 D M (k * j) u Γ o → AuxNs2654 D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    AuxNs30 (A 20 b) Φ ∧ aux_sym_8690 D M (k * j) u' Γ o' ∧ aux_sym_9773 Φ D u' θ j ∧ AuxNs2654 D Γ (k * j) (u' · o')
def complexDef_13 : Prop := auxDef_9744 fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → aux_sym_8690 D M (k * j) u Γ o → AuxNs2654 D Γ (k * j) (u · o) →
  ∀ c : aux_sym_298.AuxStruct68 D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ complex_aux_2 c.Ω (fun v => u (c.pt v) o) ∧ complexDef_2 c.Ω fun v => u (c.pt v) o
def complexNormCardDef : Prop := auxDef_9744 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.aux_sym_5807 M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  aux_sym_6058 R → s + k * j ≤ R → AuxNs2654 D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → MvpolyComplexCardStruct2 D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ AuxStruct68 D η θ' Θ 1 l a ∧ AuxNs262 D.X η (fun y => AuxNs283 a (η y)) ∧ aux_sym_7604 (A 9 R) (· ∈ aux_sym_10149 D.X fun y => AuxNs283 a (η y)) ∧
      AuxNs262 D.X (fun y => aux_sym_529 𝒯 1 (θ y) Fin.elim0) Θ
def complexDef_301 : Prop := auxDef_9744 fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, aux_sym_6058 b → r + j + m ≤ b → aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ) →
  AuxNs30 b Φ → aux_sym_8690 D M (k * j) u Γ o → aux_sym_9773 Φ D u θ j → aux_sym_7604 (A 9 b) (complexDef_366 D.X (u · o) fun y => aux_sym_529 𝒯 1 (θ y) Fin.elim0)
def complexCardDef_8 : Prop := ∀ (D : AuxStruct54) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, AuxStruct68 D (κ := κ) (r := r) η θ' Θ k l a →
  aux_sym_6058 b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, AuxNs30 b (a m)) → aux_sym_7604 b (complexDef_366 D.X η Z) → aux_sym_7604 (A 9 b) (complexDef_366 D.X Θ Z)
def auxDef_1129 : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, aux_sym_6058 b →
  Fintype.card ι + Fintype.card κ ≤ b → aux_sym_7604 b (complexDef_366 X Θ Z) → AuxNs262 X Z Θ → ∀ x ∈ aux_sym_10149 X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, AuxNs30 (A 20 b) (P i)) ∧
    AuxNs283 P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, AuxNs283 P (s • Θ y) = t • Z y
def aux_sym_2533 : Prop := ∀ b, aux_sym_6058 b → ∃ ξ, (∀ z : ℂ, aux_sym_1701 b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : MatrixSumStruct n) J r (θ : Fin r → aux_sym_2504 L J → ℂ) Γ ζ, MvpolyComplexCardStruct2 L J θ Γ b ζ → MvpolyComplexCardStruct2 L J θ Γ (A 9 b) ξ
def aux_sym_7009 : Prop := AuxNs366 fun L J M s => ∀ Γ, AuxNs73 L J Γ s → ∀ r (Θ : Fin r → aux_sym_2504 L J → ℂ) ζ, MvpolyComplexCardStruct2 L J Θ (Γ ⊓ aux_sym_5807 L J M) s ζ →
  ∃ R < aux_sym_10288 s, s ≤ R ∧ aux_sym_6058 R ∧ AuxNs21 L J Θ (Γ ⊓ aux_sym_5807 L J M) M R
def auxDef_2594 : Prop := auxDef_6410 → aux_sym_8754 → auxDef_9754 → complexDef_479 → complexDef_381 → auxDef_2703 → complexDef_13 → complexNormCardDef → complexDef_301 → complexCardDef_8 → auxDef_1129 → aux_sym_2533 → ∀ F, AuxStruct123 F → aux_sym_6445.auxDef_12427 F → aux_sym_7009
def auxDef_5734 : Prop := AuxNs4361 → aux_sym_7009 → AuxNs896 → complexDef_559

end aux_sym_4729.AuxNs6415
