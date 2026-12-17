import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyMatrixFinrank21

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
open W (aux_decl_190 aux_sym_816 matrixDef_334 AuxNs79 AuxNs292)
open aux_sym_10278 (aux_sym_4509 AuxNs5727)

def aux_sym_5085 {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def aux_sym_4818 (D : AuxStruct54) {κ : Type} [Fintype κ] (M w : ℕ) (s : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := (∀ i, D.AuxStruct153 M w (s · i)) ∧
  ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def aux_sym_178 {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def matrixComplexCompactDef : Prop := ∀ (D : AuxStruct54) M w (κ : Type) [Fintype κ] (s : aux_sym_3583 D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → aux_sym_4818 D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (aux_decl_190 D + 1)) κ ℂ, AuxNs292 D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → aux_sym_5085 D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, aux_sym_5591 (s x) p
def auxDef_4894 : Prop := auxDef_369 → aux_sym_7188.mvpolyIdealComplexDef_3 → aux_sym_7188.complexDef_243 → aux_sym_6529.matrixComplexNormDef_4 → matrixComplexCompactDef
def complexNormDef_24 : Prop := ∀ (D : AuxStruct54) k (κ : Type) [Fintype κ] (u : aux_sym_3583 D.n ℝ → κ → ℂ), aux_sym_9049 D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def auxDef_4711 : Prop := auxDef_369 → aux_sym_6529.matrixComplexNormDef_4 → complexNormDef_24
def auxDef_6581 : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, aux_sym_6058 R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, aux_sym_1633 R (s y)) →
  aux_sym_7604 (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def matrixComplexCardDef : Prop := ∀ (D : AuxStruct54) Γ k (κ : Type) [Fintype κ] (s : aux_sym_3583 D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, aux_sym_6058 R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ aux_decl_190 D * (aux_decl_190 D + 1) ^ aux_decl_190 D ≤ d → (∀ i, aux_sym_4509 D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, aux_sym_4509 D Γ 1 k (f · i)) → aux_sym_7591 D f → n ≤ Δ * (k + 1) ^ aux_decl_190 D) →
  (∃ L : Matrix (Fin (aux_decl_190 D + 1)) κ ℂ, AuxNs292 D.X fun y => L *ᵥ s y) → (∀ y ∈ S, aux_sym_1633 R (s y)) →
  (∀ j ≤ d, ∀ f, aux_sym_4509 D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → aux_sym_7604 (A 1 R) (aux_sym_5085 D.X s)
def auxDef_12206 : Prop := aux_sym_7188.complexDef_243 → mvpolyComplexEvalDef_25 → matrixComplexCardDef
def complexDef_91 : Prop := ∀ (D : AuxStruct54) α N, D.AuxNs199 D α → matrixDef_334 N α → matrixDef_334 N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.AuxStruct153 M k f → (D.AuxStruct153 (M * q) k fun y => j y ^ k * f (aux_sym_816 α y)) ∧ ∃ g, D.AuxStruct153 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aux_sym_816 α y)
def auxDef_5700 : Prop := aux_sym_10278.aux_sym_8323 → aux_sym_10278.aux_sym_10769 → complexDef_91
def auxDef_13979 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.aux_sym_5807 3, p.2 = aux_sym_47 γ p.1 → γ = 1
def auxDef_5363 : Prop := Lie.aux_sym_8163 → auxDef_13979
def complexEventuallyNhdsDef_19 : Prop := ∀ (D : AuxStruct54) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, AuxNs79 D M w z Δ →
  AuxNs79 D M₁ w₁ z₁ Δ₁ → aux_sym_7106 D y α → M ∣ M₁ → aux_sym_4818 D M₁ w z' → (∀ x ∈ D.X, aux_sym_5591 (z (aux_sym_816 α x)) (z' x)) →
  aux_sym_4818 D M₁ (w₁ + (w + w)) (fun x => aux_sym_178 (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, aux_sym_5591 (z₁ y) p₁ → aux_sym_5591 (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    aux_sym_5085 D.X (fun x => aux_sym_178 (z₁ x) (z x) (z' x)) (aux_sym_178 q.1 q.2 q.2) → aux_sym_5591 (z₁ y) q.1 ∧ aux_sym_5591 (z y) q.2
def auxDef_5727 : Prop := aux_sym_7188.complexDef_243 → aux_sym_10278.auxDef_144 → matrixComplexCompactDef → auxDef_13979 → complexEventuallyNhdsDef_19
def auxDef_11969 : Prop := aux_sym_9078.F.auxDef_11238 → aux_sym_10278.auxDef_144 → AuxNs3181 (A 20)
def auxDef_2624 : Prop := aux_sym_7188.complexDef_243 → aux_sym_10278.auxDef_144 → auxDef_388 → complexDef_605 → matrixComplexCompactDef → matrixComplexCardDef → complexDef_91 → complexEventuallyNhdsDef_19 → AuxNs3181 (A 20) → ∀ F, AuxStruct114 F → auxDef_3520 F

end aux_sym_4729.aux_sym_6445
