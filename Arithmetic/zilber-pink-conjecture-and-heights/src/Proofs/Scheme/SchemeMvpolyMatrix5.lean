import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix MvPolynomial aux_sym_6671.AuxStruct23
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 AuxNs400)
open aux_sym_6671.aux_sym_10665 (aux_sym_5701)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def AuxNs200 (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def AuxNs1384 (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (θ p) (θ q) → p = q) → S.card ≤ c
end
def auxDef_11671 : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 h_step_53088, AuxNs400 X θ 𝒯 → AuxNs400 X' θ' h_step_53088 →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) Z → aux_sym_9078.F.auxDef_14139 Y (aux_sym_4243 η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), aux_sym_9078.F.aux_sym_223 Y (aux_sym_4243 η) W' ∧ ¬ W ⊆ W' ∧ aux_sym_9078.F.dim Y (aux_sym_4243 η) W ≤ aux_sym_9078.F.dim X (aux_sym_4243 θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, aux_sym_9078.F.auxDef_14139 X' (aux_sym_4243 θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ aux_sym_9078.F.dim X' (aux_sym_4243 θ') F) ∧ (m = 0 → ∀ x, AuxNs1384 θ' c {y | j x y ∈ W \ W'})
def auxDef_10310 : Prop := aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → auxDef_11671
def complexDef_115 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ, AuxNs400 X θ 𝒯 →
  aux_sym_9078.F.Spec X θ aux_sym_1043 sp AuxStruct232 ζ → (∀ δ, ∃ c, ∀ V, AuxNs200 X θ δ V → AuxNs1384 θ c {p ∈ V | ¬ aux_sym_9078.F.AuxNs156 X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, AuxNs200 X θ δ V → {W | aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W}.encard ≤ c
def auxDef_6803 : Prop := aux_sym_9078.F.auxDef_11238 → aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_9809 → complexDef_115
def auxDef_10081 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (aux_sym_1043 h_step_11405 : Set A → Prop), AuxNs383.aux_sym_5238.aux_sym_280 a Λ X 𝓕 𝓕' → aux_sym_9078.F.AuxStruct322 X 𝓕 → (∀ S, aux_sym_1043 S → ∀ γ, aux_sym_1043 (a γ '' S)) →
  (∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_sym_9078.F.aux_decl_279 a ⊤ S) → aux_sym_9078.F.auxDef_10868 X 𝓕 aux_sym_1043 →
    (∀ V, aux_sym_9078.F.aux_sym_223 X 𝓕' V → {W | aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 V W}.encard ≤ {W | aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, aux_sym_9078.F.aux_sym_223 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 (aux_sym_9078.F.aux_decl_279 a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W}.encard ≤ c'
def auxDef_11250 : Prop := aux_sym_9078.F.aux_sym_10678 → auxDef_10081
def AuxNs6120 : Prop := auxDef_13075 fun D M κ _ θ => ∀ Λ w, aux_sym_929 D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → aux_sym_3583 D.n ℝ → ℂ),
  (∀ i, u i ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.aux_sym_5807 M, ∑ i, a i * u i (aux_sym_47 γ y) = 0
def aux_decl_621 : Prop := F.aux_sym_3085 → complexContinuousNormDef_2 → AuxNs1720 → AuxNs6120
def auxDef_4049 : Prop := ∀ D : AuxStruct54, ∃ B : aux_sym_3583 D.n ℝ → aux_sym_2504 D.L D.y₀, (∀ y ∈ D.X, AuxNs564 D.L D.y₀ y (B y)) ∧
  (∀ y F, AuxNs564 D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, AuxNs2025 D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.aux_sym_5807 1, ∀ k, (∀ f, AuxNs2025 D.L D.y₀ Γ k f → D.aux_sym_8435 (f ∘ B) ∧ aux_sym_4778 D Γ k (f ∘ B) ∧ aux_sym_5701 D k (f ∘ B)) ∧
    ∀ u, D.aux_sym_8435 u → aux_sym_4778 D Γ k u → aux_sym_5701 D k u → ∃ f, AuxNs2025 D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def auxDef_7821 : Prop := F.aux_sym_3085 → auxDef_9268 → complexContinuousNormDef_2 → auxDef_4049
structure AuxNs6671 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) {ι : Type} (u : aux_sym_3583 D.n ℝ → ι → ℂ) : Prop where
  aux_sym_5355 : ∀ i, (fun y => u y i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, aux_sym_5591 (u x) (u y) → y ∈ aux_sym_1032 Γ {x}
def auxDef_6583 : Prop := aux_sym_2902.auxDef_5044 fun D D' E e => ∃ c : ℕ, ∀ (G : aux_sym_5898 E.n) (X : ℕ), aux_sym_2902.AuxNs4273 G X →
  (∀ b, aux_sym_2902.aux_sym_297 e 0 b ∈ G → aux_sym_2902.aux_decl_12 D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : aux_sym_3583 D.n ℤ) (b : aux_sym_3583 D'.n ℚ),
    aux_sym_2902.aux_sym_297 e (aux_sym_7755 a) b ∈ G → (∀ z, aux_sym_2902.aux_sym_297 e 0 z ∈ G → aux_sym_2902.aux_decl_12 D' b z = 0) → ∃ t, (N : ℚ) • b = aux_sym_7755 t

end aux_sym_6671.AuxNs165
