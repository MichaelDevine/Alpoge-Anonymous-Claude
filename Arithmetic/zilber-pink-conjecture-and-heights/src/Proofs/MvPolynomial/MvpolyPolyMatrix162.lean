import Proofs.General.Subgroup9
import Proofs.Matrix.MatrixDetTrace35
import Proofs.MvPolynomial.MvpolyMatrixDet193
import Proofs.NumberField.NumberFieldMvpolyPoly134
import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyMatrixComplex57
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.MvPolynomial.MvpolyMatrixTrace5
import Proofs.Matrix.MatrixTraceFinrank4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B
open Matrix aux_sym_6671 MvPolynomial
open aux_sym_2281 (aux_sym_280)
open aux_sym_9078 (aux_sym_3628 AuxNs196 Lie aux_sym_6119 aux_sym_5808 aux_sym_9136 aux_sym_472 AuxNs1940 aux_sym_5591 AuxNs143 AuxNs5727 aux_sym_7570 aux_sym_1465)
open aux_sym_3620 (aux_sym_6058 E AuxNs781 complexDef_231)
open aux_sym_3620.U (Sub aux_sym_4123 AuxNs34 complexDef_662)
open aux_sym_10278 (aux_sym_8690 aux_sym_4578 aux_sym_8984)

section
variable {D : AuxStruct54} {g m : ℕ} (c : aux_sym_280 D.L D.y₀ g m) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g)
def aux_sym_7087 (D : AuxStruct54) (R : ℕ) : Prop := aux_sym_6058 R ∧ aux_sym_270 D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def aux_sym_10258 : Prop := ∀ x ∈ D.X, c.aux_sym_9773 (τ x) x
def AuxNs5827 (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.aux_sym_7793 ℝ v ^ 2).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)
def AuxNs104 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (u : Fin D.n → aux_sym_3583 D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => aux_sym_8218 (u k))
def aux_decl_789 (γ : aux_sym_5527 D.n) (δ : aux_sym_9078.aux_sym_5458 g) : Prop := γ ∈ D.aux_sym_5807 3 ∧ ∀ x ∈ D.X, τ (aux_sym_47 γ x) = aux_sym_9078.aux_sym_47 δ.1 (τ x)
def aux_sym_2064 (M : ℕ) (Λ : Subgroup (aux_sym_5527 D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ aux_sym_472 g M, aux_decl_789 τ γ δ) ∧
  ∀ δ ∈ aux_sym_472 g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ, aux_decl_789 τ γ δ
def aux_sym_3459 (D : AuxStruct54) (f : aux_sym_2504 D.L D.y₀ → ℂ) : Set (aux_sym_3583 D.n ℝ) := {x ∈ D.X | ∀ B, AuxNs564 D.L D.y₀ x B → f B = 0}
def auxDef_6406 (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ aux_sym_5808 g, ∃ γ : aux_sym_9078.aux_sym_5458 g, AuxNs143 c (aux_sym_9078.aux_sym_47 γ.1 σ)
def AuxNs473 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ aux_sym_5591 (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, aux_sym_5591 (θ x) (θ x') → x = x') → P.card ≤ Δ
def aux_sym_10349 (M a : ℕ) (S V : Set (aux_sym_3628 g)) : Prop := aux_sym_9078.aux_sym_223 (aux_sym_9078.complexDef_327 M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, AuxNs781 Set.univ a Θ ∧ (∃ σ ∈ Y, eval (aux_sym_9136 M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (aux_sym_9136 M σ) Θ = 0
def auxDef_13222 (M ω : ℕ) (V : Set (aux_sym_3628 g)) : Prop := {W | aux_sym_4123 M V W}.Finite ∧ {W | aux_sym_4123 M V W}.ncard ≤ ω ∧
  ∀ W, aux_sym_4123 M V W → complexDef_231 Set.univ M ω W
end
def auxDef_3007 (P : ∀ (D : AuxStruct54) {g m : ℕ}, aux_sym_280 D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) g m (c : aux_sym_280 D.L D.y₀ g m) R, aux_sym_7087 D R → auxDef_11244 c R → P D c R

def aux_sym_556 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), aux_sym_6058 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, aux_sym_4554 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, aux_sym_4554 (E 1 R) (G i j)
def auxDef_11148 : Prop := ∀ D R, aux_sym_7087 D R → ∃ y u, AuxNs104 D y u ∧ ∀ k i, aux_sym_4554 (E 5 R) (u k i)
def aux_decl_692 : Prop := aux_sym_556 → auxDef_11148
def auxDef_4466 : Prop := auxDef_3007 fun D _ _ _ R => ∃ g m, ∃ (c : aux_sym_280 D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ auxDef_11244 c (E 8 R) ∧ AuxNs5827 c q
def auxDef_7917 : Prop := aux_sym_556 → auxDef_11148 → auxDef_4466
def auxDef_13765 : Prop := auxDef_3007 fun D _ _ c R => ∀ q τ, 0 < q → AuxNs5827 c q → aux_sym_10258 c τ → ∃ B ≤ E 3 R, aux_sym_8690 D 1 c.ρ τ B q
def auxDef_5414 : Prop := aux_sym_556 → auxDef_13765
def auxDef_4243 : Prop := auxDef_3007 fun _ g _ c R => ∃ N ≤ E 16 R, aux_sym_9078.AuxNs313 (c.aux_sym_260 : Set (AuxNs196 g ℚ)) N
def auxDef_13919 : Prop := auxDef_3007 fun D g _ c R => auxDef_6406 g R → ∀ τ, aux_sym_10258 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : aux_sym_9078.aux_sym_5458 g, AuxNs1940 N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ, aux_decl_789 τ γ δ
def auxDef_4076 : Prop := aux_sym_556 → auxDef_4243 → aux_sym_3620.auxDef_8300 → auxDef_13919
def auxDef_9569 : Prop := ∀ D g r τ (B q N R : ℕ) Λ, aux_sym_7087 D R → aux_sym_8690 (g := g) D 1 r τ B q → auxDef_6406 g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, auxDef_4889 D.L D.y₀ γ) → (∀ γ δ, AuxNs1940 N δ.1 1 → aux_decl_789 τ γ δ → γ ∈ Λ) → AuxNs73 D.L D.y₀ Λ (E 12 R)

def auxDef_7491 : Prop := ∀ D g r τ (B q : ℕ) y u, aux_sym_8690 (g := g) D 1 r τ B q → AuxNs104 D y u → ∃ 𝒥, aux_sym_4578 D 1 τ (2 * q) 1 𝒥
def cardDef_82 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → aux_sym_8984 g M (8 * M ^ 2 * (Fintype.card (aux_sym_6119 g M)).factorial) ∧
  ∀ δ : aux_sym_9078.aux_sym_5458 g, AuxNs1940 (2 * M ^ 2) δ.1 1 → δ ∈ aux_sym_472 g M
def auxDef_4049 : Prop := ∀ D : AuxStruct54, ∀ Γ ≤ D.aux_sym_5807 1, ∀ k Z, (∃ f, AuxNs2025 D.L D.y₀ Γ k f ∧ Z = aux_sym_3459 D f) ↔
  ∃ f, D.aux_sym_8435 f ∧ AuxStruct23.aux_sym_4778 D Γ k f ∧ aux_sym_10665.aux_sym_5701 D k f ∧ Z = {x ∈ D.X | f x = 0}
def auxDef_8161 (P : ∀ (D : AuxStruct54) {g m : ℕ}, aux_sym_280 D.L D.y₀ g m → (aux_sym_3583 D.n ℝ → aux_sym_3628 g) → ℕ → Subgroup (aux_sym_5527 D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) g m (c : aux_sym_280 D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, aux_sym_10258 c τ → AuxNs5727 g M 𝒯 → 3 ∣ M → aux_sym_2064 τ M Λ → 0 < p → 0 < b → Even b →
    aux_sym_8984 g M b → aux_sym_4578 D 1 τ p 1 𝒥 → P D c τ M Λ p b
def auxDef_8147 : Prop := auxDef_8161 fun D g _ _ τ M Λ p b => ∀ ω W, complexDef_231 Set.univ M ω W → AuxNs200 D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def auxDef_1810 : Prop := auxDef_4049 → auxDef_8147
def auxDef_12300 : Prop := auxDef_8161 fun D _ _ c τ M Λ _ b => ∀ k f, AuxNs2025 D.L D.y₀ Λ k f →
  ∃ u, AuxNs383.ComplexNormStruct (aux_sym_9078.aux_sym_108 c.aux_sym_260) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ aux_sym_3459 D f
def auxDef_6073 : Prop := auxDef_4049 → auxDef_12300

def auxDef_11671 : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, aux_sym_3620.aux_sym_8606 g M b₀ → aux_sym_3620.continuousCardListDef g M b₁ → b₀ ≤ b → b₁ ≤ b →
  aux_sym_3620.AuxNs3778 g (1 / aux_sym_9078.N.aux_sym_27 g) b → aux_sym_7570 𝔥 σ → aux_sym_9078.AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → N ≤ b → AuxNs473 (aux_sym_9078.aux_sym_108 𝔥) (aux_sym_9136 M) (E 2 b)
def auxDef_10310 : Prop := aux_sym_3620.mvpolyComplexNormDef_13 → AuxNs3786.auxDef_8018 → auxDef_11671
def auxDef_9491 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  AuxNs473 X θ Δ → let G := fun b (u : A → ℂ) => AuxStruct23.aux_decl_458 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def aux_decl_490 : Prop := Z.mvpolyPolyIdealDef_3 → auxDef_9491
def auxDef_12932 : Prop := ∀ g M (𝔥 : Lie g) σ Δ, AuxNs34 g M → aux_sym_7570 𝔥 σ → AuxNs473 (aux_sym_9078.aux_sym_108 𝔥) (aux_sym_9136 M) Δ →
  let S := aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 𝔥)
  (∃ Z, complexDef_231 Set.univ M Δ Z ∧ aux_sym_4123 M Z S) ∧ ∀ b u, AuxNs383.ComplexNormStruct (aux_sym_9078.aux_sym_108 𝔥) M b u →
    aux_sym_10349 M (Δ * b) S (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) {σ ∈ aux_sym_9078.aux_sym_108 𝔥 | u σ = 0})
def auxDef_13355 : Prop := auxDef_9491 → auxDef_12932
def auxDef_2501 : Prop := ∀ g M, 0 < M → aux_sym_3620.aux_sym_5807 g ∣ M → AuxNs34 g M ∧ aux_sym_3620.continuousCardListDef g M (E 23 M) ∧
  ∀ δ (V : Set (aux_sym_3628 g)), complexDef_231 Set.univ M δ V → auxDef_13222 M (ack 8 (δ + M + 3)) V
def AuxNs6788 : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (aux_sym_3628 g)), AuxNs34 g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (aux_sym_3628 g)), complexDef_231 Set.univ M δ V → auxDef_13222 M (C δ) V) → Sub M S → complexDef_231 Set.univ M a S → V ⊆ S → aux_sym_10349 M a S V →
    auxDef_13222 M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def auxDef_12483 : Prop := ∀ (D : AuxStruct54) g m (c : aux_sym_280 D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), aux_sym_10258 c τ → AuxNs34 g M → aux_sym_2064 τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, complexDef_231 Set.univ M ω W → AuxNs200 D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, AuxNs2025 D.L D.y₀ Λ k f → aux_sym_10349 M (a k) (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260)) (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' aux_sym_3459 D f))) →
  (∀ δ, ∀ V ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260), aux_sym_10349 M (a δ) (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260)) V → auxDef_13222 M (F δ) V) →
    AuxNs6479 D.L D.y₀ Λ fun δ => w (F δ)
def aux_sym_7322 : Prop := ∀ (D : AuxStruct54) Γ, AuxNs326 D.L D.y₀ Γ → aux_sym_9078.F.AuxStruct322 D.X (AuxStruct23.aux_sym_3597 D Γ) ∧ auxDef_3 D.L D.y₀ Γ
def subgroupDef_37 : Prop := ∀ (D : AuxStruct54) (Γ₀ Λ : Subgroup (aux_sym_5527 D.n)) i δ V, AuxNs73 D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.aux_sym_5807 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → AuxNs200 D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, AuxNs200 D.L D.y₀ Γ₀ δ (aux_sym_47 γ '' V)) ∧ AuxNs200 D.L D.y₀ Λ (i ^ 2 * δ) (aux_sym_1032 Λ V)
def auxDef_13616 : Prop := ∀ (D : AuxStruct54) Λ Γ R (C : ℕ → ℕ), aux_sym_6058 R → AuxNs73 D.L D.y₀ Λ R → AuxNs73 D.L D.y₀ Γ R → Monotone C →
  AuxNs6479 D.L D.y₀ Λ C → AuxNs6479 D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def auxDef_6569 : Prop := aux_sym_7322 → subgroupDef_37 → auxDef_13616
def auxDef_6280 : Prop := auxDef_11148 → auxDef_4466 → auxDef_13765 → auxDef_4243 → auxDef_13919 → auxDef_9569 → auxDef_7491 → cardDef_82 → auxDef_8147 → auxDef_12300 → auxDef_11671 → auxDef_12932 → auxDef_2501 → AuxNs6788 → auxDef_12483 → auxDef_13616 →
  aux_sym_3620.auxDef_1748 → aux_sym_3620.auxDef_8300 → subgroupDef_32

end aux_sym_4729.B
