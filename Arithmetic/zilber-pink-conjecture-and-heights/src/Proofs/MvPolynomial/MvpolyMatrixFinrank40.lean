import Proofs.MvPolynomial.MvpolyMatrixFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial
open aux_sym_3620 (AuxNs6792 AuxNs781)
open AuxNs893 (AuxNs6861)
open aux_sym_9078.F (aux_sym_4243)

section
variable {D E : AuxStruct54} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def aux_sym_3452 {R : Type} (p : Fin j → aux_sym_3583 D.n R) : aux_sym_3583 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def aux_sym_4191 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (aux_sym_3452 e x) *ᵥ aux_sym_3452 e y = aux_sym_3452 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, aux_sym_3452 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = aux_sym_3452 e fun _ => D.y₀
def aux_sym_178 (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (z : aux_sym_3583 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : aux_sym_3583 D.n ℝ → κ → ℂ)
abbrev aux_sym_8288 (W : Set (aux_sym_3583 D.n ℝ)) : Prop := aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W
abbrev aux_sym_3558 (W : Set (aux_sym_3583 D.n ℝ)) : ℕ := aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W
abbrev aux_sym_3724 (W : Set (aux_sym_3583 D.n ℝ)) : ℤ := aux_sym_9078.F.aux_sym_3781 D.X (aux_sym_4243 θ) D.aux_sym_1043 W
def AuxNs4005 (d : ℕ) (V : Set (aux_sym_3583 D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, AuxNs781 Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, aux_sym_8288 D θ W → W ⊆ V → aux_sym_3724 D θ W < aux_sym_3724 D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def auxDef_5787 (f : ℕ → ℕ) : Prop := ∀ d V, aux_sym_8288 D θ V → AuxNs6861 θ (aux_sym_3558 D θ V) d V → AuxNs4005 D θ (f d) V
end
def aux_sym_3382 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def aux_sym_255 (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def aux_decl_752 (P : ∀ (D E : AuxStruct54) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.AuxNs171), Prop) : Prop :=
  ∀ D E j e C, aux_sym_4191 e → P D E j e C

def aux_sym_1448 : Prop := ∀ (D : AuxStruct54) j, ∃ (E : AuxStruct54) (e : Fin j × Fin D.n ≃ Fin E.n), aux_sym_4191 e ∧ ∀ R, aux_sym_2788 D R → j ≤ R → aux_sym_2788 E (R * R)
def auxDef_4279 : Prop := aux_decl_752 fun D E _ e C => (∃ 𝒯, aux_sym_9078.F.AuxNs400 E.X (aux_sym_178 e (C.θ 3)) 𝒯) ∧ aux_sym_9078.F.mvpolyComplexCoeffDef_7 (aux_sym_178 e (C.θ 3)) aux_sym_9078.F.aux_sym_4014 E.X ∧
  (∀ W, aux_sym_2902.aux_sym_995 E 3 W ↔ aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_178 e (C.θ 3))) W) ∧
  ∀ p q, aux_sym_3452 e q ∈ aux_sym_1032 (E.aux_sym_5807 3) {aux_sym_3452 e p} ↔ ∀ i, q i ∈ aux_sym_1032 (D.aux_sym_5807 3) {p i}
def AuxStruct134 : Prop := aux_decl_752 fun D E j e _ => ∀ U y₀ (p : Fin j → aux_sym_3583 D.n ℝ), D.aux_sym_5787 U y₀ → (∀ i, p i ∈ D.aux_sym_179 U y₀) →
  E.sd (aux_sym_3452 e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.aux_decl_364 (p i)) (p i))
def auxDef_9967 : Prop := aux_decl_752 fun D E j e C => ∀ V (p : Fin j → aux_sym_3583 D.n ℝ) (k : ℕ), aux_sym_8288 D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.aux_sym_5787 U y → V ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) → k ≤ D.aux_sym_5355 U y) →
  (∀ q : Fin j → aux_sym_3583 D.n ℝ, (∀ i, q i ∈ V) → aux_sym_3452 e q ∈ E.aux_sym_3023 (aux_sym_3452 e p)) → j * k ≤ E.sd (aux_sym_3452 e p)
def aux_sym_8992 : Prop := aux_decl_752 fun D E j e C => ∀ (W : Fin j → Set (aux_sym_3583 D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, aux_sym_8288 D (C.θ 3) (W i)) → ∃ p : Fin j → aux_sym_3583 D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ aux_sym_9078.F.aux_decl_367 D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → aux_sym_3583 D.n ℝ, (∀ i, q i ∈ W i) → aux_sym_3452 e q ∈ aux_sym_9078.F.aux_decl_367 E.X (aux_sym_178 e (C.θ 3)) K (aux_sym_3452 e p)) ∧
    ∑ i, aux_sym_3558 D (C.θ 3) (W i) ≤ aux_sym_3558 E (aux_sym_178 e (C.θ 3)) (aux_sym_9078.F.aux_decl_367 E.X (aux_sym_178 e (C.θ 3)) K (aux_sym_3452 e p))
def AuxNs3165 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, aux_sym_6058 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (aux_sym_255 (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ AuxNs781 aux_sym_3382 (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, aux_sym_9078.F.AuxNs400 X θ 𝒯 → aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) V → aux_sym_9078.F.dim X (aux_sym_4243 θ) V = v →
      AuxNs6861 θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def aux_sym_4376 : Prop := aux_decl_752 fun D E j e C => ∀ μ R V Z, aux_sym_6058 R → C.r 3 ^ j ≤ R → μ + D.n < j → aux_sym_8288 D (C.θ 3) V →
  aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_178 e (C.θ 3))) Z → (∀ q : Fin j → aux_sym_3583 D.n ℝ, (∀ i, q i ∈ V) → aux_sym_3452 e q ∈ Z) →
  (∀ W ⊆ Z, aux_sym_8288 E (aux_sym_178 e (C.θ 3)) W → aux_sym_3558 E (aux_sym_178 e (C.θ 3)) W ≤ μ + j * aux_sym_3558 D (C.θ 3) V) →
  mvpolyComplexEvalDef_39 E (aux_sym_178 e (C.θ 3)) Set.univ R Z → AuxNs4005 D (C.θ 3) (A 1 R) V
def AuxNs6788 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b f, aux_sym_6058 b → C.r 3 ≤ b → AuxNs6861 (C.θ 3) (aux_sym_3558 D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → auxDef_5787 D (C.θ 3) f → ∀ δ V, AuxNs6792 D.X (C.θ 3) Set.univ δ V →
    mvpolyComplexEvalDef_39 D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def auxDef_13616 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b (c : ℕ → ℕ), aux_sym_6058 b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, aux_sym_2962.AuxStruct50 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, AuxNs6792 D.X (C.θ 3) Set.univ δ V → mvpolyComplexEvalDef_39 D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ aux_sym_8060 D.L, D.y₀ ∈ aux_sym_94 D.L J →
  ∀ Γ, AuxNs73 D.L J Γ b → AuxNs6479 D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def auxDef_8034 : Prop := auxDef_11364 → ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ auxDef_5787 D (C.θ 3) f
def auxDef_10355 : Prop := aux_sym_1448 → auxDef_4279 → AuxNs3165 → aux_sym_4376 → auxDef_8034
def auxDef_1729 : Prop := auxDef_8034 → AuxNs6788 → auxDef_13616 → auxDef_11364 → subgroupDef_27
def auxDef_9142 : Prop := ∀ F S, AuxNs149 F S → ∀ D R, aux_sym_2788 D R → auxDef_5787 D ((S.C D).θ 3) fun d => aux_sym_8270 F (d + R)
def auxDef_12538 : Prop := aux_sym_1448 → auxDef_4279 → AuxNs3165 → aux_sym_4376 → aux_sym_7375 → auxDef_2795 → auxDef_9142
def auxDef_6280 : Prop := auxDef_9142 → AuxNs6788 → auxDef_13616 → ∀ F S, AuxNs149 F S → auxDef_3690

end aux_sym_4729.U
