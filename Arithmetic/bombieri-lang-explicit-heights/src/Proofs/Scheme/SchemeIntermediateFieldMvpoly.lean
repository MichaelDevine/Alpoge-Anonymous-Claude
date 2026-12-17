import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop)
def aux_sym_223 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def auxDef_14139 (W : Set A) : Prop :=
  aux_sym_223 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def aux_decl_20 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, auxDef_14139 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (aux_decl_20 X 𝓕 W)
def aux_sym_3781 (W : Set A) : ℤ := (sInf {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def auxDef_1201 (V W : Set A) : Prop := auxDef_14139 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', auxDef_14139 X 𝓕 W' → W ⊂ W' → W' ⊆ V → aux_sym_3781 X 𝓕 aux_sym_1043 W < aux_sym_3781 X 𝓕 aux_sym_1043 W'
def auxDef_552 (S V W : Set A) : Prop :=
  ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def auxDef_7149 : Prop := ∀ V, auxDef_14139 X 𝓕 V → {W | auxDef_1201 X 𝓕 aux_sym_1043 V W}.Finite
def auxDef_13087 : Prop :=
  ∀ S V, aux_sym_1043 S → auxDef_14139 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, auxDef_552 X 𝓕 aux_sym_1043 S V Q) ∧ ∀ W, auxDef_552 X 𝓕 aux_sym_1043 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def auxDef_10868 : Prop := (∀ S, aux_sym_1043 S → auxDef_14139 X 𝓕 S) ∧
  ∀ W, auxDef_14139 X 𝓕 W → ∃ S, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S
structure AuxStruct322 : Prop where
  empty : aux_sym_223 X 𝓕 ∅
  union : ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (aux_decl_20 X 𝓕 X)
structure AuxNs504 (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def aux_sym_4418 (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def aux_decl_279 {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def mvpolyComplexCoeffDef_14 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev aux_sym_4243 : Set (A → ℂ) := mvpolyComplexCoeffDef_14 θ Set.univ
structure AuxNs400 (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  aux_sym_4076 : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, aux_sym_5591 (θ τ) x
def aux_sym_138 (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def aux_sym_3151 (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (aux_sym_138 θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def aux_decl_106 (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def aux_decl_367 (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ mvpolyComplexCoeffDef_14 θ K, f p = 0 → f τ = 0}
def mvpolyComplexCoeffDef_7 (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def AuxNs39 (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ aux_sym_5591 (fun i => σ (θ p i)) (θ p')
def AuxNs156 (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, auxDef_14139 X (aux_sym_4243 θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (aux_sym_4243 θ) W ∧ ∀ τ ∈ W, dim X (aux_sym_4243 θ) (sp τ) ≤ dim X (aux_sym_4243 θ) (sp p) + dim X (aux_sym_4243 θ) W
end
def aux_sym_4014 : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def AuxNs823 {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def AuxNs5689 {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def aux_sym_4114 {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, AuxNs5689 P j}
def mvpolyIdealComplexDef_8 {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (aux_sym_1043 : Set A → Prop) (sp : A → Set A) (AuxStruct232 : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : aux_sym_1043 X
  sub : ∀ S, aux_sym_1043 S → auxDef_14139 X (aux_sym_4243 θ) S ∧ mvpolyComplexCoeffDef_7 θ aux_sym_4014 S
  least : ∀ p ∈ X, IsLeast {S | aux_sym_1043 S ∧ p ∈ S} (sp p)
  aux_sym_7594 : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', AuxNs39 X θ σ p p' ∧ dim X (aux_sym_4243 θ) (sp p') = dim X (aux_sym_4243 θ) (sp p)
  fin : ∀ N, {S | aux_sym_1043 S ∧ AuxStruct232 S N}.Finite
def subfieldComplexDef_4 (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, AuxNs823 E d (θ p) → ∃ N ≤ c * d ^ k, AuxStruct232 (sp p) N
def AuxNs139 : Prop := ∀ V, aux_sym_223 X (aux_sym_4243 θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (aux_sym_4243 θ) (sp p) = r ∧ ∃ N ≤ T, AuxStruct232 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, AuxNs156 X θ sp V p
end

theorem aux_eq_lem_3413 (𝓕 : Set (aux_sym_3628 g → ℂ)) : aux_sym_9078.aux_sym_223 𝓕 = aux_sym_223 (aux_sym_5808 g) 𝓕 := rfl
theorem eq_of_complex_lem_833 (𝓕 : Set (aux_sym_3628 g → ℂ)) : aux_sym_9078.auxDef_14139 𝓕 = auxDef_14139 (aux_sym_5808 g) 𝓕 := rfl
theorem aux_eq_lem_6168 (𝓕 : Set (aux_sym_3628 g → ℂ)) : aux_sym_9078.aux_decl_20 𝓕 = aux_decl_20 (aux_sym_5808 g) 𝓕 := rfl
theorem aux_lem_552 (𝓕 : Set (aux_sym_3628 g → ℂ)) : aux_sym_9078.dim 𝓕 = dim (aux_sym_5808 g) 𝓕 := rfl
theorem aux_eq_lem_15973 (𝓕 : Set (aux_sym_3628 g → ℂ)) (Γ : Subgroup (aux_sym_5458 g)) :
    aux_sym_9078.auxDef_7149 𝓕 Γ = auxDef_7149 (aux_sym_5808 g) 𝓕 (AuxNs5216 Γ) := rfl
theorem aux_eq_lem_15571 (𝓕 : Set (aux_sym_3628 g → ℂ)) (Γ : Subgroup (aux_sym_5458 g)) :
    aux_sym_9078.auxDef_13087 𝓕 Γ = auxDef_13087 (aux_sym_5808 g) 𝓕 (AuxNs5216 Γ) := rfl
theorem complex_eq_lem_659 (M : ℕ) : (complexDef_327 M : Set (aux_sym_3628 g → ℂ)) = aux_sym_4243 (aux_sym_9136 M) := rfl
theorem of_subgroup_lem_10 (Γ : Subgroup (aux_sym_5458 g)) : aux_sym_1032 Γ = aux_decl_279 (fun γ : aux_sym_5458 g => aux_sym_47 γ.1) Γ := rfl
theorem eq_of_subfield_complex_lem_10 (E : Subfield ℂ) (M d : ℕ) (τ : aux_sym_3628 g) : aux_sym_9078.AuxNs823 E M d τ = AuxNs823 E d (aux_sym_9136 M τ) := rfl

def auxDef_10148 : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def AuxNs249 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ aux_sym_4114 P ↔ ∃ j : Fin r → κ, AuxNs5689 P j) ∧ aux_sym_4114 P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → aux_sym_4114 P' < aux_sym_4114 P) ∧
  ∀ h ∉ P, ∀ r, aux_sym_4114 P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ aux_sym_4114 P' = r
def aux_sym_918 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (mvpolyIdealComplexDef_8 K x).IsPrime) ∧
  (∀ Q ∈ mvpolyIdealComplexDef_8 K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), AuxNs5689 (mvpolyIdealComplexDef_8 K x) j ↔ AlgebraicIndependent K (x ∘ j)
def auxDef_11238 : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def ringHomSubfieldComplexDef_3 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, AuxNs823 E d fun c => σ i (x c)) ∧
      AuxNs823 E d x ∧ ∀ i i', aux_sym_5591 (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def mvpolyIdealComplexDef_41 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def mvpolySubfieldComplexDef : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → AuxNs823 (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ aux_sym_4014) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (mvpolyIdealComplexDef_8 aux_sym_4014 x), eval x' G ≠ 0 ∧ AuxNs823 ⊥ (e * d) x'

def aux_sym_10678 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), AuxStruct322 X 𝓕 →
  (∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 (Y ∩ Z)) ∧
  (∀ W, aux_sym_223 X 𝓕 W → {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) → aux_sym_223 X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, auxDef_14139 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, auxDef_14139 X 𝓕 W → IsGreatest (aux_decl_20 X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', auxDef_14139 X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def AuxNs197 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop),
  AuxStruct322 X 𝓕 → auxDef_10868 X 𝓕 aux_sym_1043 → auxDef_7149 X 𝓕 aux_sym_1043 → auxDef_13087 X 𝓕 aux_sym_1043
def aux_sym_10769 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), AuxNs504 X 𝓕 R →
  AuxNs504 X 𝓕 (flip R) ∧ ∀ W, aux_sym_223 X 𝓕 W → aux_sym_223 X 𝓕 (aux_sym_4418 R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ aux_sym_4418 R W)) ∧
    aux_sym_4418 (flip R) (aux_sym_4418 R W) = W ∧ (auxDef_14139 X 𝓕 W → auxDef_14139 X 𝓕 (aux_sym_4418 R W)) ∧
    aux_decl_20 X 𝓕 (aux_sym_4418 R W) = aux_decl_20 X 𝓕 W
def subgroupComplexDef_8 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (aux_sym_1043 h_step_11405 : Set A → Prop), AuxStruct322 X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, aux_sym_223 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, aux_sym_223 X 𝓕 (a γ '' W)) →
  (∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W) →
  (∀ S, aux_sym_1043 S → ∀ γ ∈ Γ, aux_sym_1043 (a γ '' S)) → (∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_decl_279 a Γ S) → auxDef_10868 X 𝓕 aux_sym_1043 →
  AuxStruct322 X 𝓕' ∧ (∀ W, auxDef_14139 X 𝓕 W → auxDef_14139 X 𝓕' (aux_decl_279 a Γ W)) ∧ aux_decl_20 X 𝓕' X = aux_decl_20 X 𝓕 X ∧
    auxDef_10868 X 𝓕' h_step_11405 ∧ (auxDef_7149 X 𝓕 aux_sym_1043 → auxDef_7149 X 𝓕' h_step_11405)

def AuxNs452 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, AuxNs400 X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ aux_sym_4243 θ, ∀ f' ∈ aux_sym_4243 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    auxDef_14139 X (aux_sym_4243 θ) {τ ∈ X | ∀ f ∈ aux_sym_4243 θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, auxDef_14139 X (aux_sym_4243 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (aux_sym_3151 θ c₀ W).IsPrime ∧ aux_decl_106 X θ (aux_sym_3151 θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ aux_sym_3151 θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), aux_sym_3151 θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ aux_decl_106 X θ P, θ τ c₀ ≠ 0 ∧ aux_sym_138 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      auxDef_14139 X (aux_sym_4243 θ) (aux_decl_106 X θ P) ∧ aux_sym_3151 θ c₀ (aux_decl_106 X θ P) = P)
def aux_sym_8323 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, AuxNs400 X θ 𝒯 → AuxStruct322 X (aux_sym_4243 θ) ∧
  ∀ W c₀, auxDef_14139 X (aux_sym_4243 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (aux_sym_4243 θ) W = aux_sym_4114 (aux_sym_3151 θ c₀ W)
def aux_sym_5953 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, aux_sym_223 X (aux_sym_4243 θ) W → (∃ s : Finset ℂ, aux_sym_223 X (mvpolyComplexCoeffDef_14 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, mvpolyComplexCoeffDef_7 θ K W → aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ aux_sym_4243 θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, aux_sym_138 θ c₀ τ c ∈ K) →
    (∀ f ∈ aux_sym_4243 θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → mvpolyComplexCoeffDef_7 θ K W
def aux_sym_3199 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, AuxNs400 X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), auxDef_14139 X (aux_sym_4243 θ) W → K.Countable → ∃ p ∈ W, W ⊆ aux_decl_367 X θ K p) ∧
  (mvpolyComplexCoeffDef_7 θ aux_sym_4014 X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, auxDef_14139 X (aux_sym_4243 θ) (aux_decl_367 X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → aux_sym_3151 θ c₀ (aux_decl_367 X θ K p) = mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) ∧
      ∀ r, r ≤ dim X (aux_sym_4243 θ) (aux_decl_367 X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (aux_sym_138 θ c₀ p ∘ j))
def aux_sym_7320 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ → auxDef_10868 X (aux_sym_4243 θ) aux_sym_1043 ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, aux_decl_367 X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ aux_decl_367 X θ K p →
    aux_sym_3781 X (aux_sym_4243 θ) aux_sym_1043 W = dim X (aux_sym_4243 θ) (sp p) - dim X (aux_sym_4243 θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → AuxNs504 X (aux_sym_4243 θ) (AuxNs39 X θ σ) ∧ ∀ p p', AuxNs39 X θ σ p p' →
    dim X (aux_sym_4243 θ) (sp p') = dim X (aux_sym_4243 θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      aux_decl_367 X θ K p' = aux_decl_367 X θ K p ∧ ∀ V, aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (AuxNs156 X θ sp V p' → AuxNs156 X θ sp V p)
def aux_sym_2948 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ → subfieldComplexDef_4 X θ sp AuxStruct232 ⊥ →
    ∀ s : Finset ℂ, subfieldComplexDef_4 X θ sp AuxStruct232 (Subfield.closure (s : Set ℂ))
def aux_sym_2651 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ → AuxNs139 X θ sp AuxStruct232 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  subfieldComplexDef_4 X θ sp AuxStruct232 E → ∀ V, aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (aux_sym_138 θ c₀ p c)) ∧ ¬ AuxNs156 X θ sp V p ∧ S = sp p}.Finite
def aux_sym_9809 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V → ∀ p ∈ X, auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V (aux_decl_367 X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (aux_sym_4243 θ) (aux_decl_367 X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (aux_sym_138 θ c₀ p ∘ j) →
    ¬ AuxNs156 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = aux_sym_138 θ c₀ p (j i) * θ τ c₀} p
def auxDef_1729 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ → subfieldComplexDef_4 X θ sp AuxStruct232 ⊥ → AuxNs139 X θ sp AuxStruct232 → auxDef_7149 X (aux_sym_4243 θ) aux_sym_1043
end F

end aux_sym_9078
