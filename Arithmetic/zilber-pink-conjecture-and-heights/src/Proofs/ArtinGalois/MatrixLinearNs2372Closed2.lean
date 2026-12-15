import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop)
def Closed2 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def Subvariety (W : Set A) : Prop :=
  Closed2 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains_2 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains_2 X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 PolynomialRingsNs272 W < defect X 𝓕 PolynomialRingsNs272 W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def IsAbsEqPred30 : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 PolynomialRingsNs272 V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, PolynomialRingsNs272 S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 PolynomialRingsNs272 S V Q) ∧ ∀ W, Atypical X 𝓕 PolynomialRingsNs272 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def IsAbsExistsPred300 : Prop := (∀ S, PolynomialRingsNs272 S → Subvariety X 𝓕 S) ∧
  ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S
structure ArtinGaloisStruct628 : Prop where
  empty : Closed2 X 𝓕 ∅
  union : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (chains_2 X 𝓕 X)
structure CoreArithmeticNs262 (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def IsAbsExistsPred156 (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def IsAbsExistsPred10 {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def IsMvpolyPolyCoeffExistsPred32 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev polynomial_rings_iff_lem_218 : Set (A → ℂ) := IsMvpolyPolyCoeffExistsPred32 θ Set.univ
structure ArtinGaloisNs80 (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, ConvexMeasureNs1122 (θ τ) x
def linear_recurrence_le_lem (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def mvpolyPolyIdealDef_66 (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (linear_recurrence_le_lem θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def IsAbsMvpolyPolyEqZeroPred (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def core_arithmetic_eq_lem_236 (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ IsMvpolyPolyCoeffExistsPred32 θ K, f p = 0 → f τ = 0}
def IsMvpolyPolySubmoduleEqZeroPred (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def ArtinGaloisNs4 (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ ConvexMeasureNs1122 (fun i => σ (θ p i)) (θ p')
def CoreArithmeticNs78 (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (polynomial_rings_iff_lem_218 θ) W ∧ ∀ τ ∈ W, dim X (polynomial_rings_iff_lem_218 θ) (sp τ) ≤ dim X (polynomial_rings_iff_lem_218 θ) (sp p) + dim X (polynomial_rings_iff_lem_218 θ) W
end
def AlgebraicNumbers : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def PolynomialRingsDegreesNs {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def MatrixLinearNs2376 {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def IsMvpolyPolyIdealExistsPred70 {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, MatrixLinearNs2376 P j}
def IsMvpolyPolyIdealEqZeroPred2 {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (PolynomialRingsNs272 : Set A → Prop) (sp : A → Set A) (CoreArithmeticNs2664 : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : PolynomialRingsNs272 X
  sub : ∀ S, PolynomialRingsNs272 S → Subvariety X (polynomial_rings_iff_lem_218 θ) S ∧ IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers S
  least : ∀ p ∈ X, IsLeast {S | PolynomialRingsNs272 S ∧ p ∈ S} (sp p)
  galois_mem_lem_4 : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', ArtinGaloisNs4 X θ σ p p' ∧ dim X (polynomial_rings_iff_lem_218 θ) (sp p') = dim X (polynomial_rings_iff_lem_218 θ) (sp p)
  fin : ∀ N, {S | PolynomialRingsNs272 S ∧ CoreArithmeticNs2664 S N}.Finite
def IsArtinGaloisExistsPred264 (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, PolynomialRingsDegreesNs E d (θ p) → ∃ N ≤ c * d ^ k, CoreArithmeticNs2664 (sp p) N
def AbelianHeightsNs6 : Prop := ∀ V, Closed2 X (polynomial_rings_iff_lem_218 θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (polynomial_rings_iff_lem_218 θ) (sp p) = r ∧ ∃ N ≤ T, CoreArithmeticNs2664 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, CoreArithmeticNs78 X θ sp V p
end

theorem artin_galois_eq_lem_2050 (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) : MatrixLinearNs2372.Closed2 𝓕 = Closed2 (absDef_314 g) 𝓕 := rfl
theorem artin_galois_eq_lem_7938 (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) : MatrixLinearNs2372.Subvariety 𝓕 = Subvariety (absDef_314 g) 𝓕 := rfl
theorem artin_galois_eq_lem_3820 (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) : MatrixLinearNs2372.chains_2 𝓕 = chains_2 (absDef_314 g) 𝓕 := rfl
theorem mvpoly_poly_ideal_eq_lem (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) : MatrixLinearNs2372.dim 𝓕 = dim (absDef_314 g) 𝓕 := rfl
theorem artin_galois_eq_lem_10142 (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) :
    MatrixLinearNs2372.IsAbsEqPred30 𝓕 Γ = IsAbsEqPred30 (absDef_314 g) 𝓕 (WittSubspaceNs904 Γ) := rfl
theorem artin_galois_eq_lem_9892 (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) :
    MatrixLinearNs2372.AtypFinite 𝓕 Γ = AtypFinite (absDef_314 g) 𝓕 (WittSubspaceNs904 Γ) := rfl
theorem artin_galois_eq_lem_9028 (M : ℕ) : (artinGaloisDef_872 M : Set (ArtinGaloisNs1088 g → ℂ)) = polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) := rfl
theorem artin_galois_eq_lem_3646 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : abelian_heights_le_lem_94 Γ = IsAbsExistsPred10 (fun γ : IsMultiplicativeSpectrumPoint g => arithmeticAction γ.1) Γ := rfl
theorem artin_galois_eq_lem_10318 (E : Subfield ℂ) (M d : ℕ) (τ : ArtinGaloisNs1088 g) : MatrixLinearNs2372.PolynomialRingsDegreesNs E M d τ = PolynomialRingsDegreesNs E d (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) := rfl

def InjStruct50 : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def CoreArithmeticNs124 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ IsMvpolyPolyIdealExistsPred70 P ↔ ∃ j : Fin r → κ, MatrixLinearNs2376 P j) ∧ IsMvpolyPolyIdealExistsPred70 P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → IsMvpolyPolyIdealExistsPred70 P' < IsMvpolyPolyIdealExistsPred70 P) ∧
  ∀ h ∉ P, ∀ r, IsMvpolyPolyIdealExistsPred70 P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ IsMvpolyPolyIdealExistsPred70 P' = r
def PolynomialRingsNs244 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (IsMvpolyPolyIdealEqZeroPred2 K x).IsPrime) ∧
  (∀ Q ∈ IsMvpolyPolyIdealEqZeroPred2 K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), MatrixLinearNs2376 (IsMvpolyPolyIdealEqZeroPred2 K x) j ↔ AlgebraicIndependent K (x ∘ j)
def IsArtinGaloisExistsPred448 : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def IsAbsExistsPred170 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, PolynomialRingsDegreesNs E d fun c => σ i (x c)) ∧
      PolynomialRingsDegreesNs E d x ∧ ∀ i i', ConvexMeasureNs1122 (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def MvpolyPolyIdealStruct104 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def IsMvpolyPolyCoeffExistsPred8 : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → PolynomialRingsDegreesNs (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ AlgebraicNumbers) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers x), eval x' G ≠ 0 ∧ PolynomialRingsDegreesNs ⊥ (e * d) x'

def WittSubspaceWeightNs10 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), ArtinGaloisStruct628 X 𝓕 →
  (∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∩ Z)) ∧
  (∀ W, Closed2 X 𝓕 W → {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, Subvariety X 𝓕 W → IsGreatest (chains_2 X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def ArtinGaloisNs32 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop),
  ArtinGaloisStruct628 X 𝓕 → IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 → IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 → AtypFinite X 𝓕 PolynomialRingsNs272
def ArtinGaloisNs3102 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), CoreArithmeticNs262 X 𝓕 R →
  CoreArithmeticNs262 X 𝓕 (flip R) ∧ ∀ W, Closed2 X 𝓕 W → Closed2 X 𝓕 (IsAbsExistsPred156 R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ IsAbsExistsPred156 R W)) ∧
    IsAbsExistsPred156 (flip R) (IsAbsExistsPred156 R W) = W ∧ (Subvariety X 𝓕 W → Subvariety X 𝓕 (IsAbsExistsPred156 R W)) ∧
    chains_2 X 𝓕 (IsAbsExistsPred156 R W) = chains_2 X 𝓕 W
def AbsStruct64 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop), ArtinGaloisStruct628 X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, Closed2 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed2 X 𝓕 (a γ '' W)) →
  (∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W) →
  (∀ S, PolynomialRingsNs272 S → ∀ γ ∈ Γ, PolynomialRingsNs272 (a γ '' S)) → (∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = IsAbsExistsPred10 a Γ S) → IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 →
  ArtinGaloisStruct628 X 𝓕' ∧ (∀ W, Subvariety X 𝓕 W → Subvariety X 𝓕' (IsAbsExistsPred10 a Γ W)) ∧ chains_2 X 𝓕' X = chains_2 X 𝓕 X ∧
    IsAbsExistsPred300 X 𝓕' h_step_hyp_12926 ∧ (IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 → IsAbsEqPred30 X 𝓕' h_step_hyp_12926)

def CoreArithmeticNs234 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ArtinGaloisNs80 X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ polynomial_rings_iff_lem_218 θ, ∀ f' ∈ polynomial_rings_iff_lem_218 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    Subvariety X (polynomial_rings_iff_lem_218 θ) {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, Subvariety X (polynomial_rings_iff_lem_218 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (mvpolyPolyIdealDef_66 θ c₀ W).IsPrime ∧ IsAbsMvpolyPolyEqZeroPred X θ (mvpolyPolyIdealDef_66 θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ mvpolyPolyIdealDef_66 θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), mvpolyPolyIdealDef_66 θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ IsAbsMvpolyPolyEqZeroPred X θ P, θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety X (polynomial_rings_iff_lem_218 θ) (IsAbsMvpolyPolyEqZeroPred X θ P) ∧ mvpolyPolyIdealDef_66 θ c₀ (IsAbsMvpolyPolyEqZeroPred X θ P) = P)
def ArtinGaloisStruct496 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ArtinGaloisNs80 X θ 𝒯 → ArtinGaloisStruct628 X (polynomial_rings_iff_lem_218 θ) ∧
  ∀ W c₀, Subvariety X (polynomial_rings_iff_lem_218 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (polynomial_rings_iff_lem_218 θ) W = IsMvpolyPolyIdealExistsPred70 (mvpolyPolyIdealDef_66 θ c₀ W)
def PolynomialRingsNs1298 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, Closed2 X (polynomial_rings_iff_lem_218 θ) W → (∃ s : Finset ℂ, Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, IsMvpolyPolySubmoduleEqZeroPred θ K W → Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ polynomial_rings_iff_lem_218 θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, linear_recurrence_le_lem θ c₀ τ c ∈ K) →
    (∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → IsMvpolyPolySubmoduleEqZeroPred θ K W
def BinaryPolynomial : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ArtinGaloisNs80 X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), Subvariety X (polynomial_rings_iff_lem_218 θ) W → K.Countable → ∃ p ∈ W, W ⊆ core_arithmetic_eq_lem_236 X θ K p) ∧
  (IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, Subvariety X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → mvpolyPolyIdealDef_66 θ c₀ (core_arithmetic_eq_lem_236 X θ K p) = IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) ∧
      ∀ r, r ≤ dim X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p ∘ j))
def MatrixLinearNs1854 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, core_arithmetic_eq_lem_236 X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ core_arithmetic_eq_lem_236 X θ K p →
    defect X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W = dim X (polynomial_rings_iff_lem_218 θ) (sp p) - dim X (polynomial_rings_iff_lem_218 θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → CoreArithmeticNs262 X (polynomial_rings_iff_lem_218 θ) (ArtinGaloisNs4 X θ σ) ∧ ∀ p p', ArtinGaloisNs4 X θ σ p p' →
    dim X (polynomial_rings_iff_lem_218 θ) (sp p') = dim X (polynomial_rings_iff_lem_218 θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      core_arithmetic_eq_lem_236 X θ K p' = core_arithmetic_eq_lem_236 X θ K p ∧ ∀ V, Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (CoreArithmeticNs78 X θ sp V p' → CoreArithmeticNs78 X θ sp V p)
def CoreArithmeticNs1156 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → IsArtinGaloisExistsPred264 X θ sp CoreArithmeticNs2664 ⊥ →
    ∀ s : Finset ℂ, IsArtinGaloisExistsPred264 X θ sp CoreArithmeticNs2664 (Subfield.closure (s : Set ℂ))
def PolynomialRingsNs612 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → AbelianHeightsNs6 X θ sp CoreArithmeticNs2664 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  IsArtinGaloisExistsPred264 X θ sp CoreArithmeticNs2664 E → ∀ V, Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (linear_recurrence_le_lem θ c₀ p c)) ∧ ¬ CoreArithmeticNs78 X θ sp V p ∧ S = sp p}.Finite
def ArtinGaloisNs2836 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V → ∀ p ∈ X, Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V (core_arithmetic_eq_lem_236 X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p ∘ j) →
    ¬ CoreArithmeticNs78 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = linear_recurrence_le_lem θ c₀ p (j i) * θ τ c₀} p
def ArtinGaloisStruct82 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  ArtinGaloisNs80 X θ 𝒯 → Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → IsArtinGaloisExistsPred264 X θ sp CoreArithmeticNs2664 ⊥ → AbelianHeightsNs6 X θ sp CoreArithmeticNs2664 → IsAbsEqPred30 X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272
end F

end MatrixLinearNs2372
