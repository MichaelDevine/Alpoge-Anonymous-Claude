import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_10561 : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  AuxNs400 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def complexDef_470 : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : AuxStruct7 g M m) t, AuxNs400 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def mvpolyPolyRingHomDef_14 : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ aux_sym_4240 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ aux_sym_3096.aux_sym_377 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : aux_sym_5475.AuxNs2290 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    aux_sym_4958 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvpolyComplexDef_27 (mvpolyOptionDef J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : aux_sym_4464 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      aux_sym_5475.aux_sym_7206 (Q.P k) (aux_sym_4323 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[AuxNs187 T] L) k, σ (b k) ≠ b k → ∃ x ∈ aux_sym_4464 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * aux_sym_1037 T J) ^ i
def auxDef_538 : Prop := ∀ g M m n, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    AuxNs2555 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = aux_sym_4323 (fun i => val ev (T i)) ∧ aux_decl_162 p.2 = τ ∧ aux_decl_177 p.2 = τ' ∧ p.2.2 = S
def auxDef_10423 : Prop := ∀ g M m n, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → expDef_74 c Y 𝒮
def intermediateFieldComplexCardDef_2 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : AuxStruct27 g L), AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.AuxNs149 I c₀ l ξ →
  (∀ k, G.ζ k ∈ aux_decl_700 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ aux_decl_700 T ∧ 2 ^ g * N * G.U' a ∈ aux_decl_700 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) ∧ ∀ i, aux_sym_4240 T (x i) (X ^ c) (2 ^ X ^ c)
def auxDef_6716 : Prop := ∀ g M m n, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : AuxStruct27 g L), AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.AuxNs149 I c₀ l ξ →
  FiniteDimensional (AuxNs187 T) (G.K T ξ) ∧ Module.finrank (AuxNs187 T) (G.K T ξ) ≤ (X + l) ^ c

end aux_sym_9078.aux_sym_6091
