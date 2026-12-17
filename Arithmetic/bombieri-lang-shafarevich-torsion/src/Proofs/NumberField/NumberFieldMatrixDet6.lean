import Proofs.Scheme.SchemeNumberFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : aux_decl_563} (X : ℕ) (A B : AuxNs6036 K)

def AuxNs471 : Prop := ∃ l : List (AuxNs6036 K), l.length ≤ X ∧ ∀ B : AuxNs6036 K, B.aux_decl_432 = A.aux_decl_432 →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K aux_sym_335) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def auxDef_218 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K aux_sym_335) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def AuxNs56 : Prop := ∀ n, X < n → ∀ φ : AuxStruct92 A → AuxStruct92 B, auxDef_3940 n φ →
  (∀ s P, P ^ n = 1 → φ (aux_sym_47 s P) = aux_sym_47 s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K aux_sym_335) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.aux_decl_432 → ℂ) →+ Additive (A.AuxStruct13 σ))
def complex_deriv_aux : Prop := ∃ (U : _) (t : Fin A.aux_decl_432 → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => aux_sym_42 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => aux_sym_42 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem aux_iff_lem_377 (Λ) : A.ringHomComplexDerivDef σ Λ ↔
    ∃ u : _ →+ Additive (A.AuxStruct13 σ), u.ker = Λ ∧ complex_deriv_aux u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def auxDef_9782 {I : Type} [Fintype I] (P : Matrix (Fin A.aux_decl_432) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def AuxNs3002 : Prop := ∀ σ (u : _ →+ Additive (A.AuxStruct13 σ)), complex_deriv_aux u →
  ∃ (P : _) (j : AuxNs4330 A.aux_decl_432 ℝ) (E : _), AuxNs146 u.ker P j ∧ auxDef_65 j E ∧ E.det ≤ X ∧ auxDef_9782 u P E

def auxDef_11555 : Prop := ∀ g d (K : aux_decl_563) [NumberField K] (A B : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 ≤ g →
  B.aux_decl_432 ≤ g → AuxNs471 (bound g d) A ∧ auxDef_218 (bound g d) A B ∧ AuxNs56 (bound g d) A B ∧
    AuxNs3002 (bound g d) A

def numberFieldFinrankFinsetDef_8 : Prop := ∀ g d, ∃ S : Finset (AuxNs4330 g ℝ), S.card ≤ bound g d ∧
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 = g → ∀ σ Λ P (j : AuxNs4330 g ℝ),
    A.ringHomComplexDerivDef σ Λ → AuxNs146 Λ P j → IsLieAbelian (aux_sym_5093 j) → ∃ P', ∃ j' ∈ S, AuxNs146 Λ P' j'

variable {A} in
def matrixAlgHomZmodDef_3 {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* AuxStruct92 A) (s : aux_sym_335 ≃ₐ[K] aux_sym_335)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, aux_sym_47 s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def matrixZmodCardDef : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* AuxStruct92 A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, matrixAlgHomZmodDef_3 e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, matrixAlgHomZmodDef_3 e s a.1}

def AuxNs2272 : Prop := ∀ d (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 = 1 →
  auxDef_13552 (aux_sym_2528 A) ℤ → matrixZmodCardDef (bound 1 d) A

end aux_sym_9716
