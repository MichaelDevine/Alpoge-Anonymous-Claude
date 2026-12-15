import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open Metric
open scoped MatrixGroups

noncomputable section

def matrixLinearDef_730 (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => MatrixLinearNs4

def matrixLinearDef_112 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) : ℂ → Fin n → ℂ :=
  fun u => arithmeticAction γ (P.β u)

def IsMvpolyPolyCoeffEqZeroPred2 {n : ℕ} (C : CoreArithmeticNs2430 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), Over P C ∧ α = matrixLinearDef_112 γ P

def CoreArithmeticNs3170 {n : ℕ} (α0 : ArtinGaloisNs1844 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (matrixLinearDef_730 n) →
    ((∀ u ∈ MatrixLinearNs4, F (α u) = 0) ↔ ∀ u ∈ MatrixLinearNs4, F (α0.β u) = 0)

def IsMatrixLinearEqPred1986 {n : ℕ} (α0 : ArtinGaloisNs1844 n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, CoreArithmeticNs3170 α0 α → CoreArithmeticNs3170 α0 (fun u => arithmeticAction γ (α u))

structure ConvexMeasureNs30 (n : ℕ) where
  C : CoreArithmeticNs2430 n
  α0 : ArtinGaloisNs1844 n
  S0 : Finset (Fin n)
  val_fld_1804 : Over α0 C
  val_fld_3680 : S0.Nonempty
  val_fld_6340 : S0 ⊆ C.S

def IsMatrixLinearIffPred18 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (α0 : ArtinGaloisNs1844 n) (α α' : ℂ → Fin n → ℂ), IsMvpolyPolyCoeffEqZeroPred2 C α → IsMvpolyPolyCoeffEqZeroPred2 C α' →
    ¬ (α '' MatrixLinearNs4 ∩ α' '' MatrixLinearNs4).Countable → (CoreArithmeticNs3170 α0 α ↔ CoreArithmeticNs3170 α0 α')

def IsAbsMemPred14 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (α : ℂ → Fin n → ℂ), IsMvpolyPolyCoeffEqZeroPred2 C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ MatrixLinearNs4 ∧ α u = z}.Countable

def IsAbsExistsPred374 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (α0 : ArtinGaloisNs1844 n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → IsMvpolyPolyCoeffEqZeroPred2 C α →
    CoreArithmeticNs3170 α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, IsMvpolyPolyCoeffEqZeroPred2 C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ MatrixLinearNs4 →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ MatrixLinearNs4, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ CoreArithmeticNs3170 α0 (A (pick u)))}.Countable

def IsMatrixLinearEqPred1694 : Prop :=
  ∀ (n : ℕ) (α0 : ArtinGaloisNs1844 n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    CoreArithmeticNs3170 α0 α → CoreArithmeticNs3170 α0 (fun u => arithmeticAction γ (α u)) → IsMatrixLinearEqPred1986 α0 γ

def IsMatrixLinearEqPred872 : Prop :=
  ∀ (n : ℕ) (α0 : ArtinGaloisNs1844 n) (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n),
    CoreArithmeticNs3170 α0 (matrixLinearDef_112 γ P) →
      CoreArithmeticNs3170 α0 (matrixLinearDef_112 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def polynomialRingsDef_1182 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n) (i : Fin n), i ∈ X.C.S →
    MatrixLinearNs4 ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : IsMvpolyPolyCoeffEqZeroPred2 X.C α ∧ CoreArithmeticNs3170 X.α0 α), (fun u => α u i) '' MatrixLinearNs4)

def matrix_linear_le_of_matrix_lem_2 (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def mvpolyPolyDef_638 (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def mvpolyPolyDef_1004 {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def deriv_sum_eq_of_coeff_lem {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => mvpolyPolyDef_1004 (ξ k) k

def matrixDef_452 {σ : Type} (ξ val_fld_48 : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => matrix_linear_le_of_matrix_lem_2 (ξ k) (val_fld_48 k)

def IsMvpolyPolyAbsEqZeroPred6 {n : ℕ} (α0 : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def IsAbsMemPred {n : ℕ} (α0 : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ IsMvpolyPolyAbsEqZeroPred6 α0 S0, deriv_sum_eq_of_coeff_lem ξ Q ∈ IsMvpolyPolyAbsEqZeroPred6 α0 S0}

def cont_measurable_norm_eq_lem (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def matrixLinearDef_296 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • cont_measurable_norm_eq_lem (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def MatrixLinearStruct142 : Prop :=
  ∀ (σ : Type) (ξ val_fld_48 : σ → Fin 3 → ℚ), deriv_sum_eq_of_coeff_lem (matrixDef_452 ξ val_fld_48) = ⁅deriv_sum_eq_of_coeff_lem ξ, deriv_sum_eq_of_coeff_lem val_fld_48⁆

def IsMatrixLinearMemPred24 : Prop :=
  ∀ (n : ℕ) (α0 : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)),
    0 ∈ IsAbsMemPred α0 S0 ∧ (∀ ξ ∈ IsAbsMemPred α0 S0, ∀ val_fld_48 ∈ IsAbsMemPred α0 S0, ξ + val_fld_48 ∈ IsAbsMemPred α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ IsAbsMemPred α0 S0, q • ξ ∈ IsAbsMemPred α0 S0) ∧
        ∀ ξ ∈ IsAbsMemPred α0 S0, ∀ val_fld_48 ∈ IsAbsMemPred α0 S0, matrixDef_452 ξ val_fld_48 ∈ IsAbsMemPred α0 S0

def IsMatrixLinearMemPred10 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n) (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), Over P X.C →
    CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P) → matrixLinearDef_296 γ P X.S0 ∈ IsAbsMemPred X.α0 X.S0

def IsMatrixLinearExistsPred608 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), Over P X.C ∧ CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ matrixLinearDef_296 γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), Over P X.C ∧ CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ matrixLinearDef_296 γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def IsMatrixLinearExistsPred294 {n : ℕ} (X : ConvexMeasureNs30 n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨i, hi⟩ = p

def IsMatrixLinearEqPred1690 : Prop := ∀ (n : ℕ) (X : ConvexMeasureNs30 n), IsMatrixLinearExistsPred294 X

def IsSubmoduleNePred : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, matrix_linear_le_of_matrix_lem_2 r p ∈ J) → J ≠ ⊥ → J = ⊤

def IsMatrixLinearExistsPred334 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n), IsMatrixLinearExistsPred294 X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def IsMatrixLinearExistsPred434 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n), IsMatrixLinearExistsPred294 X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) ∧
          ∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def matrixDef_328 (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def sumDef_468 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def matrixLinearDef_212 (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def ArtinGaloisNs2456 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  matrixLinearDef_212 (sumDef_468 θ ![z ^ 2, -2 * z, 1]) w

def discrDef_18 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def MatrixLinearNs1182 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := ArtinGaloisNs2456 θ z w ^ 6 * discrDef_18 z * discrDef_18 w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def IsMatrixLinearLtPred64 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • cont_measurable_norm_eq_lem a c → θ ![0, 0, 1] = mu • cont_measurable_norm_eq_lem a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • matrixDef_328 a c a' c'

def IsMatrixLinearLtPred10 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • cont_measurable_norm_eq_lem a c → θ ![0, 0, 1] = mu • cont_measurable_norm_eq_lem a' c' →
        ∀ z w : ℂ, ArtinGaloisNs2456 θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def IsMatrixLinearEqPred1024 : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (matrixLinearDef_296 γ P S0 k) = matrixLinearDef_296 (γ' * γ) P S0 k

def IsMatrixLinearNePred8 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) →
      (∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), IsMatrixLinearEqPred1986 X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def IsMatrixLinearMemPred26 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ MatrixLinearNs4, ∀ w ∈ MatrixLinearNs4, MatrixLinearNs1182 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w) = MatrixLinearNs1182 θ z w

def IsMatrixLinearEqZeroPred8 : Prop :=
  ∀ (n : ℕ) (X : ConvexMeasureNs30 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) →
      (∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ MatrixLinearNs4, MatrixLinearNs1182 θ (X.α0.β u i) (X.α0.β u k) = 0

def MatrixLinearNs1428 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (α0 : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ MatrixLinearNs4, IsDetMatrixLtPred g (α0.β u k) (α0.β u i)

def IsMatrixLinearEqPred474 : Prop := MatrixLinearNs1428

def IsMatrixLinearEqPred1994 : Prop :=
  (IsMatrixLinearIffPred18 ∧ IsAbsMemPred14 ∧ IsAbsExistsPred374 ∧ IsMatrixLinearEqPred1694 ∧ IsMatrixLinearEqPred872) ∧ polynomialRingsDef_1182 ∧ (MatrixLinearStruct142 ∧ IsMatrixLinearMemPred24 ∧ IsMatrixLinearMemPred10 ∧ IsMatrixLinearExistsPred608 ∧ IsMatrixLinearEqPred1690) ∧ (IsSubmoduleNePred ∧ IsMatrixLinearExistsPred334 ∧ IsMatrixLinearExistsPred434) ∧
    (IsMatrixLinearLtPred64 ∧ IsMatrixLinearLtPred10 ∧ IsMatrixLinearEqPred1024 ∧ IsMatrixLinearNePred8 ∧ IsMatrixLinearMemPred26) ∧ IsMatrixLinearEqZeroPred8 ∧ IsMatrixLinearEqPred474

def IsMatrixLinearEqPred1828 : Prop := PolynomialRingsNs360.P.ConvexMeasureNs1344 → PolynomialRingsNs360.P.CoreArithmeticNs2978 → PolynomialRingsNs360.P.CoreArithmeticNs1156 → PolynomialRingsNs360.P.PolynomialRingsNs612 → IsMatrixLinearEqPred1994

theorem core_arithmetic_mem_lem_692 (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem matrix_linear_eq_lem_8088 {n : ℕ} (α0 : ArtinGaloisNs1844 n) : CoreArithmeticNs3170 α0 α0.β := fun _ _ => Iff.rfl

theorem matrix_linear_eq_lem_3610 {n : ℕ} (P : ArtinGaloisNs1844 n) : matrixLinearDef_112 1 P = P.β := by
  funext u k
  simp [matrixLinearDef_112, arithmeticAction, artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem matrix_linear_eq_lem_8072 {n : ℕ} (C : CoreArithmeticNs2430 n) (P : ArtinGaloisNs1844 n) (h : Over P C) : IsMvpolyPolyCoeffEqZeroPred2 C P.β :=
  ⟨1, P, h, (matrix_linear_eq_lem_3610 P).symm⟩

theorem matrix_linear_lt_lem_222 : matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem poly_deriv_lt_lem : matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem poly_deriv_eq_lem_126 (p r : Fin 3 → ℚ) :
    mvpolyPolyDef_638 (matrix_linear_le_of_matrix_lem_2 p r) = mvpolyPolyDef_638 p * Polynomial.derivative (mvpolyPolyDef_638 r) -
      Polynomial.derivative (mvpolyPolyDef_638 p) * mvpolyPolyDef_638 r := by
  simp only [mvpolyPolyDef_638, matrix_linear_le_of_matrix_lem_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem matrix_linear_eq_lem_12246 :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (matrix_linear_le_of_matrix_lem_2 p r) =
      matrix_linear_le_of_matrix_lem_2 ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • cont_measurable_norm_eq_lem 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • cont_measurable_norm_eq_lem 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [cont_measurable_norm_eq_lem])

def matrixLinearDef_656 : CoreArithmeticNs2430 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  poly_fld_2 := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  prop_fld_1472 := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  poly_eq_zero_fld := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def matrixLinearDef_966 : ArtinGaloisNs1844 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  sumDef_200 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  val_fld_6608 := one_pos
  prop_fld_328 := fun _ _ _ => by simp

theorem matrix_linear_eq_lem_4552 : Over matrixLinearDef_966 matrixLinearDef_656 := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [MatrixLinearNs4])
    have h2 := hz (2 * Complex.I) (by simp [MatrixLinearNs4])
    simp only [ArtinGaloisNs1844.β, matrixLinearDef_966, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def matrixLinearDef_698 : ConvexMeasureNs30 1 where
  C := matrixLinearDef_656
  α0 := matrixLinearDef_966
  S0 := Finset.univ
  val_fld_1804 := matrix_linear_eq_lem_4552
  val_fld_3680 := Finset.univ_nonempty
  val_fld_6340 := fun x _ => Finset.mem_univ x

theorem matrix_linear_eq_lem_10746 : Nonempty (ConvexMeasureNs30 1) := ⟨matrixLinearDef_698⟩

end

end PolynomialRingsNs360.I
