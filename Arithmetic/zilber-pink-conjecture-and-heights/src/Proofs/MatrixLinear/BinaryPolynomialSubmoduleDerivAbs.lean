import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearStruct116

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix
open Lie (matrix_linear_le_of_matrix_lem_2 Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsSubmoduleDerivAbsExistsPred : Prop := MatrixLinearStruct116 fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ CoreArithmeticNs1920 m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : MatrixMatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : CoreArithmeticNs3798 n K) where
  Z : CoreArithmeticNs3798 n K
  𝔢 : CoreArithmeticNs3798 n K
  𝔰 : CoreArithmeticNs3798 n K
  e : Fin n → CoreArithmeticNs1920 n K
  ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  det_has_deriv_eq_lem_2 : SubmoduleAbsStruct L c₀ Z 𝔢 U 𝔰
  tor : WittSubspaceNs24 L O β Z 𝔰 e
  threeSiteGhzOrWittVar : β ∈ O ∧ CoreArithmeticNs466 L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (matrix_linear_le_of_matrix_lem_2 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (ArtinGaloisNs846 O x → IsMatrixMemPred10 O (β • ρ x)) ∧
    ((∀ a ∈ U, IsMatrixMemPred10 O (ρ a) → (ρ x * ρ a).trace ∈ O) → IsMatrixMemPred10 O (β • ρ x))
  grp : ∀ γ ∈ Γ, IsMatrixMemPred10 O γ.1.1 ∧ IsMatrixMemPred10 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.MatrixLinearNs1724 {n : ℕ} {L : MatrixMatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : CoreArithmeticNs3798 n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, IsMatrixMemPred10 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, IsMatrixMemPred10 O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def TensorLiouvilleNs18 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (matrix_linear_nonempty_lem_12 L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.MatrixLinearNs1724 → CoreArithmeticNs466 L O ((c.factorial * β) ^ c) U

end PureShimura.BinaryPolynomial
