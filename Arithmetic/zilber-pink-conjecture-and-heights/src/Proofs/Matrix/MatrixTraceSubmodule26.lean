import Proofs.Polynomial.PolyMatrixDet78

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix
open Lie (aux_sym_1028 Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def traceSubmoduleLinearMapDef_2 : Prop := auxDef_4276 fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ aux_sym_5046 m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : MatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : aux_sym_10453 n K) where
  Z : aux_sym_10453 n K
  𝔢 : aux_sym_10453 n K
  𝔰 : aux_sym_10453 n K
  e : Fin n → aux_sym_5046 n K
  ρ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  aux_sym_8108 : SubmoduleStruct5 L c₀ Z 𝔢 U 𝔰
  tor : AuxNs104 L O β Z 𝔰 e
  aux_sym_3790 : β ∈ O ∧ AuxNs882 L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (aux_sym_1028 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (AuxStruct101 O x → matrixDef_318 O (β • ρ x)) ∧
    ((∀ a ∈ U, matrixDef_318 O (ρ a) → (ρ x * ρ a).trace ∈ O) → matrixDef_318 O (β • ρ x))
  grp : ∀ γ ∈ Γ, matrixDef_318 O γ.1.1 ∧ matrixDef_318 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.AuxNs4273 {n : ℕ} {L : MatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : aux_sym_10453 n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, matrixDef_318 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, matrixDef_318 O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def AuxNs488 : Prop := ∀ n (L : MatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (aux_sym_8060 L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.AuxNs4273 → AuxNs882 L O ((c.factorial * β) ^ c) U

end aux_sym_6671.aux_sym_3199
