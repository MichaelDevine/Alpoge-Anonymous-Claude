import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6
import Proofs.ArtinGalois.ArtinGaloisFrobeniusNs4FrobeniusCoeff42
import Proofs.MatrixLinear.WittSubspaceNs344MatrixLinearLe
import Proofs.ArtinGalois.WittSubspaceNs60WittSubspaceMem

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

structure Data2 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (WittSubspaceNs46 p)
  num : β → MvPolynomial α (WittSubspaceNs46 p)
  ρ : κ → MvPolynomial α (WittSubspaceNs46 p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  core_arithmetic_le_lem_538 : 0 < n
  mvpoly_poly_sum_mem_lem_30 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  prop_fld_1734 : c ^ 3 ≤ k'
  tot_deg_le_fld_6 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  tot_deg_le_fld : ∀ i, (ρ i).totalDegree ≤ N
  prop_fld_636 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  prop_fld_728 : coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den ≠ 0
  T : MatrixLinearNs166 (AlgClosureLoc6 p) n (α ⊕ β) →ₗ[AlgClosureLoc6 p] MatrixLinearNs166 (AlgClosureLoc6 p) n (α ⊕ β)
  matrix_le_lem_58 : ∀ F A, T (pull p (AlgClosureLoc6 p) n .inl F * A) = pull p (AlgClosureLoc6 p) n .inl F * T A
  T_one : T 1 = coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den ^ n
  nat_deg_le_lem_14 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω δ →
    T A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  prop_fld_1994 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b → IsMvpolyPolyNeZeroPred8 p (AlgClosureLoc6 p) n den num A →
    coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      submoduleAbsDef_20 p (AlgClosureLoc6 p) n b (rel p (AlgClosureLoc6 p) n den num) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (b + n * N * b : ℕ)
  prime_prop_lem_34 : InjStruct36 p (AlgClosureLoc6 p) n
  abs_eq_lem_1488 : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred
  generic : PolynomialRingsNs1424

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

def coeffDef_80 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α := (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α)

def wittDef_108 : ArtinGaloisNs1088 p α D.Field := fun a =>
  WittVector.map (algebraMap (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field) (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p) a)

def wittDef_94 : WittVector p D.Field := Ring.inverse (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 D.den)

def core_arithmetic_nonempty_lem : ArtinGaloisNs1088 p (α ⊕ β) D.Field := Sum.elim D.wittDef_108 fun l => D.wittDef_94 * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.num l)

def submoduleDef_28 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β) →ₐ[AlgClosureLoc6 p] D.Field := ev (AlgClosureLoc6 p) _ D.core_arithmetic_nonempty_lem

def submodule_abs_le_of_matrix_lem (b : ℝ) : Submodule (AlgClosureLoc6 p) D.Field := wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) D.n (fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) b

def primePrimeDef : Submodule (AlgClosureLoc6 p) D.Field := submodulePrimeDef_6 p (AlgClosureLoc6 p) D.n D.k fun i => wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.ρ i)

def IsSubmoduleSubmoduleExistsPred (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.submodule_abs_le_of_matrix_lem D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β), P ∈ IsSubmoduleAbsLePred p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ IsSubmoduleAbsLePred p _ _ 1 D.k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 D.k ∧
      q ∈ Submodule.span (AlgClosureLoc6 p) {D.submoduleDef_28 P} * D.submodule_abs_le_of_matrix_lem D.k ⊔ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k ∧
      D.submoduleDef_28 (P - coeffDef_60 p (AlgClosureLoc6 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k

def mvpoly_poly_exists_lem_6 : ArtinGaloisNs1088 p (Option (β ⊕ κ)) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) (IsMvpolyPolyPropPred212 D.den D.num D.ρ i)

def norm_iff_lem (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def polynomialRingsDef_1234 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def log_exp_le_of_norm_lem_12 (j : ℕ) : Submodule (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  submoduleMvpolyPolyDef_8 p D.n D.k' (IsMvpolyPolyPropPred212 D.den D.num D.ρ) D.norm_iff_lem D.polynomialRingsDef_1234 D.τ D.bound j

def submoduleDef_74 : Submodule (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) := submoduleAbsDef_20 p (AlgClosureLoc6 p) D.n D.k' D.mvpoly_poly_exists_lem_6

def mvpolyPolyDef_1170 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α →ₐ[AlgClosureLoc6 p] MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (AlgClosureLoc6 p) D.n fun a => .inl (.inl a)

def wittSubspaceDef_156 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β) →ₐ[AlgClosureLoc6 p] MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (AlgClosureLoc6 p) D.n .inl

def core_arithmetic_eq_lem_70 : ℕ := (D.N + 2) * (D.k + 1)

def mvpolyPolyMvpolyDef_354 (a : ℕ) : ℕ := D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len

def wittSubspaceDef_246 : ℕ := 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len)

def artinGaloisDef_1110 : ℕ := D.n * D.wittSubspaceDef_246

def MatrixLinearNs1690 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ a) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a), ∀ Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y →
    D.mvpolyPolyDef_1170 Q ∈ (D.log_exp_le_of_norm_lem_12 (3 * a) ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ)

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
