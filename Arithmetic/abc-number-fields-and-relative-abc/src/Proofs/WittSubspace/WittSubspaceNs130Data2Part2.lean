import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem
import Proofs.WittSubspace.CoreArithmeticNs1322Prime100Part2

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
  nat_deg_le_lem_14 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω δ →
    T A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  prop_fld_1994 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b → IsMvpolyPolyNeZeroPred8 p (AlgClosureLoc6 p) n den num A →
    coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      submoduleAbsDef_20 p (AlgClosureLoc6 p) n b (rel p (AlgClosureLoc6 p) n den num) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (b + n * N * b : ℕ)
  prime_prop_lem_34 : InjStruct36 p (AlgClosureLoc6 p) n
  abs_eq_lem_1488 : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred
  generic : PolynomialRingsNs1424

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

def coeffDef_80 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α := (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α)

def wittDef_108 : ArtinGaloisNs1088 p α D.Field := fun a =>
  WittVector.map (algebraMap (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field) (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p) a)

def wittDef_94 : WittVector p D.Field := Ring.inverse (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 D.den)

def core_arithmetic_nonempty_lem : ArtinGaloisNs1088 p (α ⊕ β) D.Field := Sum.elim D.wittDef_108 fun l =>
    D.wittDef_94 * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.num l)

def submoduleDef_28 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β) →ₐ[AlgClosureLoc6 p] D.Field := ev (AlgClosureLoc6 p) _ D.core_arithmetic_nonempty_lem

def submodule_abs_le_of_matrix_lem (b : ℝ) : Submodule (AlgClosureLoc6 p) D.Field :=
  wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) D.n (fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) b

def primePrimeDef : Submodule (AlgClosureLoc6 p) D.Field :=
  submodulePrimeDef_6 p (AlgClosureLoc6 p) D.n D.k fun i => wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.ρ i)

def IsSubmoduleSubmoduleExistsPred (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.submodule_abs_le_of_matrix_lem D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β), P ∈ IsSubmoduleAbsLePred p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ IsSubmoduleAbsLePred p _ _ 1 D.k ∧
        R ∈ IsSubmoduleAbsLePred p _ _ 1 D.k ∧
      q ∈ Submodule.span (AlgClosureLoc6 p) {D.submoduleDef_28 P} * D.submodule_abs_le_of_matrix_lem D.k ⊔ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k ∧
      D.submoduleDef_28 (P - coeffDef_60 p (AlgClosureLoc6 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k

def mvpoly_poly_exists_lem_6 : ArtinGaloisNs1088 p (Option (β ⊕ κ)) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) (IsMvpolyPolyPropPred212 D.den D.num D.ρ i)

def norm_iff_lem (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def polynomialRingsDef_1234 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def log_exp_le_of_norm_lem_12 (j : ℕ) : Submodule (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  submoduleMvpolyPolyDef_8 p D.n D.k' (IsMvpolyPolyPropPred212 D.den D.num D.ρ) D.norm_iff_lem D.polynomialRingsDef_1234 D.τ D.bound j

def submoduleDef_74 : Submodule (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) := submoduleAbsDef_20 p (AlgClosureLoc6 p) D.n D.k' D.mvpoly_poly_exists_lem_6

def mvpolyPolyDef_1170 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α →ₐ[AlgClosureLoc6 p] MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (AlgClosureLoc6 p) D.n fun a => .inl (.inl a)

def wittSubspaceDef_156 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β) →ₐ[AlgClosureLoc6 p] MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (AlgClosureLoc6 p) D.n .inl

def core_arithmetic_eq_lem_70 : ℕ := (D.N + 2) * (D.k + 1)

def mvpolyPolyMvpolyDef_354 (a : ℕ) : ℕ := D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 *
    (D.H + 2) ^ D.len

def wittSubspaceDef_246 : ℕ := 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len)

def artinGaloisDef_1110 : ℕ := D.n * D.wittSubspaceDef_246

def MatrixLinearNs1690 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ a) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a), ∀ Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y →
    D.mvpolyPolyDef_1170 Q ∈ (D.log_exp_le_of_norm_lem_12 (3 * a) ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ)

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace CoreArithmeticNs190

theorem tot_deg_le_of_mvpoly_poly_lem_278 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_log_height_hyp : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_step_hyp_26740 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_le_hyp_1842 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_le_hyp_10968 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_le_hyp_10968 (Nat.le_mul_of_pos_right _ h_step_hyp_26740)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_le_hyp_1842) h_log_height_hyp
    _ = (s * h) ^ 10 := by ring

end CoreArithmeticNs190

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

theorem polynomial_rings_le_lem_754 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.mvpoly_poly_sum_mem_lem_30]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem polynomial_rings_le_lem_678 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.polynomial_rings_le_lem_754
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.prop_fld_1734

theorem polynomial_rings_le_lem_1676 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.mvpoly_poly_sum_mem_lem_30]
  exact CoreArithmeticNs190.tot_deg_le_of_mvpoly_poly_lem_278 D.N D.n D.k D.t D.H D.len

theorem polynomial_rings_le_lem_606 {a : ℕ} (ha : a < D.len) :
    D.mvpolyPolyMvpolyDef_354 (a + 1) + D.core_arithmetic_eq_lem_70 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.mvpolyPolyMvpolyDef_354 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold mvpolyPolyMvpolyDef_354
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem polynomial_rings_le_lem_1636 {a : ℕ} (ha : a ≤ D.len) :
    D.mvpolyPolyMvpolyDef_354 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.wittSubspaceDef_246 := by
  have hk : (D.N + 1) * D.k ≤ D.core_arithmetic_eq_lem_70 := by unfold core_arithmetic_eq_lem_70; nlinarith
  unfold mvpolyPolyMvpolyDef_354 wittSubspaceDef_246
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len +
          D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.core_arithmetic_eq_lem_70 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (D.len + 1) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := by ring

theorem polynomial_rings_le_lem_1308 : (D.H + 2) ^ D.len * D.k ≤ D.mvpolyPolyMvpolyDef_354 D.len := by
  have hk : D.k ≤ D.core_arithmetic_eq_lem_70 := by unfold core_arithmetic_eq_lem_70; nlinarith
  unfold mvpolyPolyMvpolyDef_354
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.core_arithmetic_eq_lem_70]
  exact Nat.mul_le_mul_left _ hk

theorem polynomial_rings_le_lem_1612 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.core_arithmetic_eq_lem_70 ≤
    D.wittSubspaceDef_246 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold wittSubspaceDef_246
  calc (D.H + 2) ^ (a + 1) * D.core_arithmetic_eq_lem_70 ≤ (D.H + 2) ^ (2 * D.len) * D.core_arithmetic_eq_lem_70 :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.core_arithmetic_eq_lem_70) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := by ring

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem witt_subspace_eq_lem_3422 : D.core_arithmetic_nonempty_lem ∘ Sum.inl = D.wittDef_108 := rfl

private theorem witt_subspace_eq_lem_284 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) :
    ev (AlgClosureLoc6 p) (fun _ : α => D.n) D.wittDef_108 F = algebraMap _ D.Field F := by
  have h : ev (AlgClosureLoc6 p) (fun _ : α => D.n) D.wittDef_108 =
      IsScalarTower.toAlgHom (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, IsScalarTower.coe_toAlgHom', wittDef_108, WittVector.map_coeff]
    simp [threeSiteGhzOrWittVar, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem witt_eq_of_mvpoly_poly_lem_4 (P : MvPolynomial α (WittSubspaceNs46 p)) :
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 P =
      WittVector.map (algebraMap (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field)
          (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) P) := by
  rw [wittMvpolyPolyDef_6, wittMvpolyPolyDef_6, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem witt_subspace_eq_lem_3476 : pull p (AlgClosureLoc6 p) D.n .inl D.coeffDef_80 = coeffDef_64 p (AlgClosureLoc6 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_of_mvpoly_lem (p := p) (K := AlgClosureLoc6 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeffDef_80, map_pow, coeffDef_64, wittMvpolyPolyDef_6, wittMvpolyPolyDef_6, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem witt_prime_coeff_ne_zero_lem : (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [witt_subspace_eq_lem_3422, witt_eq_of_mvpoly_poly_lem_4, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.prop_fld_728 ?_
  rw [← witt_subspace_eq_lem_3476, coeffDef_80, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem witt_subspace_eq_lem_1422 : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 D.den * D.wittDef_94 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.witt_prime_coeff_ne_zero_lem)

theorem witt_subspace_eq_lem_2304 (l : β) :
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) D.den * D.core_arithmetic_nonempty_lem (.inr l) =
        wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) (D.num l) := by
  rw [witt_subspace_eq_lem_3422, show D.core_arithmetic_nonempty_lem (.inr l) =
      D.wittDef_94 * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.num l) from rfl,
    ← mul_assoc, witt_subspace_eq_lem_1422, one_mul]

theorem inj_eq_lem_528 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) : D.submoduleDef_28 (pull p (AlgClosureLoc6 p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [submoduleDef_28, (D.prime_prop_lem_34 Sum.inl Sum.inl_injective).2.2.1, witt_subspace_eq_lem_3422, witt_subspace_eq_lem_284]

theorem submodule_inj_exists_lem : Function.Injective (ev (AlgClosureLoc6 p) (fun _ : α => D.n) (D.core_arithmetic_nonempty_lem ∘ .inl)) := by
  intro F G h
  rw [witt_subspace_eq_lem_3422, witt_subspace_eq_lem_284, witt_subspace_eq_lem_284] at h
  exact IsFractionRing.injective _ _ h

theorem submodule_prop_lem_8 (h : IsPrimePrimeEqPred p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field, D.IsSubmoduleSubmoduleExistsPred 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.core_arithmetic_nonempty_lem D.wittDef_94 D.witt_subspace_eq_lem_1422 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem witt_subspace_eq_lem_2046 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) : D.wittSubspaceDef_156 (pull p (AlgClosureLoc6 p) D.n .inl F) =
    D.mvpolyPolyDef_1170 F := by
  have h1 : pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (AlgClosureLoc6 p) _ (fun s => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => D.n) (AlgClosureLoc6 p) (Sum.inl s)) F := rfl
  rw [wittSubspaceDef_156, mvpolyPolyDef_1170, h1, Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_eq_lem_22]
  simp only [Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_lem_182]
  rfl

private theorem witt_eq_lem_94 (l : β) :
    WittVector.map (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (AlgClosureLoc6 p) D.n D.den D.num l) = D.mvpoly_poly_exists_lem_6 (some (.inl l)) := by
  simp only [rel, mvpoly_poly_exists_lem_6, IsMvpolyPolyPropPred212, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_of_mvpoly_lem,
        Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_lem_182, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_le_hyp_774 : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)}
    {Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α} (hA : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b) (hQ : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b)
    (h : algebraMap _ D.Field D.coeffDef_80 ^ e * D.submoduleDef_28 A = algebraMap _ D.Field Q) :
    D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (e + D.n * (2 * b - 1)) * D.wittSubspaceDef_156 (D.T A) -
      D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b)) * D.mvpolyPolyDef_1170 Q ∈
        D.submoduleDef_74 * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_le_hyp_2858, hpd⟩ : ∃ h_le_hyp_2858, pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) D.coeffDef_80 = h_le_hyp_2858 := ⟨_, rfl⟩
  have h_step_hyp_38314 : coeffDef_64 p (AlgClosureLoc6 p) D.n (β := β) D.den = h_le_hyp_2858 := D.witt_subspace_eq_lem_3476.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_le_hyp_2858 ^ e * A - pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_step_hyp_15664 : ev (AlgClosureLoc6 p) _ D.core_arithmetic_nonempty_lem A' = 0 := by
    change D.submoduleDef_28 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.inj_eq_lem_528, D.inj_eq_lem_528, h, sub_self]
  have h_mem_hyp_1406 : IsMvpolyPolyNeZeroPred8 p (AlgClosureLoc6 p) D.n D.den D.num A' :=
    D.generic p (AlgClosureLoc6 p) α β D.Field D.n D.den D.num D.core_arithmetic_nonempty_lem A' D.core_arithmetic_le_lem_538 D.submodule_inj_exists_lem
        D.witt_prime_coeff_ne_zero_lem
      D.witt_subspace_eq_lem_2304 h_step_hyp_15664
  have h_step_hyp_52744 := D.prime_prop_lem_34 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_step_hyp_24666 : pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b :=
    h_step_hyp_52744.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have deriv_coeff_nat_deg_le_lem_6 : h_le_hyp_2858 ^ e ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (e * D.N : ℕ) := by
    have := abs_mem_lem_232 (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.artin_galois_prop_of_witt_mvpoly_lem_20 (β := β) D.core_arithmetic_le_lem_538 D.tot_deg_le_fld_6) e
    rw [h_step_hyp_38314] at this
    simpa [Nat.cast_mul] using this
  have h_mem_hyp_316 : A' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 deriv_coeff_nat_deg_le_lem_6 hA) ?_)
      (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 h_step_hyp_24666 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.prop_fld_1994 (2 * b) A' (by omega) h_mem_hyp_316 h_mem_hyp_1406
  rw [h_step_hyp_38314] at hT
  have h_step_hyp_40358 : D.T A' = h_le_hyp_2858 ^ e * D.T A - pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_hyp_2858 ^ D.n := by
    have h_step_hyp_9322 : D.T (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_hyp_2858 ^ D.n := by
      rw [← mul_one (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q), D.matrix_le_lem_58, D.T_one, mul_one, h_step_hyp_38314]
    rw [hA', map_sub, h_step_hyp_9322, ← hpd, ← map_pow, D.matrix_le_lem_58]
  have h_eq_hyp_322 : h_le_hyp_2858 ^ (e + D.n * (2 * b - 1)) * D.T A - h_le_hyp_2858 ^ (D.n * (2 * b)) * pull p (AlgClosureLoc6 p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      h_le_hyp_2858 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_step_hyp_40358, h2]
    ring
  have h_step_hyp_34084 : (submoduleAbsDef_20 p (AlgClosureLoc6 p) D.n (2 * b) (rel p (AlgClosureLoc6 p) D.n D.den D.num)).map
      D.wittSubspaceDef_156.toLinearMap ≤ D.submoduleDef_74 :=
    ((D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.mvpoly_poly_exists_lem_6 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.witt_eq_lem_94 l]).trans (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.artin_galois_le_of_prime_lem_20 h_le_hyp_774 _)
  have IsPolyCoeffNatDegLePred6 : ∀ c : ℝ, (IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c).map D.wittSubspaceDef_156.toLinearMap ≤ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.wittSubspaceDef_156.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← h_eq_hyp_322] at h1
  have h2 := mul_le_mul' h_step_hyp_34084 (IsPolyCoeffNatDegLePred6 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.witt_subspace_eq_lem_2046,
    D.witt_subspace_eq_lem_2046] at h2
  exact h2

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end
