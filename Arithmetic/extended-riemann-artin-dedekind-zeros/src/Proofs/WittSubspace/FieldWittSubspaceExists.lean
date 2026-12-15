module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244
public import Proofs.WittSubspace.FieldMatrixEq738
public import Proofs.WittSubspace.FieldWittSubspaceLePart2
public import Proofs.CoreArithmetic.FieldCoreArithmeticLePart2
public import Proofs.WittSubspace.FieldWittSubspaceLePart4
public import Proofs.WittSubspace.FieldWittSubspaceLePart3
public import Proofs.WittSubspace.FieldMatrixEq636
public import Proofs.MatrixLinear.FieldIdealExistsPrime
public import Proofs.MatrixLinear.FieldIdealMemPrime

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem witt_subspace_exists_of_prime_lem_2 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) :
    ∃ u, CoreArithmeticStruct310 T ω ε u :=
  witt_subspace_exists_of_prime_lem_10 T ω hT hε

theorem witt_subspace_prop_of_prime_lem_80 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) :
    T.ConvexMeasureNs26 (u κ) ∧ IsMatrixLePred38 T ω (u κ) :=
  witt_subspace_prop_of_prime_lem_44 T ω hT hε hu

theorem witt_subspace_le_of_matrix_prime_lem_4 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (t : Matrix κ' κ O) :
    matrixMatrixDef_244 T ω t (u κ) ≤ u κ' :=
  core_arithmetic_le_of_matrix_prime_lem_8 T ω hT hε hu t

theorem witt_subspace_eq_of_prime_lem_48 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.ConvexMeasureNs1594 Γ) (g : Γ) : a.app g (u κ) = u κ :=
  core_arithmetic_eq_of_prime_lem_88 T ω hT hε hu a g

theorem witt_subspace_eq_of_prime_lem_26 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  witt_subspace_eq_of_prime_lem_146 T ω hT hε hu hu'

theorem witt_subspace_prop_of_ideal_prime_lem [IsDedekindDomain O] {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O}
    (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsMatrixLePred38 T ω S) (φ : ℝ) (hle : S ≤ T.tensorPower (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    matrixDef_708 T ω a S = T.tensorPower (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have h_mem_hyp_3346 : matrixDef_708 T ω (((P : ℕ) : O) ^ val a) S = T.tensorPower (val a : ℝ) S := by
    have h := padic_val_eq_of_prime_lem_14 T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← h_mem_hyp_3346]
    exact witt_subspace_le_of_ideal_prime_lem_4 T ω hT hu S hS hst φ hle a _
      (fun N => (ideal_exists_of_prime_lem_4 hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 a ha N).1)
  · rw [← h_mem_hyp_3346]
    exact witt_subspace_le_of_ideal_prime_lem_4 T ω hT hu S hS hst φ hle _ a
      (fun N => (ideal_exists_of_prime_lem_4 hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 a ha N).2)

theorem witt_subspace_prop_of_ideal_prime_lem_6 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O}
    (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : IsMatrixLePred38 T ω S) (φ : ℝ) (hle : S ≤ T.tensorPower (-φ) (u' κ))
    (a : O) (ha : ∀ h_ideal_hyp_140 : Ideal O, h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → a ∉ h_ideal_hyp_140) :
    matrixDef_708 T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := witt_subspace_le_of_ideal_prime_lem_4 T ω hT hu' S hS hst φ hle 1 a
    (fun N => ideal_mem_of_prime_lem_28 hε 𝔓 prop_fld_734 hε0 a ha N)
  rwa [witt_subspace_eq_lem_1168] at h1

end AnalyticZeroFree.Field
