module
public import Proofs.Matrix.MatrixIdealEnnreal2
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq18
public import Proofs.Matrix.MatrixSubmoduleIdealLe
public import Proofs.Matrix.MatrixEnnrealLe
public import Proofs.Matrix.MatrixSubmoduleIdealLe2
public import Proofs.Matrix.MatrixSubmoduleLinearMapLe5
public import Proofs.Matrix.MatrixEnnrealFinsuppEq
public import Proofs.Submodule.SubmoduleIdealEnnrealEq
public import Proofs.Submodule.SubmoduleIdealEnnrealEq2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_exists_lem_66 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) :
    ∃ u, auxDef_8472 T ω ε u :=
  aux_exists_lem_291 T ω hT hε

theorem aux_lem_30762 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) :
    T.AuxNs94 (u κ) ∧ auxDef_13445 T ω (u κ) :=
  aux_lem_15940 T ω hT hε hu

theorem le_of_matrix_lem_93 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (t : Matrix κ' κ O) :
    matrixDef_296 T ω t (u κ) ≤ u κ' :=
  le_of_matrix_lem_106 T ω hT hε hu t

theorem aux_eq_lem_6164 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.AuxStruct247 Γ) (g : Γ) : a.app g (u κ) = u κ :=
  aux_eq_lem_11694 T ω hT hε hu a g

theorem aux_eq_lem_4007 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  aux_eq_lem_16357 T ω hT hε hu hu'

theorem eq_of_ideal_lem_45 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O}
    (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : auxDef_13445 T ω S) (φ : ℝ) (hle : S ≤ T.aux_sym_9569 (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    matrixDef_268 T ω a S = T.aux_sym_9569 (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have h_step_43576 : matrixDef_268 T ω (((P : ℕ) : O) ^ val a) S = T.aux_sym_9569 (val a : ℝ) S := by
    have h := aux_eq_lem_11426 T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← h_step_43576]
    exact le_of_ideal_lem_34 T ω hT hu S hS hst φ hle a _
      (fun N => (ideal_eq_lem_31 hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 a ha N).1)
  · rw [← h_step_43576]
    exact le_of_ideal_lem_34 T ω hT hu S hS hst φ hle _ a
      (fun N => (ideal_eq_lem_31 hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 a ha N).2)

theorem eq_of_ideal_lem_55 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O}
    (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : auxDef_13445 T ω S) (φ : ℝ) (hle : S ≤ T.aux_sym_9569 (-φ) (u' κ))
    (a : O) (ha : ∀ h_step_53303 : Ideal O, h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303) :
    matrixDef_268 T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := le_of_ideal_lem_34 T ω hT hu' S hS hst φ hle 1 a
    (fun N => ideal_eq_lem_69 hε 𝔓 aux_sym_3785 hε0 a ha N)
  rwa [aux_eq_lem_5596] at h1

end aux_sym_9833.Field
