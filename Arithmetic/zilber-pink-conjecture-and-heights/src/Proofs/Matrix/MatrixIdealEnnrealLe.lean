module
public import Proofs.Matrix.MatrixIdealEnnreal

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem aux_le_lem_1772 (a : O) : matrixDef_268 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := AuxNs5431.le_of_matrix_lem_178 (T := T) (0 : ℝ) (aux_decl_305 ω (a • (1 : Matrix κ κ O)))
  rw [aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_2553] at h
  exact h

theorem le_of_ideal_lem_80 {P : Nat.Primes} (hT : T.AuxNs4 P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a (T.o.pow (κ × D)) ≤ matrixDef_268 T ω b (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  have h2 := AuxNs4651.le_of_matrix_lem_61 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := aux_decl_305 ω (a • (1 : Matrix κ κ O))) (t' := aux_decl_305 ω (b • (1 : Matrix κ κ O)))
    (fun k i => matrix_of_ideal_lem_2 ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [aux_eq_lem_13797] at h2
  exact h2

theorem le_of_ideal_lem_22 {P : Nat.Primes} (hT : T.AuxNs4 P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a (T.o.pow (κ × D)) ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  refine (le_of_ideal_lem_80 T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [aux_eq_lem_14149]
  exact bot_le

theorem le_of_ideal_lem_25 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.AuxNs4 P)
    (h_step_3470 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 h_step_53303 : Ideal O} [𝔓.IsPrime] [h_step_53303.IsPrime] (hP' : ((P : ℕ) : O) ∈ h_step_53303) (aux_sym_8036 : h_step_53303 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : idealDef_36 P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : idealDef_36 P ε') (h_step_7337 : ∀ N : ℕ, ε' N - 1 ∈ h_step_53303 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ h_step_53303 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (aux_sym_6589 : auxDef_8472 T ω ε' v)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have aux_sym_8200 : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    h_step_3470 N _ fun 𝔔 h_step_45910 h_step_19225 => by
      by_cases h : 𝔔 = 𝔓
      · have h_step_15046 : ((P : ℕ) : O) ∈ 𝔓 := h ▸ h_step_19225
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance h_step_15046 aux_sym_8036.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 h_step_45910 h_step_19225 h)
  refine aux_sym_223.aux_le_lem_7928 (aux_sym_6589 κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ matrixDef_268 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ matrixDef_268 T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (aux_sym_6589 κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc matrixDef_268 T ω (ε' N) (T.o.pow (κ × D))
      ≤ matrixDef_268 T ω (ε' N) (matrixDef_268 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ matrixDef_268 T ω (ε N) (T.o.pow (κ × D))) :=
        aux_le_lem_2931 T ω _ (aux_le_lem_5879 T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = matrixDef_268 T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ matrixDef_268 T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [aux_eq_lem_12532, aux_eq_lem_12704, aux_eq_lem_12704, mul_comm (ε' N) (1 - ε N)]
    _ ≤ matrixDef_268 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (le_of_ideal_lem_22 T ω hT N (aux_sym_8200 N))
        rw [← aux_eq_lem_12704]
        exact aux_le_lem_2931 T ω _ (aux_le_lem_1772 T ω _)

theorem aux_lem_21731 {S S' : T.Sub (κ × D)} (hS : auxDef_13445 T ω S) (hS' : auxDef_13445 T ω S') :
    auxDef_13445 T ω (S ⊓ S') := fun a =>
  (AuxStruct26.Sub.le_of_matrix_lem_2 _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem sum_le_of_ideal_finset_lem [IsDedekindDomain O] {P : Nat.Primes} (hT : T.AuxNs4 P)
    (h_step_3470 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, idealDef_36 P (ε 𝔓)) (aux_sym_3785 : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, auxDef_8472 T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_44618 : auxDef_13445 T ω S') (h_step_11432 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS h_step_54115 hSo hS' h_step_44618 h_step_11432 hs hε aux_sym_3785 hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s h_step_56202 ih =>
    intro hs hε aux_sym_3785 hε0 hu S S' hS h_step_54115 hSo hS' h_step_44618 h_step_11432
    have h_step_15298 : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 h_step_15298).1
    obtain ⟨u', hu'⟩ := aux_exists_lem_66 T ω hT (aux_lem_4531 (hε 𝔓 h_step_15298))
    have h_step_10917 := aux_lem_30762 T ω hT (aux_lem_4531 (hε 𝔓 h_step_15298)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 h_step_45910
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 h_step_45910)).1
      have aux_sym_8036 : 𝔔 ≠ 𝔓 := fun e => h_step_56202 (e ▸ h_step_45910)
      exact le_of_ideal_lem_25 T ω hT h_step_3470 (hs 𝔔 (ms 𝔔 h_step_45910)).2 aux_sym_8036 (hε 𝔓 h_step_15298) (aux_sym_3785 𝔓 h_step_15298) (hε0 𝔓 h_step_15298)
        (hε 𝔔 (ms 𝔔 h_step_45910)) (aux_sym_3785 𝔔 (ms 𝔔 h_step_45910)) (hε0 𝔔 (ms 𝔔 h_step_45910)) (hu 𝔔 (ms 𝔔 h_step_45910)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 h_step_45910
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 h_step_45910)]
    have h_step_38333 := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => aux_sym_3785 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (aux_lem_21731 T ω h_step_54115 h_step_10917.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (aux_lem_21731 T ω h_step_44618 h_step_10917.2)
      (inf_le_left.trans h_step_11432)
    rw [Finset.sum_insert h_step_56202, Finset.sum_congr rfl hrw,
      aux_eq_lem_1034 T ω hT (hε 𝔓 h_step_15298) (hu 𝔓 h_step_15298) hu' S S' hS h_step_54115 hSo hS' h_step_44618 h_step_11432]
    exact add_le_add le_rfl h_step_38333

end aux_sym_9833.Field
