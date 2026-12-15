module
public import Proofs.WittSubspace.FieldMatrixDvdIdeal

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem core_arithmetic_le_lem_1220 (a : O) : matrixDef_708 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := CoreArithmeticNs3168.core_arithmetic_le_of_matrix_lem_88 (T := T) (0 : ℝ) (matrixDef_8 ω (a • (1 : Matrix κ κ O)))
  rw [Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_le_lem_3976] at h
  exact h

theorem core_arithmetic_le_of_ideal_prime_lem_2 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a (T.o.pow (κ × D)) ≤ matrixDef_708 T ω b (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D)) := by
  have h2 := WittSubspaceNs806.padic_val_le_of_matrix_lem (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := matrixDef_8 ω (a • (1 : Matrix κ κ O))) (t' := matrixDef_8 ω (b • (1 : Matrix κ κ O)))
    (fun k i => matrix_dvd_of_ideal_lem_2 ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_eq_of_prime_lem_22] at h2
  exact h2

theorem core_arithmetic_le_of_ideal_prime_lem {P : Nat.Primes} (hT : T.MatrixLinearNs P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a (T.o.pow (κ × D)) ≤ T.tensorPower N (T.o.pow (κ × D)) := by
  refine (core_arithmetic_le_of_ideal_prime_lem_2 T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [matrix_eq_zero_lem_260]
  exact bot_le

theorem core_arithmetic_prop_of_ideal_prime_lem_2 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    (h_integral_hyp_2 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 h_ideal_hyp_140 : Ideal O} [𝔓.IsPrime] [h_ideal_hyp_140.IsPrime] (hP' : ((P : ℕ) : O) ∈ h_ideal_hyp_140) (coeff_ne_zero_of_val_lem : h_ideal_hyp_140 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : IsIdealMemPred8 P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : IsIdealMemPred8 P ε') (h_step_hyp_8350 : ∀ N : ℕ, ε' N - 1 ∈ h_ideal_hyp_140 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ h_ideal_hyp_140 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (core_arithmetic_eq_lem_15176 : CoreArithmeticStruct310 T ω ε' v)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    h_integral_hyp_2 N _ fun 𝔔 h_prime_hyp_20 h_step_hyp_21724 => by
      by_cases h : 𝔔 = 𝔓
      · have h_mem_hyp_1222 : ((P : ℕ) : O) ∈ 𝔓 := h ▸ h_step_hyp_21724
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance h_mem_hyp_1222 coeff_ne_zero_of_val_lem.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 h_prime_hyp_20 h_step_hyp_21724 h)
  refine Closed2.convex_measure_le_lem_3230 (core_arithmetic_eq_lem_15176 κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ matrixDef_708 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ matrixDef_708 T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (core_arithmetic_eq_lem_15176 κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc matrixDef_708 T ω (ε' N) (T.o.pow (κ × D))
      ≤ matrixDef_708 T ω (ε' N) (matrixDef_708 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ matrixDef_708 T ω (ε N) (T.o.pow (κ × D))) :=
        witt_subspace_le_lem_352 T ω _ (witt_subspace_le_lem_738 T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = matrixDef_708 T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ matrixDef_708 T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [witt_subspace_eq_lem_2700, witt_subspace_eq_lem_2726, witt_subspace_eq_lem_2726, mul_comm (ε' N) (1 - ε N)]
    _ ≤ matrixDef_708 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (core_arithmetic_le_of_ideal_prime_lem T ω hT N (mvpoly_poly_tot_deg_le_lem_206 N))
        rw [← witt_subspace_eq_lem_2726]
        exact witt_subspace_le_lem_352 T ω _ (core_arithmetic_le_lem_1220 T ω _)

theorem core_arithmetic_prop_lem_2558 {S S' : T.Sub (κ × D)} (hS : IsMatrixLePred38 T ω S) (hS' : IsMatrixLePred38 T ω S') :
    IsMatrixLePred38 T ω (S ⊓ S') := fun a =>
  (CoreArithmeticNs170.Sub.matrix_le_lem _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem core_arithmetic_prop_of_ideal_prime_lem [IsDedekindDomain O] {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    (h_integral_hyp_2 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, IsIdealMemPred8 P (ε 𝔓)) (prop_fld_734 : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, CoreArithmeticStruct310 T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_hyp_50418 : IsMatrixLePred38 T ω S') (h_le_hyp_3102 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS h_mem_hyp_4196 hSo hS' h_step_hyp_50418 h_le_hyp_3102 hs hε prop_fld_734 hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s h_step_hyp_63464 ih =>
    intro hs hε prop_fld_734 hε0 hu S S' hS h_mem_hyp_4196 hSo hS' h_step_hyp_50418 h_le_hyp_3102
    have h_mem_hyp_1248 : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 h_mem_hyp_1248).1
    obtain ⟨u', hu'⟩ := witt_subspace_exists_of_prime_lem_2 T ω hT (witt_subspace_le_lem_168 (hε 𝔓 h_mem_hyp_1248))
    have h_mem_hyp_886 := witt_subspace_prop_of_prime_lem_80 T ω hT (witt_subspace_le_lem_168 (hε 𝔓 h_mem_hyp_1248)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 h_prime_hyp_20
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 h_prime_hyp_20)).1
      have coeff_ne_zero_of_val_lem : 𝔔 ≠ 𝔓 := fun e => h_step_hyp_63464 (e ▸ h_prime_hyp_20)
      exact core_arithmetic_prop_of_ideal_prime_lem_2 T ω hT h_integral_hyp_2 (hs 𝔔 (ms 𝔔 h_prime_hyp_20)).2 coeff_ne_zero_of_val_lem (hε 𝔓 h_mem_hyp_1248) (prop_fld_734 𝔓 h_mem_hyp_1248) (hε0 𝔓 h_mem_hyp_1248)
        (hε 𝔔 (ms 𝔔 h_prime_hyp_20)) (prop_fld_734 𝔔 (ms 𝔔 h_prime_hyp_20)) (hε0 𝔔 (ms 𝔔 h_prime_hyp_20)) (hu 𝔔 (ms 𝔔 h_prime_hyp_20)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 h_prime_hyp_20
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 h_prime_hyp_20)]
    have h_eq_hyp_6674 := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => prop_fld_734 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (core_arithmetic_prop_lem_2558 T ω h_mem_hyp_4196 h_mem_hyp_886.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (core_arithmetic_prop_lem_2558 T ω h_step_hyp_50418 h_mem_hyp_886.2)
      (inf_le_left.trans h_le_hyp_3102)
    rw [Finset.sum_insert h_step_hyp_63464, Finset.sum_congr rfl hrw,
      witt_subspace_eq_of_prime_lem_8 T ω hT (hε 𝔓 h_mem_hyp_1248) (hu 𝔓 h_mem_hyp_1248) hu' S S' hS h_mem_hyp_4196 hSo hS' h_step_hyp_50418 h_le_hyp_3102]
    exact add_le_add le_rfl h_eq_hyp_6674

end AnalyticZeroFree.Field
