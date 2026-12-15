module
public import Proofs.CoreArithmetic.CorollariesMono2
public import Proofs.WittSubspace.CorollariesAbsLePred10
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart2
public import Proofs.CoreArithmetic.CorollariesAbsVariant8
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart34
public import Proofs.LinearRecurrence.CorollariesCoeffNatDeg

@[expose] public section

namespace Corollaries

open AbcStatement

def IsCoreArithmeticLePred64 (linear_recurrence_eq_lem_500 h_step_hyp_56932 : ℕ) : ℕ :=
  max (monoDef_2 linear_recurrence_eq_lem_500) (max (IsAbsLePred10 h_step_hyp_56932) (max IsPadicValLogLePred 2))

theorem core_arithmetic_le_lem_3498 {linear_recurrence_eq_lem_500 matrix_linear_eq_lem_1882 h_step_hyp_56932 h_step_hyp_48088 : ℕ} (h2 : linear_recurrence_eq_lem_500 ≤ matrix_linear_eq_lem_1882) (h_le_hyp_11280 : h_step_hyp_56932 ≤ h_step_hyp_48088) :
    IsCoreArithmeticLePred64 linear_recurrence_eq_lem_500 h_step_hyp_56932 ≤ IsCoreArithmeticLePred64 matrix_linear_eq_lem_1882 h_step_hyp_48088 :=
  max_le_max (mono_eq_lem_42 h2) (max_le_max (mono_eq_lem_94 h_le_hyp_11280) le_rfl)

theorem core_arithmetic_le_lem_122 : Primrec₂ IsCoreArithmeticLePred64 :=
  Primrec.nat_max.comp (core_arithmetic_eq_lem_2574.comp Primrec.fst)
    (Primrec.nat_max.comp (log_prime_le_lem_2.comp Primrec.snd) (Primrec.const _))

theorem core_arithmetic_lt_lem_758 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsSeparableCoeffNatDegNeZeroPred2 K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (mvpoly_poly_tot_deg_le_lem_206 : (l.map Nat.factorial).prod = n.factorial) :
    n < IsCoreArithmeticLePred64 (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [IsCoreArithmeticLePred64, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, artin_galois_exists_lem_376, hbl, hl', h_step_hyp_43992⟩ := core_arithmetic_le_lem_5836 h4 hl mvpoly_poly_tot_deg_le_lem_206
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← h_step_hyp_43992] at hd
    exact core_arithmetic_le_of_prime_lem_16 (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← h_step_hyp_43992]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with h_lt_hyp_1708 | h_lt_hyp_1708
  · exact core_arithmetic_not_of_prime_lem hK n m b h1 hm h_lt_hyp_1708 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with diff_on_diff_exists_lem_8 | diff_on_diff_exists_lem_8
  · exact witt_subspace_not_of_log_prime_lem hK n m b h2 h_lt_hyp_1708 hmn diff_on_diff_exists_lem_8 hp hdvd
  · exact witt_subspace_not_of_log_lem n m b l' h3 hmn artin_galois_exists_lem_376 diff_on_diff_exists_lem_8 hl' hbl h_step_hyp_43992

theorem core_arithmetic_prop_lem_1004 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsSeparableCoeffNatDegNeZeroPred2 K) :
    IsAbsExistsPred354 := by
  refine Set.Finite.subset
    (Finset.range (IsCoreArithmeticLePred64 (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, mvpoly_poly_tot_deg_le_lem_206⟩
  simpa using core_arithmetic_lt_lem_758 hK hl mvpoly_poly_tot_deg_le_lem_206

theorem computable_eq_lem_56 {α : Type} [Primcodable α] {linear_recurrence_eq_lem_500 h_step_hyp_56932 : α → ℕ} (h2 : Computable linear_recurrence_eq_lem_500)
    (h_le_hyp_11280 : Computable h_step_hyp_56932) : Computable fun x => IsCoreArithmeticLePred64 (linear_recurrence_eq_lem_500 x) (h_step_hyp_56932 x) :=
  core_arithmetic_le_lem_122.to_comp.comp h2 h_le_hyp_11280

theorem computable_eq_lem_1168 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => IsCoreArithmeticLePred64 (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have h_le_hyp_11280 : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact computable_eq_lem_56 h2 h_le_hyp_11280

theorem core_arithmetic_eq_lem_23504 : IsCoreArithmeticEqPred2652 := fun h =>
  (linear_recurrence_prop_lem_144 h).elim fun _ hK =>
    core_arithmetic_prop_lem_1004 hK

end Corollaries
