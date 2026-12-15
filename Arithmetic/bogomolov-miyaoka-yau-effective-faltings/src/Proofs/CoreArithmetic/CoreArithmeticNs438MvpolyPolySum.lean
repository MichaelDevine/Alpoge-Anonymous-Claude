import Proofs.CombinatoricsGraph.CombinatoricsGraphNs322CoreArithmeticIff

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.CoreArithmeticNs438

open CombinatoricsGraphNs322

variable {k : Type} [Field k]

theorem mvpoly_poly_sum_exists_lem {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoreArithmeticEchelonNs2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, CoreArithmeticEchelonNs2 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have h_mem_hyp_2608 := hY _ h0
  have h_le_hyp_11368 := hY _ h1
  have h_step_hyp_47258 : Y (2 * g) ≠ 0 := (core_arithmetic_iff_lem_610.mp h_mem_hyp_2608).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with h_step_hyp_60652
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [h_step_hyp_60652, mul_assoc, inv_mul_cancel₀ h_step_hyp_47258, mul_one]
  have hTm : CoreArithmeticEchelonNs2 1 T := by
    have := combinatorics_graph_prop_lem_1232 (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ h_le_hyp_11368) h_mem_hyp_2608
    simpa using this
  have val_fld_2864 : T ≠ 0 := (core_arithmetic_iff_lem_610.mp hTm).1
  have val_fld_6406 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_step_hyp_47258) this
  have val_fld_5644 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, val_fld_6406, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact val_fld_5644
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have h_step_hyp_18768 := hY (j + 1) ⟨by omega, hj'⟩
      have h_step_hyp_1460 : CoreArithmeticEchelonNs2 (j + 1) (T ^ (j + 1)) := by simpa using coeff_abs_eq_lem_8 hTm (j + 1)
      have h_step_hyp_53054 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ val_fld_2864
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with h_step_hyp_48986
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [h_step_hyp_48986, mul_assoc, inv_mul_cancel₀ h_step_hyp_53054, mul_one]
      have hem : CoreArithmeticEchelonNs2 0 e := by
        have := combinatorics_graph_prop_lem_1232 (a := j + 1) (b := j + 1) le_rfl (he ▸ h_step_hyp_18768) h_step_hyp_1460
        simpa using this
      have deriv_coeff_nat_deg_le_lem_6 : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ val_fld_2864)).mp h
      rw [← he, polynomial_rings_eq_lem_5690 hem (hn j (by omega) (by omega)) deriv_coeff_nat_deg_le_lem_6, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact val_fld_6406
  · exact step j h hj.2

theorem matrix_linear_mem_of_abs_lem_6 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ CoreArithmeticEchelonNs2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, CoreArithmeticEchelonNs2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := mvpoly_poly_sum_exists_lem hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.CoreArithmeticNs438
