import Proofs.LaurentSeries.LaurentSubalgebraFinsetIff

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.LaurentSubalgebraNs

open LaurentSubalgebraNs2

variable {k : Type} [Field k]

theorem aux_lem_346 {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs2916 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, AuxNs2916 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have h_step_33655 := hY _ h0
  have h_step_40752 := hY _ h1
  have h_step_41773 : Y (2 * g) ≠ 0 := (iff_of_laurent_lem_5.mp h_step_33655).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with h_step_53689
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [h_step_53689, mul_assoc, inv_mul_cancel₀ h_step_41773, mul_one]
  have hTm : AuxNs2916 1 T := by
    have := of_laurent_lem_32 (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ h_step_40752) h_step_33655
    simpa using this
  have aux_sym_4786 : T ≠ 0 := (iff_of_laurent_lem_5.mp hTm).1
  have aux_sym_10464 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_step_41773) this
  have aux_sym_9278 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, aux_sym_10464, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact aux_sym_9278
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have h_step_16576 := hY (j + 1) ⟨by omega, hj'⟩
      have h_step_1243 : AuxNs2916 (j + 1) (T ^ (j + 1)) := by simpa using of_laurent_lem_20 hTm (j + 1)
      have h_step_46973 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ aux_sym_4786
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with h_step_43349
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [h_step_43349, mul_assoc, inv_mul_cancel₀ h_step_46973, mul_one]
      have hem : AuxNs2916 0 e := by
        have := of_laurent_lem_32 (a := j + 1) (b := j + 1) le_rfl (he ▸ h_step_16576) h_step_1243
        simpa using this
      have aux_sym_5406 : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ aux_sym_4786)).mp h
      rw [← he, aux_eq_lem_12659 hem (hn j (by omega) (by omega)) aux_sym_5406, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact aux_sym_10464
  · exact step j h hj.2

theorem aux_mem_lem_1673 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ AuxNs2916 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, AuxNs2916 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := aux_lem_346 hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.LaurentSubalgebraNs
