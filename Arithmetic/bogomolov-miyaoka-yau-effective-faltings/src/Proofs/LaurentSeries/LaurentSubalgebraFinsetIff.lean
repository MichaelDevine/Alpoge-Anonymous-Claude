import Proofs.LaurentSeries.LaurentMatrixDetDefs

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.LaurentSubalgebraNs2

variable {k : Type} [Field k]

theorem iff_of_laurent_lem_5 {a : ℕ} {y : k⸨X⸩} :
    AuxNs2916 a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have aux_sym_1561 : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle aux_sym_1561
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem of_laurent_lem_22 {a b : ℕ} {x y : k⸨X⸩} (hx : AuxNs2916 a x) (hy : AuxNs2916 b y) : AuxNs2916 (a + b) (x * y) := by
  rw [iff_of_laurent_lem_5] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, aux_sym_4173⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, aux_sym_4173, one_mul]

theorem of_laurent_lem_20 {a : ℕ} {x : k⸨X⸩} (hx : AuxNs2916 a x) (n : ℕ) : AuxNs2916 (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact of_laurent_lem_22 ih hx

theorem of_laurent_lem_32 {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : AuxNs2916 a (y * z)) (hz : AuxNs2916 b z) :
    AuxNs2916 (a - b) y := by
  rw [iff_of_laurent_lem_5] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨h_step_18726, h_step_49849, h_step_8231⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 h_step_18726, h_step_49849] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, h_step_8231, mul_one] at hxl; exact hxl

theorem aux_eq_lem_12659 {e : k⸨X⸩} {n : ℕ} (he : AuxNs2916 0 e) (hn : (n : k) ≠ 0) (aux_sym_5406 : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (of_laurent_lem_20 he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [aux_sym_5406, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem aux_lem_346 {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs2916 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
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
  have aux_sym_10464 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_step_41773) this
  have aux_sym_9278 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, aux_sym_10464, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have h_step_1243 : AuxNs2916 j (T ^ j) := by simpa using of_laurent_lem_20 hTm j
  have h_step_46973 : T ^ j ≠ 0 := (iff_of_laurent_lem_5.mp h_step_1243).1
  set e := Y j * (T ^ j)⁻¹ with h_step_43349
  have he : e * T ^ j = Y j := by rw [h_step_43349, mul_assoc, inv_mul_cancel₀ h_step_46973, mul_one]
  have hem : AuxNs2916 0 e := by
    have := of_laurent_lem_32 (a := j) (b := j) le_rfl (he ▸ hY j hj) h_step_1243
    simpa using this
  have aux_sym_5406 : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← aux_sym_9278, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (iff_of_laurent_lem_5.mp hTm).1)).mp h
  rw [← he, aux_eq_lem_12659 hem hn aux_sym_5406, one_mul]

theorem aux_mem_lem_1673 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ AuxNs2916 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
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

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.LaurentSubalgebraNs2
