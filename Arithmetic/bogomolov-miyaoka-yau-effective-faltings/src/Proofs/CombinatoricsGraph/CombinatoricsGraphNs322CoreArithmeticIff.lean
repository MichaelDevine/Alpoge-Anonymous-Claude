import Proofs.MatrixLinear.GenusCoreArithmeticNs2430

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.CombinatoricsGraphNs322

variable {k : Type} [Field k]

theorem core_arithmetic_iff_lem_610 {a : ℕ} {y : k⸨X⸩} :
    CoreArithmeticEchelonNs2 a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have IsSumExistsPred28 : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle IsSumExistsPred28
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem core_arithmetic_prop_lem_2280 {a b : ℕ} {x y : k⸨X⸩} (hx : CoreArithmeticEchelonNs2 a x) (hy : CoreArithmeticEchelonNs2 b y) : CoreArithmeticEchelonNs2 (a + b) (x * y) := by
  rw [core_arithmetic_iff_lem_610] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, artin_galois_eq_lem_3756⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, artin_galois_eq_lem_3756, one_mul]

theorem coeff_abs_eq_lem_8 {a : ℕ} {x : k⸨X⸩} (hx : CoreArithmeticEchelonNs2 a x) (n : ℕ) : CoreArithmeticEchelonNs2 (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact core_arithmetic_prop_lem_2280 ih hx

theorem combinatorics_graph_prop_lem_1232 {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : CoreArithmeticEchelonNs2 a (y * z)) (hz : CoreArithmeticEchelonNs2 b z) :
    CoreArithmeticEchelonNs2 (a - b) y := by
  rw [core_arithmetic_iff_lem_610] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨h_step_hyp_21172, h_coeff_ne_hyp, h_log_height_finrank_le_hyp⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 h_step_hyp_21172, h_coeff_ne_hyp] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, h_log_height_finrank_le_hyp, mul_one] at hxl; exact hxl

theorem polynomial_rings_eq_lem_5690 {e : k⸨X⸩} {n : ℕ} (he : CoreArithmeticEchelonNs2 0 e) (hn : (n : k) ≠ 0) (deriv_coeff_nat_deg_le_lem_6 : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (coeff_abs_eq_lem_8 he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [deriv_coeff_nat_deg_le_lem_6, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem mvpoly_poly_sum_exists_lem {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoreArithmeticEchelonNs2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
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
  have val_fld_6406 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_step_hyp_47258) this
  have val_fld_5644 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, val_fld_6406, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have h_step_hyp_1460 : CoreArithmeticEchelonNs2 j (T ^ j) := by simpa using coeff_abs_eq_lem_8 hTm j
  have h_step_hyp_53054 : T ^ j ≠ 0 := (core_arithmetic_iff_lem_610.mp h_step_hyp_1460).1
  set e := Y j * (T ^ j)⁻¹ with h_step_hyp_48986
  have he : e * T ^ j = Y j := by rw [h_step_hyp_48986, mul_assoc, inv_mul_cancel₀ h_step_hyp_53054, mul_one]
  have hem : CoreArithmeticEchelonNs2 0 e := by
    have := combinatorics_graph_prop_lem_1232 (a := j) (b := j) le_rfl (he ▸ hY j hj) h_step_hyp_1460
    simpa using this
  have deriv_coeff_nat_deg_le_lem_6 : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← val_fld_5644, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (core_arithmetic_iff_lem_610.mp hTm).1)).mp h
  rw [← he, polynomial_rings_eq_lem_5690 hem hn deriv_coeff_nat_deg_le_lem_6, one_mul]

theorem matrix_linear_mem_of_abs_lem_6 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ CoreArithmeticEchelonNs2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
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

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.CombinatoricsGraphNs322
