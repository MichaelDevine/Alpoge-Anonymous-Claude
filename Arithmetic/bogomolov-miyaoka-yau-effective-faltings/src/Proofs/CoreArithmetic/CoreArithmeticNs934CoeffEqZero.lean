import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs934

variable {R : Type} [CommRing R]

private theorem coeff_eq_zero_lem_34 {y z : R⸨X⸩} {a b : ℤ} (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have key : ∀ m, ∀ mvpolyPolyAbsDef_78 ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support m,
      a ≤ mvpolyPolyAbsDef_78.1 ∧ b ≤ mvpolyPolyAbsDef_78.2 ∧ mvpolyPolyAbsDef_78.1 + mvpolyPolyAbsDef_78.2 = m := by
    intro m mvpolyPolyAbsDef_78 hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    exact ⟨not_lt.1 fun h => h1 (hy _ h), not_lt.1 fun h => h2 (hz _ h), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
    have := key m mvpolyPolyAbsDef_78 hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (a, b) (fun mvpolyPolyAbsDef_78 hij coeff_ne_zero_of_val_lem => ?_) (fun hab => ?_)
    · have := key _ mvpolyPolyAbsDef_78 hij
      exact absurd (Prod.ext (by omega) (by omega)) coeff_ne_zero_of_val_lem
    · by_contra coeff_ne_zero_of_val_lem
      apply hab
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul coeff_ne_zero_of_val_lem, right_ne_zero_of_mul coeff_ne_zero_of_val_lem, rfl⟩

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_128 {W T : R⸨X⸩} {q : ℤ} (hT : ∀ m < 1, T.coeff m = 0) (val_fld_5822 : T.coeff 1 = 1)
    (h_norm_le_hyp_174 : ∀ m < q, (W * T).coeff m = 0) :
    (∀ m < q - 1, W.coeff m = 0) ∧ W.coeff (q - 1) = (W * T).coeff q := by
  have hW : ∀ m < q - 1, W.coeff m = 0 := by
    intro m hm
    by_contra coeff_ne_zero_of_val_lem
    have h_nonempty_hyp_16 : W ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
    have h_step_hyp_30152 : W.order ≤ m := HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
    have h := (coeff_eq_zero_lem_34 (a := W.order) (b := 1)
      (fun p hp => HahnSeries.coeff_eq_zero_of_lt_order hp) hT).2
    rw [val_fld_5822, mul_one, ← HahnSeries.leadingCoeff_eq, h_norm_le_hyp_174 _ (by omega)] at h
    exact HahnSeries.leadingCoeff_ne_zero.2 h_nonempty_hyp_16 h.symm
  refine ⟨hW, ?_⟩
  have h := (coeff_eq_zero_lem_34 hW hT).2
  rw [sub_add_cancel, val_fld_5822, mul_one] at h
  exact h.symm

private theorem coeff_eq_zero_lem_282 (m : ℤ) (c : R) : ∀ p < m, (single m c : R⸨X⸩).coeff p = 0 :=
  fun _ hp => HahnSeries.coeff_single_of_ne hp.ne

private theorem coeff_eq_zero_lem_78 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) {k : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem core_arithmetic_eq_lem_12682 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (c : R) (y : R⸨X⸩) :
    Φ (single 0 c * y) = single 0 c * Φ y := by
  rw [← matrix_linear_le_lem_1900, map_mul, AlgEquiv.commutes]

theorem coeff_eq_zero_lem_148 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : IsCoeffEqZeroPred6 1 Φ) (n : ℤ) (hn : 1 ≤ n)
    (hs : ∀ m < n + 1, (Φ (single 1 1) - single 1 1).coeff m = 0) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) :
    (∀ m < k + n, (Φ y - y).coeff m = 0) ∧
      (Φ y - y).coeff (k + n) = k * (Φ (single 1 1)).coeff (n + 1) * y.coeff k := by
  set T := Φ (single 1 1) with h_step_hyp_60652
  set a := T.coeff (n + 1) with h_step_hyp_44200
  obtain ⟨val_fld_2864, h_le_hyp_14072⟩ := coeff_eq_zero_lem_78 hΦ (coeff_eq_zero_lem_282 1 (1 : R))
  have val_fld_5822 : T.coeff 1 = 1 := by rw [h_le_hyp_14072, HahnSeries.coeff_single_same]
  have hTs : (T - single 1 1).coeff (n + 1) = a := by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  have hmul : ∀ m : ℤ, Φ (single (m + 1) 1) - single (m + 1) 1 =
      (Φ (single m 1) - single m 1) * T + single m 1 * (T - single 1 1) := by
    intro m
    have : (single (m + 1) 1 : R⸨X⸩) = single m 1 * single 1 1 := by
      rw [HahnSeries.single_mul_single, mul_one]
    rw [this, map_mul]
    ring
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) →
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a →
      (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) ∧
        (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a := by
    intro m h1 h2
    obtain ⟨A1, A2⟩ := coeff_eq_zero_lem_34 h1 val_fld_2864
    obtain ⟨WittSubspaceNs1172, SchemesCurvesNs650⟩ := coeff_eq_zero_lem_34 (coeff_eq_zero_lem_282 m (1 : R)) hs
    rw [hmul]
    have e1 : m + 1 + n = m + n + 1 := by ring
    have e2 : m + 1 + n = m + (n + 1) := by ring
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [HahnSeries.coeff_add, A1 p (by omega), WittSubspaceNs1172 p (by omega), add_zero]
    · rw [HahnSeries.coeff_add, e1, A2, h2, val_fld_5822, ← e1, e2, SchemesCurvesNs650, hTs, HahnSeries.coeff_single_same]
      push_cast
      ring
  have h_step_hyp_8128 : ∀ m : ℤ, (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) →
      (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a →
      (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
        (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m h1 h2
    have hW : (Φ (single m 1) - single m 1) * T =
        (Φ (single (m + 1) 1) - single (m + 1) 1) - single m 1 * (T - single 1 1) := by
      rw [hmul]; ring
    obtain ⟨WittSubspaceNs1172, SchemesCurvesNs650⟩ := coeff_eq_zero_lem_34 (coeff_eq_zero_lem_282 m (1 : R)) hs
    have e2 : m + 1 + n = m + (n + 1) := by ring
    have hq : ∀ p < m + 1 + n, ((Φ (single m 1) - single m 1) * T).coeff p = 0 := by
      intro p hp
      rw [hW, HahnSeries.coeff_sub, h1 p hp, WittSubspaceNs1172 p (by omega), sub_zero]
    obtain ⟨C1, ArtinGaloisNs674⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_128 val_fld_2864 val_fld_5822 hq
    have matrix_linear_eq_lem_9940 : m + 1 + n - 1 = m + n := by ring
    rw [matrix_linear_eq_lem_9940] at C1 ArtinGaloisNs674
    refine ⟨C1, ?_⟩
    rw [ArtinGaloisNs674, hW, HahnSeries.coeff_sub, h2, e2, SchemesCurvesNs650, hTs, HahnSeries.coeff_single_same]
    push_cast
    ring
  have hmono : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      have : (single (0 : ℤ) (1 : R) : R⸨X⸩) = 1 := rfl
      refine ⟨fun _ _ => ?_, ?_⟩ <;> simp [this]
    | succ i ih => exact_mod_cast mvpoly_poly_ideal_exists_lem_42 i ih.1 ih.2
    | pred i ih =>
      have e : -(i : ℤ) - 1 + 1 = -i := by ring
      exact h_step_hyp_8128 (-(i : ℤ) - 1) (by rw [e]; exact ih.1) (by rw [e]; exact_mod_cast ih.2)
  have h_prod_hyp_2 : ∀ (m : ℤ) (c : R), Φ (single m c) - single m c = single 0 c * (Φ (single m 1) - single m 1) := by
    intro m c
    have : (single m c : R⸨X⸩) = single 0 c * single m 1 := by
      rw [HahnSeries.single_mul_single, zero_add, mul_one]
    rw [this, core_arithmetic_eq_lem_12682, mul_sub]
  have h_step_hyp_9680 : ∀ (m : ℤ) (c : R), ∀ p < m + n, (Φ (single m c) - single m c).coeff p = 0 := by
    intro m c p hp
    rw [h_prod_hyp_2, HahnSeries.coeff_single_zero_mul, (hmono m).1 p hp, mul_zero]
  have hgen : ∀ t : ℕ, (t : ℤ) ≤ n → ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) →
      ∀ m < k + t, (Φ y - y).coeff m = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ k y hy m hm
      rw [HahnSeries.coeff_sub, (coeff_eq_zero_lem_78 hΦ hy).1 m (by omega), hy m (by omega), sub_zero]
    | succ t ih =>
      intro ht k y hy m hm
      have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
        intro p hp
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
        split_ifs with h
        · rw [h, sub_self]
        · rw [hy p (by omega), sub_zero]
      have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
          (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
        rw [map_sub]; ring
      rw [hsplit, HahnSeries.coeff_add, h_step_hyp_9680 k _ m (by push_cast at hm; omega),
        ih (by omega) (k + 1) _ hr m (by push_cast at hm; omega), add_zero]
  have h_mem_hyp_1406 : ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) → ∀ m < k + n, (Φ y - y).coeff m = 0 := by
    intro k y hy m hm
    exact hgen n.toNat (by omega) k y hy m (by omega)
  refine ⟨h_mem_hyp_1406 k y hy, ?_⟩
  have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
    intro p hp
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, sub_self]
    · rw [hy p (by omega), sub_zero]
  have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
      (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
    rw [map_sub]; ring
  rw [hsplit, HahnSeries.coeff_add, h_mem_hyp_1406 (k + 1) _ hr (k + n) (by omega), add_zero, h_prod_hyp_2,
    HahnSeries.coeff_single_zero_mul, (hmono k).2]
  ring

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs934
