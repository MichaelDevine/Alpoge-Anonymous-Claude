module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def coeffDef_20 (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem supp_coeff_subset_lem_4 (f : LaurentSeries ℂ) (n : ℤ) : (coeffDef_20 f).coeff n = n * f.coeff n :=
  rfl

private theorem supp_subset_lem_6 (f : LaurentSeries ℂ) : (coeffDef_20 f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, supp_coeff_subset_lem_4] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem coeff_eq_lem_560 (f g : LaurentSeries ℂ) : coeffDef_20 (f + g) = coeffDef_20 f + coeffDef_20 g := by
  ext n
  simp only [supp_coeff_subset_lem_4, HahnSeries.coeff_add, mul_add]

private theorem coeff_eq_lem_352 (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem core_arithmetic_eq_lem_14394 (c : ℂ) (f : LaurentSeries ℂ) :
    coeffDef_20 (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * coeffDef_20 f := by
  ext n
  rw [supp_coeff_subset_lem_4, coeff_eq_lem_352, coeff_eq_lem_352, supp_coeff_subset_lem_4]
  ring

private theorem coeff_eq_zero_lem_96 : coeffDef_20 1 = 0 := by
  ext n
  rw [supp_coeff_subset_lem_4, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem core_arithmetic_eq_lem_22892 (f g : LaurentSeries ℂ) :
    coeffDef_20 (f * g) = coeffDef_20 f * g + f * coeffDef_20 g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (supp_subset_lem_6 f),
    HahnSeries.coeff_mul_right' g.isPWO_support (supp_subset_lem_6 g), supp_coeff_subset_lem_4,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [supp_coeff_subset_lem_4, supp_coeff_subset_lem_4, ← hsum]
  push_cast
  ring

private theorem coeff_eq_zero_lem_68 (f : LaurentSeries ℂ) : (coeffDef_20 f).coeff 0 = 0 := by
  simp [supp_coeff_subset_lem_4]

private theorem core_arithmetic_eq_lem_5144 (J : LaurentSeries ℂ) (n : ℕ) :
    J * coeffDef_20 (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * coeffDef_20 J) := by
  induction n with
  | zero => simp [coeff_eq_zero_lem_96]
  | succ n ih =>
    rw [pow_succ, core_arithmetic_eq_lem_22892]
    push_cast
    linear_combination J * ih

private theorem coeff_eq_lem_790 (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem coeff_eq_zero_lem_138 {J : LaurentSeries ℂ} (matrix_eq_zero_lem_168 : J ≠ 0) (k a : ℕ) :
    (J ^ k * coeffDef_20 (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [coeff_eq_zero_lem_96]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * coeffDef_20 (J ^ a)) =
      (a : LaurentSeries ℂ) * coeffDef_20 (J ^ (k + a)) := by
    refine mul_left_cancel₀ matrix_eq_zero_lem_168 ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * core_arithmetic_eq_lem_5144 J a -
      (a : LaurentSeries ℂ) * core_arithmetic_eq_lem_5144 J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [coeff_eq_lem_790, coeff_eq_zero_lem_68, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem poly_coeff_eq_zero_lem_10 {J : LaurentSeries ℂ} (matrix_eq_zero_lem_168 : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * coeffDef_20 (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, coeff_eq_lem_560, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, core_arithmetic_eq_lem_14394, mul_left_comm, coeff_eq_lem_352,
      coeff_eq_zero_lem_138 matrix_eq_zero_lem_168, mul_zero]

private theorem polynomial_rings_le_of_mvpoly_poly_lem_96 {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem coeff_eq_zero_lem_322 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := polynomial_rings_le_of_mvpoly_poly_lem_96 hx h1
  have := polynomial_rings_le_of_mvpoly_poly_lem_96 hy h2
  omega

private theorem coeff_eq_lem_248 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun mvpolyPolyAbsDef_78 hij coeff_ne_zero_of_val_lem => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := polynomial_rings_le_of_mvpoly_poly_lem_96 hx h1
    have := polynomial_rings_le_of_mvpoly_poly_lem_96 hy h2
    exact absurd (Prod.ext (by omega) (by omega)) coeff_ne_zero_of_val_lem
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem coeff_eq_lem_20 {J : LaurentSeries ℂ} (matrix_eq_zero_lem_168 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => coeff_eq_zero_lem_322 ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, coeff_eq_lem_248 ih.2 hJ', ih.1, matrix_eq_zero_lem_168, one_mul]

private theorem poly_coeff_eq_lem_30 (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (coeffDef_20 (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, supp_coeff_subset_lem_4, coeff_eq_lem_352]
  ring

private theorem poly_eq_of_coeff_lem_6 {J : LaurentSeries ℂ} (matrix_eq_zero_lem_168 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, coeffDef_20 (Polynomial.aeval J P) = h := by
  have h_lt_hyp_1466 : J ≠ 0 := fun h0 => by simp [h0] at matrix_eq_zero_lem_168
  induction N with
  | zero =>
    intro h hh polynomial_rings_le_of_mvpoly_poly_lem_152
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra coeff_ne_zero_of_val_lem
    have hne' : h ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by
      rw [h0]; ext n; rw [supp_coeff_subset_lem_4, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := coeff_eq_lem_248 (y := h) (b := h.order) (coeff_eq_lem_20 matrix_eq_zero_lem_168 hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(coeff_eq_lem_20 matrix_eq_zero_lem_168 hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh polynomial_rings_le_of_mvpoly_poly_lem_152
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - coeffDef_20 (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, poly_coeff_eq_zero_lem_10 h_lt_hyp_1466, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, poly_coeff_eq_lem_30]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 n h1, (coeff_eq_lem_20 matrix_eq_zero_lem_168 hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (coeff_eq_lem_20 matrix_eq_zero_lem_168 hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, coeff_eq_lem_560, hP, sub_add_cancel]⟩

theorem poly_coeff_eq_lem_56 {J h : LaurentSeries ℂ} (matrix_eq_zero_lem_168 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := poly_eq_of_coeff_lem_6 matrix_eq_zero_lem_168 hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, supp_coeff_subset_lem_4]⟩

end Corollaries
