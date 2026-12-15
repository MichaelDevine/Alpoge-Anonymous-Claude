module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private theorem coeff_eq_lem_786 {K : Type*} [Field K] (c : K) (x : LaurentSeries K) (n : ℤ) :
    (algebraMap K (LaurentSeries K) c * x).coeff n = c * x.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem coeff_eq_zero_lem_182 {K : Type*} [Field K] {x y : LaurentSeries K} {a b : ℤ}
    (hx : ∀ n < a, x.coeff n = 0) (hy : ∀ n < b, y.coeff n = 0) {n : ℤ} (hn : n < a + b) :
    (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  simp only [Finset.mem_antidiagonal] at hij
  by_cases ha : mvpolyPolyAbsDef_78.1 < a
  · rw [hx _ ha, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem coeff_eq_lem_998 {K : Type*} [Field K] {x y : LaurentSeries K} {a b : ℤ}
    (hx : ∀ n < a, x.coeff n = 0) (hy : ∀ n < b, y.coeff n = 0) :
    (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (f := fun mvpolyPolyAbsDef_78 : ℤ × ℤ => x.coeff mvpolyPolyAbsDef_78.1 * y.coeff mvpolyPolyAbsDef_78.2) (a, b)
    (fun mvpolyPolyAbsDef_78 hij coeff_ne_zero_of_val_lem => ?_) (fun hab => ?_)
  · simp only [Finset.mem_antidiagonal] at hij
    rcases lt_trichotomy mvpolyPolyAbsDef_78.1 a with h | h | h
    · rw [hx _ h, zero_mul]
    · exact absurd (Prod.ext h (by omega)) coeff_ne_zero_of_val_lem
    · rw [hy _ (by omega), mul_zero]
  · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, and_true, not_and,
      not_not] at hab
    by_cases h : x.coeff a = 0
    · simp [h]
    · simp [hab h]

private theorem coeff_eq_zero_lem_250 {K : Type*} [Field K] {J : LaurentSeries K}
    (matrix_eq_zero_lem_168 : J.coeff (-1) = 1) (hJ' : ∀ n < -1, J.coeff n = 0) (k : ℕ) :
    (∀ n < -(k : ℤ), (J ^ k).coeff n = 0) ∧ (J ^ k).coeff (-(k : ℤ)) = 1 := by
  induction k with
  | zero =>
    refine ⟨fun n hn => ?_, ?_⟩
    · simp only [pow_zero, HahnSeries.coeff_one, ite_eq_right_iff]
      intro h
      omega
    · simp [HahnSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun n hn => coeff_eq_zero_lem_182 ih.1 hJ' (by push_cast at hn ⊢; omega), ?_⟩
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + -1 by push_cast; ring,
      coeff_eq_lem_998 ih.1 hJ', ih.2, matrix_eq_zero_lem_168, one_mul]

private theorem poly_coeff_eq_zero_lem_2 {K : Type*} [Field K] {J : LaurentSeries K}
    (matrix_eq_zero_lem_168 : J.coeff (-1) = 1) (hJ' : ∀ n < -1, J.coeff n = 0) (k : ℕ) :
    ∀ a : LaurentSeries K, (∀ n < 1 - (k : ℤ), a.coeff n = 0) →
      ∃ P : Polynomial K, ∀ n < 1, (a - Polynomial.aeval J P).coeff n = 0 := by
  induction k with
  | zero => exact fun a ha => ⟨0, fun n hn => by simpa using ha n (by omega)⟩
  | succ k ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := coeff_eq_zero_lem_250 matrix_eq_zero_lem_168 hJ' k
    obtain ⟨P, hP⟩ := ih (a - algebraMap K (LaurentSeries K) (a.coeff (-(k : ℤ))) * J ^ k) fun n hn => by
      rw [HahnSeries.coeff_sub, coeff_eq_lem_786]
      rcases lt_or_eq_of_le (show n ≤ -(k : ℤ) by omega) with h | h
      · rw [ha n (by push_cast; omega), h1 n h, mul_zero, sub_zero]
      · rw [h, h2, mul_one, sub_self]
    refine ⟨P + Polynomial.C (a.coeff (-(k : ℤ))) * Polynomial.X ^ k, fun n hn => ?_⟩
    rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      ← sub_sub, sub_right_comm]
    exact hP n hn
theorem poly_coeff_eq_zero_of_matrix_det_lem {K : Type*} [Field K] {r : ℕ}
    (Φ : Matrix (Fin r) (Fin r) (LaurentSeries K)) (hΦ : Φ.det ≠ 0) {J : LaurentSeries K}
    (matrix_eq_zero_lem_168 : J.coeff (-1) = 1) (hJ' : ∀ n < -1, J.coeff n = 0) :
    ∃ N : ℕ, ∀ v : Fin r → LaurentSeries K, ∃ P : Fin r → Polynomial K, ∀ i (n : ℤ),
      n < -(N : ℤ) → (v i - ∑ l, Polynomial.aeval J (P l) * Φ l i).coeff n = 0 := by
  classical
  refine ⟨∑ l, ∑ i, (Φ l i).order.natAbs, fun v => ?_⟩
  have core_arithmetic_eq_lem_15176 : ∀ i, v i = ∑ l, Matrix.vecMul v Φ⁻¹ l * Φ l i := by
    intro i
    have h : Matrix.vecMul (Matrix.vecMul v Φ⁻¹) Φ = v := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΦ),
        Matrix.vecMul_one]
    exact (congrFun h i).symm
  choose P hP using fun l => poly_coeff_eq_zero_lem_2 matrix_eq_zero_lem_168 hJ'
    (1 - (Matrix.vecMul v Φ⁻¹ l).order).toNat (Matrix.vecMul v Φ⁻¹ l)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨P, fun i n hn => ?_⟩
  rw [core_arithmetic_eq_lem_15176 i, ← Finset.sum_sub_distrib, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hle : (Φ l i).order.natAbs ≤ ∑ l, ∑ i, (Φ l i).order.natAbs :=
    (Finset.single_le_sum (f := fun i => (Φ l i).order.natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ i, (Φ l i).order.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l))
  rw [← sub_mul]
  exact coeff_eq_zero_lem_182 (hP l) (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
    (by omega)

end Corollaries
