module
public import Proofs.ArtinGalois.PolynomialRingsNs496MvpolyPoly376

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open MvPolynomial AbcStatement

variable (k : ℕ)

theorem matrix_linear_eq_lem_170 {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem matrix_det_sum_eq_lem_10 {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section PolynomialRingsCharZeroNs

variable {k}

theorem matrix_linear_eq_zero_lem_1658 (j : Fin k) : schemesCurvesDef_206 k j (mvpolyPolyDef_540 k 0) = 0 := by
  simp [mvpolyPolyDef_540]

theorem matrix_linear_eq_lem_3000 (i j : Fin k) :
    schemesCurvesDef_206 k j (mvpolyPolyDef_540 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [mvpolyPolyDef_540, sum_eq_lem_1366, mvpoly_poly_eq_lem_2206]

theorem matrix_linear_eq_lem_5926 (j : Fin k) : schemesCurvesDef_206 k j (mvpolyPolyDef_540 k (Fin.last (k + 1))) = -1 := by
  simp [mvpolyPolyDef_540, mvpoly_poly_eq_lem_2206]

end PolynomialRingsCharZeroNs

def matrixLinearDef_1160 : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def matrixLinearDef_478 (o : Fin (k + 2)) (j : Fin k) : MvpolyPolyStruct318 k :=
  mvpolyPolyDef_540 k (matrixLinearDef_1160 k o j).1 / mvpolyPolyDef_540 k (matrixLinearDef_1160 k o j).2

def matrixLinearDef_190 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section WittSubspaceWeightsNs4

variable {k}

theorem matrix_linear_eq_lem_5660 (i j : Fin k) :
    schemesCurvesDef_206 k j (mvpolyPolyDef_540 k i.castSucc.succ) / mvpolyPolyDef_540 k i.castSucc.succ =
      if i = j then (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹ else 0 := by
  rw [matrix_linear_eq_lem_3000]; split_ifs <;> simp

theorem matrix_linear_eq_lem_1980 (j : Fin k) :
    schemesCurvesDef_206 k j (mvpolyPolyDef_540 k (Fin.last (k + 1))) / mvpolyPolyDef_540 k (Fin.last (k + 1)) =
      -(mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ := by
  rw [matrix_linear_eq_lem_5926, neg_div, one_div]

theorem prod_eq_lem_288 : mvpolyPolyDef_540 k 0 = 1 := by simp [mvpolyPolyDef_540]

theorem prod_eq_lem_230 : ∏ i, mvpolyPolyDef_540 k i =
    (∏ i : Fin k, mvpolyPolyDef_540 k i.castSucc.succ) * mvpolyPolyDef_540 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, prod_eq_lem_288, one_mul, Fin.succ_last]

theorem matrix_linear_eq_of_sum_lem_36 : ∑ i : Fin k, mvpolyPolyDef_540 k i.castSucc.succ =
    -1 - mvpolyPolyDef_540 k (Fin.last (k + 1)) := by
  have h := mvpoly_poly_sum_eq_zero_lem_4 k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, prod_eq_lem_288, Fin.succ_last] at h
  linear_combination h

theorem matrix_linear_ne_zero_of_prod_lem : ∏ i : Fin k, mvpolyPolyDef_540 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => sum_ne_zero_lem_6 k _

theorem matrix_linear_eq_lem_11400 (o : Fin (k + 2)) (i j : Fin k) :
    schemesCurvesDef_206 k j (matrixLinearDef_478 k o i) / matrixLinearDef_478 k o i =
      schemesCurvesDef_206 k j (mvpolyPolyDef_540 k (matrixLinearDef_1160 k o i).1) / mvpolyPolyDef_540 k (matrixLinearDef_1160 k o i).1 -
        schemesCurvesDef_206 k j (mvpolyPolyDef_540 k (matrixLinearDef_1160 k o i).2) / mvpolyPolyDef_540 k (matrixLinearDef_1160 k o i).2 :=
  matrix_linear_eq_lem_170 _ (sum_ne_zero_lem_6 k _) (sum_ne_zero_lem_6 k _)

theorem matrix_det_prod_eq_lem_46 (o : Fin (k + 2)) :
    (Matrix.of fun i j => schemesCurvesDef_206 k j (matrixLinearDef_478 k o i) / matrixLinearDef_478 k o i).det * ∏ i, mvpolyPolyDef_540 k i =
      matrixLinearDef_190 k o * mvpolyPolyDef_540 k o := by
  have hs0 := sum_ne_zero_lem_6 k (Fin.last (k + 1))
  have matrix_linear_exists_lem_1318 : ∀ i : Fin k, (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (sum_ne_zero_lem_6 k _)
  have hP := matrix_linear_ne_zero_of_prod_lem (k := k)
  rw [prod_eq_lem_230]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => schemesCurvesDef_206 k j (matrixLinearDef_478 k 0 i) / matrixLinearDef_478 k 0 i) =
        Matrix.of fun i j => (if i = j then (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹ else 0) +
          (mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, matrix_linear_eq_lem_11400]
      simp only [matrixLinearDef_1160, Fin.cases_zero]
      rw [matrix_linear_eq_lem_5660, matrix_linear_eq_lem_1980]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, matrix_det_sum_eq_lem_10 k _ _ _ matrix_linear_exists_lem_1318, Finset.prod_inv_distrib, matrixLinearDef_190, if_neg h0, prod_eq_lem_288]
    have hS : ∑ i : Fin k, 1 * ((mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ / (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, mvpolyPolyDef_540 k i.castSucc.succ) / mvpolyPolyDef_540 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, matrix_linear_eq_of_sum_lem_36]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => schemesCurvesDef_206 k j (matrixLinearDef_478 k (Fin.last k).succ i) /
            matrixLinearDef_478 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, matrix_linear_eq_lem_11400]
        simp only [matrixLinearDef_1160, Fin.cases_succ, Fin.lastCases_last]
        rw [matrix_linear_eq_lem_5660, matrix_linear_eq_zero_lem_1658]
        ring
      rw [hM, matrix_det_sum_eq_lem_10 k _ _ _ matrix_linear_exists_lem_1318, Finset.prod_inv_distrib, matrixLinearDef_190, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => schemesCurvesDef_206 k j (matrixLinearDef_478 k m.castSucc.succ i) /
            matrixLinearDef_478 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (mvpolyPolyDef_540 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, matrix_linear_eq_lem_11400]
        simp only [matrixLinearDef_1160, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases core_arithmetic_eq_of_has_deriv_lem : i = m
        · subst core_arithmetic_eq_of_has_deriv_lem
          simp only [if_true]
          rw [matrix_linear_eq_lem_1980, matrix_linear_eq_zero_lem_1658]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg core_arithmetic_eq_of_has_deriv_lem]
          rw [matrix_linear_eq_lem_5660, matrix_linear_eq_zero_lem_1658]
          ring
      have coeff_ne_zero_of_val_lem : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, matrix_det_sum_eq_lem_10 k _ _ _ matrix_linear_exists_lem_1318, Finset.prod_inv_distrib, matrixLinearDef_190, if_neg coeff_ne_zero_of_val_lem]
      have hS : ∑ i : Fin k, (-(mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (mvpolyPolyDef_540 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (mvpolyPolyDef_540 k i.castSucc.succ)⁻¹) =
          (-(mvpolyPolyDef_540 k (Fin.last (k + 1)))⁻¹ - (mvpolyPolyDef_540 k m.castSucc.succ)⁻¹) *
            mvpolyPolyDef_540 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := sum_ne_zero_lem_6 k m.castSucc.succ
      field_simp
      ring

theorem prod_prop_lem_20 (o : Fin (k + 2)) :
    @Eq (MvpolyPolyStruct318 k) ((artinGaloisDef_110 k).matrixDetDef_90 (matrixLinearDef_478 k o))
      (matrixLinearDef_190 k o * mvpolyPolyDef_540 k o / ∏ i, mvpolyPolyDef_540 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => sum_ne_zero_lem_6 k i)
    (matrix_det_prod_eq_lem_46 o)

end WittSubspaceWeightsNs4

end Arithmetic2.V.PolynomialRingsNs496
