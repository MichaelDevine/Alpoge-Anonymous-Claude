module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom3

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open MvPolynomial aux_sym_4157

variable (k : ℕ)

theorem aux_eq_lem_188 {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem matrix_det_eq_lem_42 {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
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

section DerivationMvpolyNs25

variable {k}

theorem aux_eq_zero_lem_2105 (j : Fin k) : aux_decl_570 k j (mvpolyAlgHomDef_12 k 0) = 0 := by
  simp [mvpolyAlgHomDef_12]

theorem aux_eq_lem_3703 (i j : Fin k) :
    aux_decl_570 k j (mvpolyAlgHomDef_12 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [mvpolyAlgHomDef_12, aux_eq_lem_8678, mvpoly_alg_hom_eq_lem_61]

theorem aux_eq_lem_6959 (j : Fin k) : aux_decl_570 k j (mvpolyAlgHomDef_12 k (Fin.last (k + 1))) = -1 := by
  simp [mvpolyAlgHomDef_12, mvpoly_alg_hom_eq_lem_61]

end DerivationMvpolyNs25

def auxDef_10134 : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def auxDef_4251 (o : Fin (k + 2)) (j : Fin k) : mvpolyLocalizationDef_6 k :=
  mvpolyAlgHomDef_12 k (auxDef_10134 k o j).1 / mvpolyAlgHomDef_12 k (auxDef_10134 k o j).2

def auxDef_1589 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section AuxNs5246

variable {k}

theorem aux_eq_lem_6677 (i j : Fin k) :
    aux_decl_570 k j (mvpolyAlgHomDef_12 k i.castSucc.succ) / mvpolyAlgHomDef_12 k i.castSucc.succ =
      if i = j then (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹ else 0 := by
  rw [aux_eq_lem_3703]; split_ifs <;> simp

theorem aux_lem_4684 (j : Fin k) :
    aux_decl_570 k j (mvpolyAlgHomDef_12 k (Fin.last (k + 1))) / mvpolyAlgHomDef_12 k (Fin.last (k + 1)) =
      -(mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ := by
  rw [aux_eq_lem_6959, neg_div, one_div]

theorem aux_eq_lem_8810 : mvpolyAlgHomDef_12 k 0 = 1 := by simp [mvpolyAlgHomDef_12]

theorem prod_lem_52 : ∏ i, mvpolyAlgHomDef_12 k i =
    (∏ i : Fin k, mvpolyAlgHomDef_12 k i.castSucc.succ) * mvpolyAlgHomDef_12 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, aux_eq_lem_8810, one_mul, Fin.succ_last]

theorem sum_lem_122 : ∑ i : Fin k, mvpolyAlgHomDef_12 k i.castSucc.succ =
    -1 - mvpolyAlgHomDef_12 k (Fin.last (k + 1)) := by
  have h := sum_eq_zero_lem_21 k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, aux_eq_lem_8810, Fin.succ_last] at h
  linear_combination h

theorem prod_ne_zero_lem_9 : ∏ i : Fin k, mvpolyAlgHomDef_12 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_79 k _

theorem aux_lem_26979 (o : Fin (k + 2)) (i j : Fin k) :
    aux_decl_570 k j (auxDef_4251 k o i) / auxDef_4251 k o i =
      aux_decl_570 k j (mvpolyAlgHomDef_12 k (auxDef_10134 k o i).1) / mvpolyAlgHomDef_12 k (auxDef_10134 k o i).1 -
        aux_decl_570 k j (mvpolyAlgHomDef_12 k (auxDef_10134 k o i).2) / mvpolyAlgHomDef_12 k (auxDef_10134 k o i).2 :=
  aux_eq_lem_188 _ (aux_ne_zero_lem_79 k _) (aux_ne_zero_lem_79 k _)

theorem matrix_det_lem_23 (o : Fin (k + 2)) :
    (Matrix.of fun i j => aux_decl_570 k j (auxDef_4251 k o i) / auxDef_4251 k o i).det * ∏ i, mvpolyAlgHomDef_12 k i =
      auxDef_1589 k o * mvpolyAlgHomDef_12 k o := by
  have hs0 := aux_ne_zero_lem_79 k (Fin.last (k + 1))
  have aux_sym_9449 : ∀ i : Fin k, (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (aux_ne_zero_lem_79 k _)
  have hP := prod_ne_zero_lem_9 (k := k)
  rw [prod_lem_52]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => aux_decl_570 k j (auxDef_4251 k 0 i) / auxDef_4251 k 0 i) =
        Matrix.of fun i j => (if i = j then (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹ else 0) +
          (mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, aux_lem_26979]
      simp only [auxDef_10134, Fin.cases_zero]
      rw [aux_eq_lem_6677, aux_lem_4684]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, matrix_det_eq_lem_42 k _ _ _ aux_sym_9449, Finset.prod_inv_distrib, auxDef_1589, if_neg h0, aux_eq_lem_8810]
    have hS : ∑ i : Fin k, 1 * ((mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ / (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, mvpolyAlgHomDef_12 k i.castSucc.succ) / mvpolyAlgHomDef_12 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, sum_lem_122]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => aux_decl_570 k j (auxDef_4251 k (Fin.last k).succ i) /
            auxDef_4251 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, aux_lem_26979]
        simp only [auxDef_10134, Fin.cases_succ, Fin.lastCases_last]
        rw [aux_eq_lem_6677, aux_eq_zero_lem_2105]
        ring
      rw [hM, matrix_det_eq_lem_42 k _ _ _ aux_sym_9449, Finset.prod_inv_distrib, auxDef_1589, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => aux_decl_570 k j (auxDef_4251 k m.castSucc.succ i) /
            auxDef_4251 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (mvpolyAlgHomDef_12 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, aux_lem_26979]
        simp only [auxDef_10134, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases aux_sym_6739 : i = m
        · subst aux_sym_6739
          simp only [if_true]
          rw [aux_lem_4684, aux_eq_zero_lem_2105]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg aux_sym_6739]
          rw [aux_eq_lem_6677, aux_eq_zero_lem_2105]
          ring
      have aux_sym_8036 : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, matrix_det_eq_lem_42 k _ _ _ aux_sym_9449, Finset.prod_inv_distrib, auxDef_1589, if_neg aux_sym_8036]
      have hS : ∑ i : Fin k, (-(mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (mvpolyAlgHomDef_12 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (mvpolyAlgHomDef_12 k i.castSucc.succ)⁻¹) =
          (-(mvpolyAlgHomDef_12 k (Fin.last (k + 1)))⁻¹ - (mvpolyAlgHomDef_12 k m.castSucc.succ)⁻¹) *
            mvpolyAlgHomDef_12 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := aux_ne_zero_lem_79 k m.castSucc.succ
      field_simp
      ring

theorem prod_lem_65 (o : Fin (k + 2)) :
    @Eq (mvpolyLocalizationDef_6 k) ((finsetDef_20 k).aux_sym_10671 (auxDef_4251 k o))
      (auxDef_1589 k o * mvpolyAlgHomDef_12 k o / ∏ i, mvpolyAlgHomDef_12 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_79 k i)
    (matrix_det_lem_23 o)

end AuxNs5246

end aux_sym_5167.V.AuxNs1561
