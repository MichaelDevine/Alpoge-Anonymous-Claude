module

public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberFieldEq26
public import Proofs.Measure.MeasureNumberFieldPolyLe

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020 aux_sym_10207.AuxNs214.aux_sym_7961

namespace AuxNs5382

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

def polyProdDef_12 (E : h.AuxNs4061 k) : L[X] := ∏ v, aux_sym_10033.polyMatrixDef_9 (E.g v) 0

def polyFinsetProdDef_10 (E : h.AuxNs4061 k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, aux_sym_10033.polyMatrixDef_9 (E.g w) 0

theorem aux_eq_lem_1634 (E : h.AuxNs4061 k) (v : Fin k) : polyProdDef_12 E = aux_sym_10033.polyMatrixDef_9 (E.g v) 0 * polyFinsetProdDef_10 E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => aux_sym_10033.polyMatrixDef_9 (E.g w) 0) (Finset.mem_univ v)).symm

theorem poly_le_lem_50 (E : h.AuxNs4061 k) : (polyProdDef_12 E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (aux_sym_10033.polyMatrixDef_9 (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => aux_sym_10033.AuxNs1672.poly_le_of_matrix_lem_2 _ 0
    _ = k := by simp

theorem poly_le_lem_109 (E : h.AuxNs4061 k) (v : Fin k) (c : ℕ) : (polyFinsetProdDef_10 E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (aux_sym_10033.polyMatrixDef_9 (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => aux_sym_10033.AuxNs1672.poly_le_of_matrix_lem_2 _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem poly_le_lem_141 (E : h.AuxNs4061 k) (j m : ℕ) : (polyProdDef_12 E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (poly_le_lem_50 E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem coeff_ne_zero_lem_4 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) : (polyProdDef_12 E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, polyProdDef_12, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [aux_sym_10033.polyMatrixDef_9, aux_sym_10033.AuxStruct29.aux_sym_378] using this

theorem alg_hom_eq_lem_59 (E : h.AuxNs4061 k) (v : Fin k) : (aux_sym_3447 E v).map (algebraMap (𝓞 L) L) = aux_sym_10033.polyMatrixDef_9 (E.g v) 0 := by
  rw [aux_sym_3447, aux_sym_10033.AuxNs1672.eq_of_matrix_ring_hom_lem_31, E.cast v]

theorem matrix_lem_28 (E : h.AuxNs4061 k) (b : ℕ) : (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) =
    aux_sym_10033.AuxNs777.aux_sym_3327 (fun m : Fin (aux_sym_8738 k b) => polyProdDef_12 E ^ ((aux_sym_8738 k b - 1 - m) / k) * X ^ (m : ℕ)) (aux_sym_8738 k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, aux_sym_1749, aux_sym_10033.AuxNs777.aux_sym_3327]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    aux_sym_3665, Polynomial.map_prod]
  simp only [alg_hom_eq_lem_59]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (aux_sym_8738 k b) ⊕ Fin (k * b)) ≃ Fin (aux_sym_8738 k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold aux_sym_8738; ring)))

theorem aux_eq_lem_4577 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem aux_eq_lem_1818 {b : ℕ} (m : Fin (aux_sym_8738 k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem aux_eq_lem_7062 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (aux_sym_8738 k b + m) := by
  simp [sig]

def aux_sym_3594 (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin (aux_sym_8738 k (2 * b))) (Fin (k * b)) L :=
  (toF (aux_sym_1749 E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def aux_sym_3018 (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin (aux_sym_8738 k (2 * b))) (Fin (aux_sym_8738 k b)) L :=
  (toF (aux_sym_1749 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def matrixDef_113 (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin (aux_sym_8738 k (2 * b))) (Fin (k * b)) L :=
  (toF (aux_sym_1749 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem matrix_lem_53 (E : h.AuxNs4061 k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (aux_sym_8738 k b) ⊕ Fin (k * b)) → h.W.M.W) :
    aux_sym_47 h.W.M.W (toF (aux_sym_1749 E (2 * b)) : Matrix (Fin (aux_sym_8738 k (2 * b))) (Fin (aux_sym_8738 k (2 * b))) L) (y ∘ (sig k b).symm) =
      aux_sym_47 h.W.M.W (aux_sym_3594 E b) (fun m => y (Sum.inl m)) + (aux_sym_47 h.W.M.W (aux_sym_3018 E b) (fun m => y (Sum.inr (Sum.inl m))) +
        aux_sym_47 h.W.M.W (matrixDef_113 E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, aux_sym_9294, aux_sym_3594, aux_sym_3018, matrixDef_113, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem aux_eq_lem_8774 (k b : ℕ) : aux_sym_8738 k b = 2 * (k * b) := by unfold aux_sym_8738; ring

theorem aux_eq_lem_9133 (k b : ℕ) : aux_sym_8738 k (2 * b) = 4 * (k * b) := by unfold aux_sym_8738; ring

theorem aux_eq_lem_10748 (E : h.AuxNs4061 k) (hk : 0 < k) (b : ℕ) :
    aux_sym_3594 E b = aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_12 E ^ (3 * b)) (k * b) (aux_sym_8738 k (2 * b)) *
      aux_sym_10033.AuxNs777.aux_sym_3327 (fun m : Fin (k * b) => polyProdDef_12 E ^ ((aux_sym_8738 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have aux_sym_8921 : ∀ m : Fin (k * b),
      (polyProdDef_12 E ^ ((aux_sym_8738 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (poly_le_lem_141 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (aux_sym_8738 k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [aux_eq_lem_9133] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have aux_sym_7858 : k * (3 * b) = 3 * (k * b) := by ring
    rw [aux_sym_7858]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [aux_sym_10033.AuxNs777.eq_of_poly_lem_270 _ aux_sym_8921]
  ext r m
  simp only [aux_sym_3594, Matrix.submatrix_apply, id, matrix_lem_28, aux_sym_10033.AuxNs777.aux_sym_3327, aux_eq_lem_4577]
  congr 1
  have h3 : 3 * b ≤ (aux_sym_8738 k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, aux_eq_lem_9133]
    have hm : (m : ℕ) < k * b := m.2
    have aux_sym_7858 : 3 * b * k = 3 * (k * b) := by ring
    rw [aux_sym_7858]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem matrix_eq_lem_12 (E : h.AuxNs4061 k) (hk : 0 < k) (b : ℕ) :
    aux_sym_3018 E b = aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_12 E ^ b * X ^ (k * b)) (aux_sym_8738 k b) (aux_sym_8738 k (2 * b)) *
      (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) := by
  have aux_sym_8921 : ∀ m : Fin (aux_sym_8738 k b), (polyProdDef_12 E ^ ((aux_sym_8738 k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < aux_sym_8738 k b := by
    intro m
    refine (poly_le_lem_141 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (aux_sym_8738 k b - 1 - m) k
    have hm := m.2
    generalize k * ((aux_sym_8738 k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [matrix_lem_28 E b, aux_sym_10033.AuxNs777.eq_of_poly_lem_270 _ aux_sym_8921]
  ext r m
  simp only [aux_sym_3018, Matrix.submatrix_apply, id, matrix_lem_28, aux_sym_10033.AuxNs777.aux_sym_3327, aux_eq_lem_1818]
  congr 1
  have hj : (aux_sym_8738 k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (aux_sym_8738 k b - 1 - m) / k := by
    have e1 : aux_sym_8738 k (2 * b) - 1 - (k * b + (m : ℕ)) = (aux_sym_8738 k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < aux_sym_8738 k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [aux_eq_lem_8774] at hm
      rw [aux_eq_lem_9133, aux_eq_lem_8774]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem poly_eq_lem_111 (E : h.AuxNs4061 k) (hk : 0 < k) (b : ℕ) :
    matrixDef_113 E b = aux_sym_10033.polyMatrixCoeffDef_3 ((X : L[X]) ^ (3 * (k * b))) (k * b) (aux_sym_8738 k (2 * b)) *
      aux_sym_10033.AuxNs777.aux_sym_3327 (fun m : Fin (k * b) => polyProdDef_12 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have aux_sym_8921 : ∀ m : Fin (k * b), (polyProdDef_12 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (poly_le_lem_141 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [aux_sym_10033.AuxNs777.eq_of_poly_lem_270 _ aux_sym_8921]
  ext r m
  simp only [matrixDef_113, Matrix.submatrix_apply, id, matrix_lem_28, aux_sym_10033.AuxNs777.aux_sym_3327, aux_eq_lem_7062]
  congr 1
  have hj : (aux_sym_8738 k (2 * b) - 1 - (k * b + (aux_sym_8738 k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [aux_eq_lem_9133, aux_eq_lem_8774]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (aux_sym_8738 k b + (m : ℕ)) = 3 * (k * b) + m := by rw [aux_eq_lem_8774]; ring
  rw [hj, hx, pow_add]
  ring

theorem aux_eq_lem_12945 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    auxDef_3260 E z v a e = aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem aux_lem_118 (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem poly_matrix_eq_lem_2 : (X : L[X]) = aux_sym_10033.polyMatrixDef_9 (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [aux_sym_10033.polyMatrixDef_9]

theorem matrix_ne_zero_lem_5 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem poly_le_lem_87 (E : h.AuxNs4061 k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (polyFinsetProdDef_10 E v ^ b * X ^ (k * b)).natDegree + aux_sym_8738 k b ≤ aux_sym_8738 k (2 * b) - b := by
  have h1 := poly_le_lem_109 E v b
  have h2 := natDegree_mul_le (p := polyFinsetProdDef_10 E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have h_step_33515 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [aux_eq_lem_9133, aux_eq_lem_8774]
  generalize (polyFinsetProdDef_10 E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (polyFinsetProdDef_10 E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 h_step_33515 ⊢
  omega

theorem aux_eq_lem_6282 (E : h.AuxNs4061 k) (hk : 0 < k) (h₀ : E.aux_sym_10349 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_12 E ^ b * X ^ (k * b)) (aux_sym_8738 k b) (aux_sym_8738 k (2 * b)))
      (auxDef_3260 E u v ((2 * b : ℕ) : ℤ) (aux_sym_8738 k (2 * b))) = auxDef_3260 E u v (b : ℤ) (aux_sym_8738 k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.aux_sym_6434 (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have h_step_33515 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have aux_sym_4735 : aux_sym_8738 k (2 * b) = (aux_sym_8738 k (2 * b) - b) + b := by
    rw [aux_eq_lem_9133]; generalize k * b = K at h_step_33515 ⊢; omega
  have aux_sym_2947 : aux_sym_8738 k (2 * b) - b = (aux_sym_8738 k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, aux_eq_lem_9133, aux_eq_lem_8774]; generalize k * b = K at h_step_33515 ⊢; omega
  have h_step_21208 : ((X : L[X]) ^ (k * b)).natDegree + aux_sym_8738 k b ≤ aux_sym_8738 k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : polyProdDef_12 E ^ b * X ^ (k * b) = aux_sym_10033.polyMatrixDef_9 (E.g v) 0 ^ b * (polyFinsetProdDef_10 E v ^ b * X ^ (k * b)) := by
    rw [aux_eq_lem_1634 E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [aux_eq_lem_12945, aux_eq_lem_12945, hF, ← aux_sym_10033.AuxNs777.eq_of_poly_lem_68 _ (poly_le_lem_87 E hk v b), ← AuxStruct26.Sub.aux_eq_lem_255,
    aux_sym_9833.eq_of_matrix_det_lem_59 (E.det v) b _ _ _ aux_sym_4735]
  simp only [hU]
  rw [← aux_sym_10033.AuxNs777.eq_of_poly_lem_68 (polyFinsetProdDef_10 E v ^ b) h_step_21208 (aux_sym_8738 k (2 * b) - b), ← AuxStruct26.Sub.aux_eq_lem_255]
  rw [show polyFinsetProdDef_10 E v ^ b = ∏ w ∈ Finset.univ.erase v, aux_sym_10033.polyMatrixDef_9 (E.g w) 0 ^ b by rw [polyFinsetProdDef_10, Finset.prod_pow]]
  rw [aux_sym_9833.sum_prod_eq_of_matrix_lem (E.det v) (aux_lem_118 u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ aux_sym_2947]
  rw [poly_matrix_eq_lem_2, aux_sym_9833.eq_of_matrix_det_lem_60 (E.det v) (aux_lem_118 u v _) (matrix_ne_zero_lem_5 E h₀ v) (k * b) (aux_sym_8738 k b) _ rfl]

theorem aux_le_lem_1988 (E : h.AuxNs4061 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (aux_sym_8738 k b))).map (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_12 E ^ b * X ^ (k * b)) (aux_sym_8738 k b) (aux_sym_8738 k (2 * b))) ≤
      aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) U (aux_sym_8738 k (2 * b)) := by
  have h_step_33515 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have aux_sym_4735 : aux_sym_8738 k (2 * b) = (aux_sym_8738 k (2 * b) - b) + b := by
    rw [aux_eq_lem_9133]; generalize k * b = K at h_step_33515 ⊢; omega
  rw [show polyProdDef_12 E ^ b * X ^ (k * b) = aux_sym_10033.polyMatrixDef_9 (E.g v) 0 ^ b * (polyFinsetProdDef_10 E v ^ b * X ^ (k * b)) by
    rw [aux_eq_lem_1634 E v, mul_pow, mul_assoc]]
  exact le_of_poly_matrix_lem_3 (E.det v) hU _ (poly_le_lem_87 E hk v b) aux_sym_4735

theorem aux_le_lem_1695 (E : h.AuxNs4061 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_12 E ^ (3 * b)) (k * b) (aux_sym_8738 k (2 * b))) ≤
      aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) U (aux_sym_8738 k (2 * b)) := by
  have h_step_33515 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (polyFinsetProdDef_10 E v ^ (3 * b)).natDegree + k * b ≤ aux_sym_8738 k (2 * b) - 3 * b := by
    have h1 := poly_le_lem_109 E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [aux_eq_lem_9133]
    generalize (polyFinsetProdDef_10 E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 h_step_33515 ⊢
    omega
  have hE : aux_sym_8738 k (2 * b) = (aux_sym_8738 k (2 * b) - 3 * b) + 3 * b := by
    rw [aux_eq_lem_9133]; generalize k * b = K at h_step_33515 ⊢; omega
  rw [show polyProdDef_12 E ^ (3 * b) = aux_sym_10033.polyMatrixDef_9 (E.g v) 0 ^ (3 * b) * polyFinsetProdDef_10 E v ^ (3 * b) by rw [aux_eq_lem_1634 E v, mul_pow]]
  exact le_of_poly_matrix_lem_3 (E.det v) hU _ hQ hE

theorem poly_lem_47 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 ((X : L[X]) ^ (3 * (k * b))) (k * b) (aux_sym_8738 k (2 * b))) (aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) U (aux_sym_8738 k (2 * b))) =
      aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) U (k * b) := by
  rw [poly_matrix_eq_lem_2]
  exact aux_sym_9833.eq_of_matrix_det_lem_60 (E.det v) hU (matrix_ne_zero_lem_5 E h₀ v) _ _ _ (by rw [aux_eq_lem_9133]; ring)

end AuxNs5382

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982
