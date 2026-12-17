module

public import Proofs.NumberField.NumberFieldPolyFinsetEq3

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace aux_sym_10207.AuxNs214.aux_sym_7961.GaloisNumberFieldNs90

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020 aux_sym_10207.AuxNs214.aux_sym_7961 aux_sym_10207.AuxNs214.aux_sym_7961.NumberFieldPolyNs6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem eq_of_matrix_det_lem_95 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem eq_of_matrix_det_lem_71 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def aux_sym_1754 (E : h.AuxNs4061 k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.aux_sym_9587 v 0 1), algebraMap (𝓞 L) L (E.aux_sym_9587 v 0 0))

theorem aux_lem_23058 (E : h.AuxNs4061 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (aux_sym_8738 k 1)) :
    (toF (𝔽 := L) (aux_decl_19 E 1) * toF (𝔽 := L) (aux_sym_1749 E 1)) (v, i) m =
      auxDef_426 (aux_sym_3665 E ^ ((aux_sym_8738 k 1 - 1 - m) / k) * X ^ (m : ℕ)) (aux_sym_8738 k 1 - 1) (aux_sym_1754 E v) := by
  have hk : aux_sym_8738 k 1 - 1 + 1 = aux_sym_8738 k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, auxDef_426, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, aux_decl_19, aux_sym_1749, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, aux_sym_10033.polyMatrixDef_9, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [eq_of_matrix_det_lem_95 _ (E.one v), eq_of_matrix_det_lem_71 _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [aux_sym_1754, map_mul, map_pow, map_neg, hcoe]
  ring

theorem aux_eq_zero_lem_71 (E : h.AuxNs4061 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (aux_sym_8738 k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (aux_decl_19 E 1) * toF (𝔽 := L) (aux_sym_1749 E 1)) (v, i) m = 0 := by
  rw [aux_lem_23058 E v i hi m]
  have hj : (aux_sym_8738 k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [aux_sym_8738]; omega) (by simp only [aux_sym_8738]; omega)
  have e : aux_sym_8738 k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (aux_sym_8738 k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, aux_sym_8738]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ aux_sym_8738 k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [aux_sym_8738]; omega)
  rw [hj, pow_one, e, show aux_sym_3665 E = ∏ w, (C (E.aux_sym_9587 w 0 0) * X + C (E.aux_sym_9587 w 0 1)) from rfl,
    card_prod_mem_of_poly_lem _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [aux_sym_1754, hcoe]
  ring

theorem aux_lem_6278 (E : h.AuxNs4061 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (aux_sym_8738 k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (aux_decl_19 E 1) * toF (𝔽 := L) (aux_sym_1749 E 1)) (v, i) m =
      (aux_sym_1754 E v).1 ^ (m : ℕ) * (aux_sym_1754 E v).2 ^ (aux_sym_8738 k 1 - 1 - m) := by
  rw [aux_lem_23058 E v i hi m]
  have h_step_52370 := m.isLt
  have hj : (aux_sym_8738 k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [aux_sym_8738] at *; omega)
  rw [hj, pow_zero, one_mul, aux_eq_lem_1247 _ _ (by omega)]

theorem eq_zero_of_sum_lem_8 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (x : Fin (aux_sym_8738 k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (aux_sym_8738 k 1), (if (m : ℕ) < k then (0 : L) else
      (aux_sym_1754 E v).1 ^ (m : ℕ) * (aux_sym_1754 E v).2 ^ (aux_sym_8738 k 1 - 1 - m)) • x m = 0)
    (m : Fin (aux_sym_8738 k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have h_step_52370 : (m : ℕ) < 2 * k := by have := m.isLt; simpa [aux_sym_8738] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.aux_sym_9587 v 0 1) ≠ 0 := by
    intro v aux_sym_6589
    apply h₀.2 v
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, toF, Matrix.map_apply, aux_sym_6589, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (aux_sym_1754 E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (aux_sym_1754 E v).2 / (aux_sym_1754 E v).1 := by
    intro v w hvw
    by_contra aux_sym_8036
    apply E.aux_sym_6434 aux_sym_8036
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [aux_sym_1754] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := aux_sym_8738 k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (aux_sym_8738 k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have aux_sym_6589 := congrArg φ (hx v)
      rw [map_sum, map_zero] at aux_sym_6589
      simp only [map_smul, smul_eq_mul] at aux_sym_6589
      have h_step_20824 : (aux_sym_1754 E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left h_step_20824
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) aux_sym_6589
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, aux_sym_8738] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, aux_sym_8738] at *; omega)
  have h_step_36023 : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ aux_sym_8036
      rw [if_neg]
      intro heq
      apply aux_sym_8036
      ext
      have := m'.isLt
      simp only [hN, aux_sym_8738] at *
      omega
    · simp
  rw [← h_step_36023, hQ, coeff_zero]

end aux_sym_10207.AuxNs214.aux_sym_7961.GaloisNumberFieldNs90
