module
public import Proofs.Galois.GaloisNumberFieldPoly8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs4158.AuxNs5904
open aux_sym_4249 Polynomial
open aux_sym_9833.AuxNs4795 (auxDef_6335 sumDef_10 finset_sum_eq_lem_126 poly_sum_le_lem_3 sum_eq_lem_852 coeff_eq_of_poly_lem_51 coeff_eq_of_poly_lem_58 poly_le_lem_114 poly_sum_le_of_finset_lem_3 aux_eq_lem_16603 aux_eq_lem_916 sum_prod_eq_of_finset_lem_36 aux_lem_8624 aux_lem_2990 eq_zero_of_poly_finset_lem)

section AuxNs2553
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) {s : Fin k → ℕ} {e : ℕ}

def polySumDef_34 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  polyProdDef_13 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * auxDef_6335 s e (auxDef_5831 E) p

theorem matrix_coeff_eq_of_sum_lem (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (matrixCoeffSumDef E s e).mulVec c r = (polySumDef_34 E c).coeff r := by
  have h1 : ∀ j : Fin e, polyProdDef_13 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (polyProdDef_13 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_lem_291, coeff_eq_of_sum_lem, aux_sym_10033.polyMatrixCoeffDef_3,
    polySumDef_34, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_sum_le_lem_7 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (polySumDef_34 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold polySumDef_34
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := poly_sum_le_of_finset_lem_3 Finset.univ (fun v => auxDef_5831 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [prod_eq_lem_131]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (poly_sum_le_lem_3 he _ p)

theorem sum_eq_of_poly_finset_lem_14 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem sum_prod_lem_14 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (polySumDef_34 E c) =
      (∏ v, polyDef_48 ((auxDef_5831 E v 0).2, (auxDef_5831 E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * auxDef_6335 s e (fun v a => ((auxDef_5831 E v a).2, (auxDef_5831 E v a).1)) p := by
  unfold polySumDef_34
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, prod_eq_lem_131,
      reflect_mul _ _ (poly_sum_le_of_finset_lem_3 _ _ _) h2, sum_prod_eq_of_finset_lem_36]
  · rw [sum_eq_of_poly_finset_lem_14]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, sum_eq_lem_852 he]

theorem aux_ne_zero_lem_441 (h₀ : E.aux_sym_10349 (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [aux_sym_10033.AuxStruct29.aux_sym_378] using this

theorem eq_zero_of_sum_lem_11 (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : polySumDef_34 E c = 0) : c = 0 := by
  have hrel := sum_prod_lem_14 E he c
  rw [hc, reflect_zero] at hrel
  have hd := eq_zero_of_poly_finset_lem (fun v => ((auxDef_5831 E v 0).2, (auxDef_5831 E v 0).1))
    (fun v => ((auxDef_5831 E v 1).2, (auxDef_5831 E v 1).1)) s (sumDef_10 s e) (fun v => aux_ne_zero_lem_441 E h₀ v)
    (fun v => aux_lem_8624 fun h => E.det v (by
      simp only [auxDef_5831] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => aux_lem_8624 fun h => E.aux_sym_6434 hvu (by
      simp only [auxDef_5831] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : polyProdDef_13 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [polySumDef_34, hr] using hc
  have hπ : polyProdDef_13 E s ≠ 0 := by
    rw [prod_eq_lem_131]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => aux_ne_zero_lem_441 E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [polyDef_48, auxDef_5831] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem eq_zero_of_matrix_sum_lem (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (matrixCoeffSumDef E s e).mulVec c = 0) : c = 0 := by
  apply eq_zero_of_sum_lem_11 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [matrix_coeff_eq_of_sum_lem] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := poly_sum_le_lem_7 E he c; omega)

theorem eq_zero_of_sum_lem_7 (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : aux_sym_47 h.W.M.W (matrixCoeffSumDef E s e) x = 0) : x = 0 := by
  have aux_sym_5181 : LinearMap.ker (Matrix.toLin' (matrixCoeffSumDef E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => eq_zero_of_matrix_sum_lem E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (matrixCoeffSumDef E s e)).exists_leftInverse_of_injective aux_sym_5181
  have hst : LinearMap.toMatrix' g * matrixCoeffSumDef E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (matrixCoeffSumDef E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = aux_sym_47 h.W.M.W (LinearMap.toMatrix' g * matrixCoeffSumDef E s e) x := by rw [hst]; simp
    _ = aux_sym_47 h.W.M.W (LinearMap.toMatrix' g) (aux_sym_47 h.W.M.W (matrixCoeffSumDef E s e) x) := aux_sym_10662 _ _ _
    _ = 0 := by rw [hx, map_zero]



end AuxNs2553

end aux_sym_9833.Field.AuxNs4158.AuxNs5904
