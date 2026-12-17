module

public import Proofs.Polynomial.PolyMatrixFinset10

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open aux_sym_4249 Polynomial

section AuxNs2553
variable {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {e : ℕ}

def polySumDef_34 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  polyProdDef_13 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * auxDef_6335 s e (auxDef_5831 E) p

theorem matrix_coeff_eq_of_sum_lem (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)).mulVec c r = (polySumDef_34 E c).coeff r := by
  have h1 : ∀ j : Fin e, polyProdDef_13 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (polyProdDef_13 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_lem_88, coeff_eq_of_sum_lem_2, aux_sym_10033.polyMatrixCoeffDef_3,
    polySumDef_34, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_sum_le_lem_7 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (polySumDef_34 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold polySumDef_34
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := poly_sum_le_of_finset_lem_3 Finset.univ (fun v => auxDef_5831 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [prod_eq_lem_131]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (poly_sum_le_lem_3 he _ p)

theorem sum_eq_of_poly_finset_lem_14 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem sum_prod_lem_14 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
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

theorem eq_zero_of_sum_lem_11 (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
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
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)).mulVec c = 0) : c = 0 := by
  apply eq_zero_of_sum_lem_11 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [matrix_coeff_eq_of_sum_lem] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := poly_sum_le_lem_7 E he c; omega)

theorem matrix_injective_of_sum_lem (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (matrixCoeffSumDef E s e).mulVec := by
  intro a b hab
  have h : (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (matrixCoeffSumDef E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : aux_sym_9362 ℚ (matrixCoeffSumDef E s e) = (matrixCoeffSumDef E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := eq_zero_of_matrix_sum_lem E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem eq_zero_of_sum_lem_7 (h₀ : E.aux_sym_10349 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) x = 0) : x = 0 := by
  have aux_sym_5181 : LinearMap.ker (Matrix.toLin' (aux_sym_9362 ℚ (matrixCoeffSumDef E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => eq_zero_of_matrix_sum_lem E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (aux_sym_9362 ℚ (matrixCoeffSumDef E s e))).exists_leftInverse_of_injective aux_sym_5181
  have hst : LinearMap.toMatrix' g * aux_sym_9362 ℚ (matrixCoeffSumDef E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (aux_sym_9362 ℚ (matrixCoeffSumDef E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = aux_sym_47 A.M.W (LinearMap.toMatrix' g * aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) x := by rw [hst]; simp
    _ = aux_sym_47 A.M.W (LinearMap.toMatrix' g) (aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) x) := aux_sym_10662 _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem sum_lem_38 (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    matrixDef_16 (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have h_step_1308 : ∀ v a b, |E.aux_sym_9587 v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.aux_sym_9587 v a b).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.aux_sym_9587 ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((h_step_1308 _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(auxDef_504 E v a).1| ≤ E.H := fun v a => h_step_1308 v a 0
  have h2 : ∀ v a, |(auxDef_504 E v a).2| ≤ E.H := fun v a => h_step_1308 v a 1
  have aux_sym_3753 : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have h_step_1207 : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |matrixCoeffSumDef E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [matrixCoeffSumDef, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := coeff_sum_le_of_poly_lem_2 Finset.univ (fun v => auxDef_504 E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) aux_sym_3753 (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ h_step_1207 (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, polyDef_48 (auxDef_504 E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using coeff_sum_le_of_poly_lem_2 (Finset.univ.erase p.1) (fun v => auxDef_504 E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) aux_sym_3753 m
      have hq := coeff_le_of_poly_lem_24 (h1 p.1 1) (h2 p.1 1) hp (sumDef_10 s e p.1 - p.2)
      have hl := coeff_le_of_poly_lem_24 (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [matrixCoeffSumDef, Sum.elim_inr, auxDef_6335, mul_assoc]
      rw [← finset_sum_eq_lem_126 he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [aux_sym_9362, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end AuxNs2553

end AuxNs4795

end aux_sym_9833
