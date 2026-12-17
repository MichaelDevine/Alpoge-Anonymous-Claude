module

public import Proofs.Polynomial.PolySubmoduleFinsetMem2

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open aux_sym_4249 Polynomial

section Values
variable {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}

theorem aux_iff_lem_1080 {n : ℤ} {e : ℕ} {x : Fin e → A.M.W} :
    x ∈ (iInfDef_7 E s n e).1 ↔ ∀ v, x ∈ (auxDef_3330 E v (n * s v) e).1 := by
  rw [iInfDef_7, ← Finset.inf_univ_eq_iInf, AuxStruct26.Sub.eq_of_finset_lem_127, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem sum_lem_258 (h₀ : E.aux_sym_10349 (0, 1)) (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    aux_sym_279.aux_sym_4418 (matrixCoeffSumDef E s e) (aux_sym_279.aux_decl_764 (iInfDef_7 E s n e)
      (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      iInfDef_7 E s (n + 1) (e + ∑ v, s v) := by
  have hle := sum_le_lem_236 E hW n he
  have aux_sym_5181 : ∀ S : A.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_)
    have h2 : aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [AuxStruct26.Sub.iff_of_matrix_lem] at this
      simpa using this
    rw [eq_zero_of_sum_lem_7 E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : aux_sym_3844.aux_sym_6360 (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) ≤ aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_sym_4418 (matrixCoeffSumDef E s e)
      (aux_sym_279.aux_decl_764 (iInfDef_7 E s n e)
        (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (finset_sum_le_lem_7 E s n e).trans (le_of_eq ?_)
    have aux_sym_5060 := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) (aux_sym_279.aux_decl_764 (iInfDef_7 E s n e)
      (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [aux_sym_5181, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at aux_sym_5060
    rw [aux_sym_279.aux_sym_4418, ← aux_sym_5060, aux_sym_279.aux_decl_764, aux_sym_3844.aux_eq_lem_431, aux_sym_10033.sum_eq_lem_866, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (aux_sym_3844.aux_sym_4351 hlt) (not_lt.2 hlg)

theorem aux_eq_lem_3071 {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [aux_sym_9294, Finset.sum_eq_single ⟨0, he⟩]
  · simp [aux_sym_10033.aux_sym_8762]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [aux_sym_10033.aux_sym_8762, zero_pow this]
  · simp

theorem coeff_eq_of_poly_lem_72 (Q : ℚ[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_10033.polyMatrixCoeffDef_3 Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [aux_sym_9294, Finset.sum_eq_single ⟨0, he⟩]
  · simp [aux_sym_10033.polyMatrixCoeffDef_3]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [aux_sym_10033.polyMatrixCoeffDef_3, hj0]
  · simp

theorem coeff_ne_zero_lem_3 (h₀ : E.aux_sym_10349 (0, 1)) : (polyProdDef_13 E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, polyProdDef_13, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using aux_ne_zero_lem_441 E h₀ v)

theorem mem_of_sum_lem_5 (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : polyCoeffDef_4 e (polyProdDef_13 E s ^ 2) y ∈ (iInfDef_7 E s n e).1 := by
  rw [aux_iff_lem_1080]
  intro w
  have aux_sym_1538 : (1 : ℚ[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := poly_mem_lem_3 E w (aux_mem_lem_2136 E hW n w hy)
  have h1 := sum_prod_mem_of_poly_lem_5 E w aux_sym_1538 h0 (Finset.univ.erase w) (fun u => auxDef_5831 E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, polyDef_48 (auxDef_5831 E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (poly_sum_le_of_finset_lem_3 _ _ _).trans_lt (by omega)
  have h2 := mem_of_poly_lem_12 E w hdP h1 (s w * 2)
  have h_step_56180 : (polyDef_48 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := poly_le_lem_114 (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := mem_of_poly_lem_26 E w h_step_56180 h2 ((0 : ℚ), (1 : ℚ)) (e - 1 - 2 * ∑ v, s v)
  have hQ : polyDef_48 ((0 : ℚ), (1 : ℚ)) ^ (e - 1 - 2 * ∑ v, s v) * (polyDef_48 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      polyProdDef_13 E s ^ 2 := by
    have e1 : polyDef_48 ((0 : ℚ), (1 : ℚ)) = 1 := by simp [polyDef_48]
    rw [e1, one_pow, one_mul, hP, mul_one, prod_eq_lem_131,
      ← Finset.mul_prod_erase Finset.univ (fun u => polyDef_48 (auxDef_5831 E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (iff_of_poly_lem_13 E w (by omega)).1 h3

theorem le_of_sum_lem_15 (h₀ : E.aux_sym_10349 (0, 1)) (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) e) (iInfDef_7 E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (polyProdDef_13 E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (coeff_ne_zero_lem_3 E h₀) (coeff_ne_zero_lem_3 E h₀)
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine AuxStruct26.Sub.aux_sym_206.2 ⟨((polyProdDef_13 E s ^ 2).coeff 0)⁻¹ • polyCoeffDef_4 e (polyProdDef_13 E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (mem_of_sum_lem_5 E hW n he hy'), ?_⟩
  rw [map_smul, aux_eq_lem_3071 he0]
  funext u
  simp [polyCoeffDef_4, smul_smul, inv_mul_cancel₀ hc]

end Values

end AuxNs4795

end aux_sym_9833
