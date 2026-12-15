module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic160

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace CoreArithmeticVecNs
open PlacedTensorLiouville Polynomial

section AbelianHeightsNs216
variable {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {s : Fin k → ℕ} {e : ℕ}

def coeffSumDef_20 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  sumProdDef_20 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p

theorem coeff_eq_of_sum_lem_24 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)).mulVec c r = (coeffSumDef_20 E c).coeff r := by
  have h1 : ∀ j : Fin e, sumProdDef_20 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (sumProdDef_20 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_lem_300, coeff_eq_of_sum_lem_4, ConvexMeasureNs2026.matrixCoeffDef_6,
    coeffSumDef_20, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nat_deg_sum_le_lem_10 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (coeffSumDef_20 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold coeffSumDef_20
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := nat_deg_sum_prod_le_lem_4 Finset.univ (fun v => coreArithmeticDef_1212 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [sum_prod_eq_lem_144]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (nat_deg_sum_le_lem_4 he _ p)

theorem sum_mem_lem_1444 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem sum_prod_eq_lem_90 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    reflect (e + ∑ v, s v - 1) (coeffSumDef_20 E c) =
      (∏ v, IsNatDegLePred6 ((coreArithmeticDef_1212 E v 0).2, (coreArithmeticDef_1212 E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * mvpolyPolySuppDef_44 s e (fun v a => ((coreArithmeticDef_1212 E v a).2, (coreArithmeticDef_1212 E v a).1)) p := by
  unfold coeffSumDef_20
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, sum_prod_eq_lem_144,
      reflect_mul _ _ (nat_deg_sum_prod_le_lem_4 _ _ _) h2, sum_prod_mem_lem_242]
  · rw [sum_mem_lem_1444]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, sum_eq_lem_2398 he]

theorem artin_galois_ne_zero_lem_308 (h₀ : E.MatrixLinearNs2764 (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using this

theorem artin_galois_eq_zero_of_sum_lem_16 (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
    (hc : coeffSumDef_20 E c = 0) : c = 0 := by
  have hrel := sum_prod_eq_lem_90 E he c
  rw [hc, reflect_zero] at hrel
  have hd := core_arithmetic_eq_zero_of_coprime_sum_lem_2 (fun v => ((coreArithmeticDef_1212 E v 0).2, (coreArithmeticDef_1212 E v 0).1))
    (fun v => ((coreArithmeticDef_1212 E v 1).2, (coreArithmeticDef_1212 E v 1).1)) s (sumDef_36 s e) (fun v => artin_galois_ne_zero_lem_308 E h₀ v)
    (fun v => coprime_ne_zero_lem_4 fun h => E.det v (by
      simp only [coreArithmeticDef_1212] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => coprime_ne_zero_lem_4 fun h => E.IsMatrixLePred24 hvu (by
      simp only [coreArithmeticDef_1212] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : sumProdDef_20 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [coeffSumDef_20, hr] using hc
  have hπ : sumProdDef_20 E s ≠ 0 := by
    rw [sum_prod_eq_lem_144]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => artin_galois_ne_zero_lem_308 E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [IsNatDegLePred6, coreArithmeticDef_1212] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem artin_galois_eq_zero_of_sum_lem_4 (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)).mulVec c = 0) : c = 0 := by
  apply artin_galois_eq_zero_of_sum_lem_16 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [coeff_eq_of_sum_lem_24] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := nat_deg_sum_le_lem_10 E he c; omega)

theorem inj_prop_of_sum_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (IsMatrixCoeffSumLePred2 E s e).mulVec := by
  intro a b hab
  have h : (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (IsMatrixCoeffSumLePred2 E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e) = (IsMatrixCoeffSumLePred2 E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := artin_galois_eq_zero_of_sum_lem_4 E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem artin_galois_eq_zero_of_sum_lem_6 (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)) x = 0) : x = 0 := by
  have det_exists_lem_30 : LinearMap.ker (Matrix.toLin' (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => artin_galois_eq_zero_of_sum_lem_4 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e))).exists_leftInverse_of_injective det_exists_lem_30
  have hst : LinearMap.toMatrix' g * matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = arithmeticAction A.M.W (LinearMap.toMatrix' g * matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)) x := by rw [hst]; simp
    _ = arithmeticAction A.M.W (LinearMap.toMatrix' g) (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)) x) := core_arithmetic_eq_lem_24950 _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem sum_prop_lem_6 (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have h_step_hyp_1538 : ∀ v a b, |E.submoduleZmodDef_2 v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.submoduleZmodDef_2 v a b).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.submoduleZmodDef_2 ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((h_step_hyp_1538 _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(coreArithmeticDef_160 E v a).1| ≤ E.H := fun v a => h_step_hyp_1538 v a 0
  have h2 : ∀ v a, |(coreArithmeticDef_160 E v a).2| ≤ E.H := fun v a => h_step_hyp_1538 v a 1
  have matrix_linear_le_lem_796 : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have h_le_hyp_338 : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |IsMatrixCoeffSumLePred2 E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [IsMatrixCoeffSumLePred2, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := coeff_abs_sum_le_lem_4 Finset.univ (fun v => coreArithmeticDef_160 E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) matrix_linear_le_lem_796 (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ h_le_hyp_338 (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, IsNatDegLePred6 (coreArithmeticDef_160 E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using coeff_abs_sum_le_lem_4 (Finset.univ.erase p.1) (fun v => coreArithmeticDef_160 E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) matrix_linear_le_lem_796 m
      have hq := coeff_abs_le_lem_36 (h1 p.1 1) (h2 p.1 1) hp (sumDef_36 s e p.1 - p.2)
      have hl := coeff_abs_le_lem_36 (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [IsMatrixCoeffSumLePred2, Sum.elim_inr, mvpolyPolySuppDef_44, mul_assoc]
      rw [← sum_mem_lem_1612 he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [matrixMatrixDef_262, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end AbelianHeightsNs216

end CoreArithmeticVecNs

end AnalyticZeroFree
