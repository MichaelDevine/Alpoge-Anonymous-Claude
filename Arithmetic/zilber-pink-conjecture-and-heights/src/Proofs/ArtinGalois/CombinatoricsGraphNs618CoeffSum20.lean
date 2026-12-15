module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic1212

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
open PlacedTensorLiouville Polynomial
open AnalyticZeroFree.CoreArithmeticVecNs (mvpolyPolySuppDef_44 sumDef_36 sum_mem_lem_1612 nat_deg_sum_le_lem_4 sum_eq_lem_2398 coeff_eq_lem_706 coeff_eq_lem_840 nat_deg_sum_prod_le_lem_6 nat_deg_sum_prod_le_lem_4 core_arithmetic_eq_lem_25740 abs_sum_prod_mem_lem_4 sum_prod_mem_lem_242 coprime_ne_zero_lem_4 core_arithmetic_dvd_lem_8 core_arithmetic_eq_zero_of_coprime_sum_lem_2)

section AbelianHeightsNs216
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {e : ℕ}

def coeffSumDef_20 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  sumProdDef_20 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p

theorem coeff_eq_of_sum_lem_24 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (IsMatrixCoeffSumLePred2 E s e).mulVec c r = (coeffSumDef_20 E c).coeff r := by
  have h1 : ∀ j : Fin e, sumProdDef_20 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (sumProdDef_20 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_lem_850, coeff_eq_of_sum_lem, ConvexMeasureNs2026.matrixCoeffDef_6,
    coeffSumDef_20, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nat_deg_sum_le_lem_10 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (coeffSumDef_20 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold coeffSumDef_20
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := nat_deg_sum_prod_le_lem_4 Finset.univ (fun v => coreArithmeticDef_1212 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [sum_prod_eq_lem_144]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (nat_deg_sum_le_lem_4 he _ p)

theorem sum_mem_lem_1444 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem sum_prod_eq_lem_90 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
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

theorem artin_galois_eq_zero_of_sum_lem_16 (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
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
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (IsMatrixCoeffSumLePred2 E s e).mulVec c = 0) : c = 0 := by
  apply artin_galois_eq_zero_of_sum_lem_16 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [coeff_eq_of_sum_lem_24] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := nat_deg_sum_le_lem_10 E he c; omega)

theorem artin_galois_eq_zero_of_sum_lem_6 (h₀ : E.MatrixLinearNs2764 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : arithmeticAction h.W.M.W (IsMatrixCoeffSumLePred2 E s e) x = 0) : x = 0 := by
  have det_exists_lem_30 : LinearMap.ker (Matrix.toLin' (IsMatrixCoeffSumLePred2 E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => artin_galois_eq_zero_of_sum_lem_4 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (IsMatrixCoeffSumLePred2 E s e)).exists_leftInverse_of_injective det_exists_lem_30
  have hst : LinearMap.toMatrix' g * IsMatrixCoeffSumLePred2 E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (IsMatrixCoeffSumLePred2 E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = arithmeticAction h.W.M.W (LinearMap.toMatrix' g * IsMatrixCoeffSumLePred2 E s e) x := by rw [hst]; simp
    _ = arithmeticAction h.W.M.W (LinearMap.toMatrix' g) (arithmeticAction h.W.M.W (IsMatrixCoeffSumLePred2 E s e) x) := core_arithmetic_eq_lem_24950 _ _ _
    _ = 0 := by rw [hx, map_zero]



end AbelianHeightsNs216

end AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
