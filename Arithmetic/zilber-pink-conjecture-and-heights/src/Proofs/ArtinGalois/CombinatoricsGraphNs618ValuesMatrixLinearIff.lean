module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
open PlacedTensorLiouville Polynomial
open AnalyticZeroFree.CoreArithmeticVecNs (mvpolyPolySuppDef_44 sumDef_36 sum_mem_lem_1612 nat_deg_sum_le_lem_4 sum_eq_lem_2398 coeff_eq_lem_706 coeff_eq_lem_840 nat_deg_sum_prod_le_lem_6 nat_deg_sum_prod_le_lem_4 core_arithmetic_eq_lem_25740 abs_sum_prod_mem_lem_4 sum_prod_mem_lem_242 coprime_ne_zero_lem_4 core_arithmetic_dvd_lem_8 core_arithmetic_eq_zero_of_coprime_sum_lem_2)

section Values
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem matrix_linear_iff_lem_646 {n : ℤ} {e : ℕ} {x : Fin e → h.W.M.W} :
    x ∈ (polyDef_126 E s n e).1 ↔ ∀ v, x ∈ (artinGaloisDef_416 E v (n * s v) e).1 := by
  rw [polyDef_126, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Sub.matrix_eq_lem_854, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem sum_eq_lem_2504 (h₀ : E.MatrixLinearNs2764 (0, 1)) (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    CoreArithmeticNs170.Sub.map (IsMatrixCoeffSumLePred2 E s e) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (polyDef_126 E s n e)
      (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      polyDef_126 E s (n + 1) (e + ∑ v, s v) := by
  have hle := sum_le_lem_798 E hW n he
  have det_exists_lem_30 : ∀ S : h.W.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixCoeffSumLePred2 E s e) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_)
    have h2 : arithmeticAction h.W.M.W (IsMatrixCoeffSumLePred2 E s e) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem] at this
      simpa using this
    rw [artin_galois_eq_zero_of_sum_lem_6 E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (polyDef_126 E s (n + 1) (e + ∑ v, s v)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map (IsMatrixCoeffSumLePred2 E s e)
      (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (polyDef_126 E s n e)
        (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (sum_le_lem_118 E s n e).trans (le_of_eq ?_)
    have mvpoly_poly_coeff_eq_lem_106 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (IsMatrixCoeffSumLePred2 E s e) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (polyDef_126 E s n e)
      (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [det_exists_lem_30, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at mvpoly_poly_coeff_eq_lem_106
    rw [← mvpoly_poly_coeff_eq_lem_106, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs2026.sum_eq_lem_2432, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt) (not_lt.2 hlg)

theorem matrix_linear_eq_lem_2468 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨0, he⟩]
  · simp [ConvexMeasureNs2026.matrixDef_770]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [ConvexMeasureNs2026.matrixDef_770, zero_pow this]
  · simp

theorem coeff_eq_lem_1022 (Q : L[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → h.W.M.W) :
    arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixCoeffDef_6 Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨0, he⟩]
  · simp [ConvexMeasureNs2026.matrixCoeffDef_6]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [ConvexMeasureNs2026.matrixCoeffDef_6, hj0]
  · simp

theorem coeff_sum_ne_zero_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) : (sumProdDef_20 E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, sumProdDef_20, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using artin_galois_ne_zero_lem_308 E h₀ v)

theorem matrix_linear_mem_of_sum_lem_2 (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : IsCoeffNatDegLtPred e (sumProdDef_20 E s ^ 2) y ∈ (polyDef_126 E s n e).1 := by
  rw [matrix_linear_iff_lem_646]
  intro w
  have core_arithmetic_eq_lem_3242 : (1 : L[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := core_arithmetic_mem_lem_208 E w (artin_galois_mem_lem_1088 E hW n w hy)
  have h1 := sum_prod_mem_of_nat_deg_lem E w core_arithmetic_eq_lem_3242 h0 (Finset.univ.erase w) (fun u => coreArithmeticDef_1212 E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (nat_deg_sum_prod_le_lem_4 _ _ _).trans_lt (by omega)
  have h2 := core_arithmetic_mem_of_nat_deg_lem_4 E w hdP h1 (s w * 2)
  have h_poly_hyp_102 : (IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := nat_deg_sum_prod_le_lem_6 (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := core_arithmetic_mem_of_nat_deg_lem_10 E w h_poly_hyp_102 h2 ((0 : L), (1 : L)) (e - 1 - 2 * ∑ v, s v)
  have hQ : IsNatDegLePred6 ((0 : L), (1 : L)) ^ (e - 1 - 2 * ∑ v, s v) * (IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      sumProdDef_20 E s ^ 2 := by
    have e1 : IsNatDegLePred6 ((0 : L), (1 : L)) = 1 := by simp [IsNatDegLePred6]
    rw [e1, one_pow, one_mul, hP, mul_one, sum_prod_eq_lem_144,
      ← Finset.mul_prod_erase Finset.univ (fun u => IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (core_arithmetic_iff_lem_498 E w (by omega)).1 h3

theorem matrix_linear_le_of_sum_lem_10 (h₀ : E.MatrixLinearNs2764 (0, 1)) (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) e) (polyDef_126 E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (sumProdDef_20 E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (coeff_sum_ne_zero_lem E h₀) (coeff_sum_ne_zero_lem E h₀)
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨((sumProdDef_20 E s ^ 2).coeff 0)⁻¹ • IsCoeffNatDegLtPred e (sumProdDef_20 E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (matrix_linear_mem_of_sum_lem_2 E hW n he hy'), ?_⟩
  rw [map_smul, matrix_linear_eq_lem_2468 he0]
  funext u
  simp [IsCoeffNatDegLtPred, smul_smul, inv_mul_cancel₀ hc]

end Values

end AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
