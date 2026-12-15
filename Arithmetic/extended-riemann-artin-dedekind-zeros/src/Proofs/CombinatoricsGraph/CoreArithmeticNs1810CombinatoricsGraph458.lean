module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2144AbelianHeightsEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2144CoeffPoly2
public import Proofs.CoreArithmetic.CoreArithmeticNs2144NatDegEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeCoprime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic2710
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic298
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

open ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144

variable {k : ℕ}

def combinatoricsGraphDef_458 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (matrixDef_712 R).trans Fin.revPerm

theorem combinatorics_graph_eq_lem_236 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((combinatoricsGraphDef_458 R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (matrixDef_712 R p : ℕ) := by
  simp [combinatoricsGraphDef_458, Fin.val_rev]
  omega

theorem combinatorics_graph_eq_lem_6068 {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : arithmeticAction W (matrixDef_274 ℚ e) x j = x (e.symm j) := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm j)]
  · simp [matrixDef_274]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [matrixDef_274, this]
  · simp

theorem combinatorics_graph_eq_lem_4190 {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    arithmeticAction W (matrixDef_770 ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single (Fin.last d)]
  · simp [matrixDef_770]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [matrixDef_770]
    left
    omega
  · simp

theorem combinatorics_graph_eq_zero_lem_6 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (matrixDef_712 R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : arithmeticAction W (matrixMatrixDef_262 ℚ (matrixDef_336 node R)) x m = 0 := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (matrixDef_712 R p : ℕ) m with h | h
  · simp [matrixMatrixDef_262, core_arithmetic_eq_zero_lem_234 node h]
  · simp [hx p (by omega)]

theorem combinatorics_graph_eq_lem_1242 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (matrixDef_712 R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (matrixDef_336 node R)) x ⟨d, hd⟩ = x ((matrixDef_712 R).symm ⟨d, hd⟩) := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single ((matrixDef_712 R).symm ⟨d, hd⟩)]
  · have h1 := matrix_coeff_nat_deg_exists_lem node ((matrixDef_712 R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [matrixMatrixDef_262, h1]
  · intro p _ hp
    have coeff_ne_zero_of_val_lem : (matrixDef_712 R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · simp [matrixMatrixDef_262, core_arithmetic_eq_zero_lem_234 node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem combinatorics_graph_eq_lem_2684 {A : MatrixLinearNs110} (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (hg : ∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    AnalyticZeroFree.convexMeasureDef_810 n (MatrixLinearNs110.combinatoricsGraphDef_24 (combinatoricsGraphDef_458 R) (pull node R (coreArithmeticDef_778 E.z R))) =
      (E.polynomialRingsDef_1168 (2 * R * k - 1 - n + 1)).map (matrixDef_770 ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have h_le_hyp_7720 : d < 2 * R * k := by omega
  have hP := core_arithmetic_eq_lem_9688 E node hg hR
  have hsymm : (combinatoricsGraphDef_458 R).symm ⟨n, hn⟩ = (matrixDef_712 R).symm ⟨d, h_le_hyp_7720⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [combinatorics_graph_eq_lem_236, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [AnalyticZeroFree.core_arithmetic_iff_lem_968 hn, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨g, h_le_hyp_13138, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 h_le_hyp_13138
    have hxv : ∀ p, d < (matrixDef_712 R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (combinatoricsGraphDef_458 R p) (by rw [combinatorics_graph_eq_lem_236]; omega)
      rwa [combinatorics_graph_eq_lem_6068, Equiv.symm_apply_apply] at h
    rw [hP, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem] at hx
    refine ⟨fun m => arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_336 node R)) x (Fin.castLE h_le_hyp_7720 m),
      (combinatorics_graph_iff_lem_330 E node hg hR h_le_hyp_7720 _ (combinatorics_graph_eq_zero_lem_6 node x hxv)).1 hx, ?_⟩
    funext u
    rw [combinatorics_graph_eq_lem_4190, ← hc, combinatorics_graph_eq_lem_6068, hsymm, ← combinatorics_graph_eq_lem_1242 node x hxv h_le_hyp_7720]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have matrix_linear_mem_lem_1702 : (fun m : Fin (d + 1) => y (Fin.castLE h_le_hyp_7720 m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.polynomialRingsDef_1168 (2 * R * k)).1 := (combinatorics_graph_iff_lem_330 E node hg hR h_le_hyp_7720 y hyv).2 (matrix_linear_mem_lem_1702 ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := core_arithmetic_eq_zero_lem_110 node y d hyv
    refine ⟨arithmeticAction A.M.W (matrixDef_274 ℚ (combinatoricsGraphDef_458 R)) x,
      CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, by rw [hP, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [combinatorics_graph_eq_lem_6068]
      refine hxv _ ?_
      have h := combinatorics_graph_eq_lem_236 (R := R) ((combinatoricsGraphDef_458 R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [combinatorics_graph_eq_lem_6068, hsymm, ← combinatorics_graph_eq_lem_1242 node x hxv h_le_hyp_7720, hxB, ← hc, combinatorics_graph_eq_lem_4190]
      simp [y]
      rfl

theorem log_inj_le_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.convex_measure_eq_lem_120 (1, 0)) ≤ -d.deg (pull node R (coreArithmeticDef_778 E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have h_eq_hyp_998 : A.ConvexMeasureNs104 (pull node R (coreArithmeticDef_778 E.z R)) :=
    MatrixLinearNs110.matrix_eq_lem_860 _ (MatrixLinearNs110.convex_measure_prop_lem_1702 fun v => MatrixLinearNs110.matrix_linear_prop_lem_1896 fun m => (E.fin v).2 _)
  have h_eq_hyp_838 : A.ConvexMeasureNs104 (MatrixLinearNs110.combinatoricsGraphDef_24 (combinatoricsGraphDef_458 R) (pull node R (coreArithmeticDef_778 E.z R))) := MatrixLinearNs110.matrix_eq_lem_2464 _ h_eq_hyp_998
  have h_eq_hyp_4292 := AnalyticZeroFree.log_sum_le_lem_102 d h_eq_hyp_838
  rw [d.reindex _ _ h_eq_hyp_998] at h_eq_hyp_4292
  have zmodZmodDef_144 : E.MatrixLinearNs2764 ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, hg v, convexMeasureDef_306, matrixMatrixDef_262]
  have h_step_hyp_16456 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (AnalyticZeroFree.convexMeasureDef_810 n (MatrixLinearNs110.combinatoricsGraphDef_24 (combinatoricsGraphDef_458 R) (pull node R (coreArithmeticDef_778 E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.convex_measure_eq_lem_120 ((1 : ℚ), 0)).step ((E.PolynomialRingsNs1248 : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.convex_measure_eq_lem_120 ((1 : ℚ), 0)).step ((E.PolynomialRingsNs1248 : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [combinatorics_graph_eq_lem_2684 E node hg hR hn, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 zmodZmodDef_144]
  have h_eq_hyp_1778 : 2 * E.PolynomialRingsNs1248 = 2 * R * k := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : primeDef ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [primeDef]
  have hD := AnalyticZeroFree.ConvexMeasureNs806.sum_mem_of_coprime_lem_2 d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ zmodZmodDef_144)
  rw [hq, Finset.sum_neg_distrib, h_eq_hyp_1778] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have diff_on_diff_exists_lem_8 : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast deriv_coeff_nat_deg_le_lem_6)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have h_le_hyp_11796 : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at diff_on_diff_exists_lem_8
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [h_le_hyp_11796]; ring
  linarith

theorem sum_mem_lem_676 (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem sum_eq_lem_144 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (coreArithmeticDef_778 E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.ConvexMeasureNs104 ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [coreArithmeticDef_778, d.sum_eq_lem_538 (fun v => MatrixLinearNs110.matrix_linear_prop_lem_1896 (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R := hR v ▸ E.int v
  rw [d.sum_eq_lem_778 (hw v), AnalyticZeroFree.sum_mem_lem_128 d (E.fin v) hint, neg_neg]
  exact sum_mem_lem_676 (fun a => d.deg ((E.z v).step a)) R

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
