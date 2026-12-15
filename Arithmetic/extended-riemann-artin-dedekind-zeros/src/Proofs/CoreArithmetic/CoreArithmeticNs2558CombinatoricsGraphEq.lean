module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810CardSumLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeCoprime
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic2710
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem combinatorics_graph_eq_lem_4562 : F.E.PolynomialRingsNs1248 = k * F.MatrixLinearNs1918 := by
  show ∑ v, F.E.R v = k * F.MatrixLinearNs1918
  simp [F.witt_subspace_eq_lem_1032]

theorem core_arithmetic_eq_lem_14696 (a : ℕ) (w v : Fin k) : F.E.u v (F.IsConvexMeasureExistsPred2 a w) = F.u a w v := by
  have h : F.E.submoduleZmodDef_2 v 0 0 = 1 ∧ F.E.submoduleZmodDef_2 v 0 1 = -F.node v := by
    rw [F.prop_fld_1092 v]; simp [convexMeasureDef_306]
  simp only [MatrixLinearNs110.WittSubspaceNs624.u, h.1, h.2, WittSubspaceNs1028.IsConvexMeasureExistsPred2, WittSubspaceNs1028.u]
  ring

theorem coprime_ne_zero_lem_12 (a : ℕ) (w : Fin k) : IsCoprime (F.IsConvexMeasureExistsPred2 a w).1 (F.IsConvexMeasureExistsPred2 a w).2 :=
  ⟨1, -F.node w, by simp only [WittSubspaceNs1028.IsConvexMeasureExistsPred2]; ring⟩

theorem matrix_linear_prop_lem_1208 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.MatrixLinearNs2764 (primeDef (F.IsConvexMeasureExistsPred2 a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [primeDef, WittSubspaceNs1028.IsConvexMeasureExistsPred2] at h2
    omega
  · have e : F.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (primeDef (F.IsConvexMeasureExistsPred2 a w)) = ((F.E.u v (F.IsConvexMeasureExistsPred2 a w) : ℤ) : ℚ) := by
      simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, F.E.cast v, MatrixLinearNs110.WittSubspaceNs624.u, primeDef, matrixMatrixDef_262, Matrix.map_apply]
      push_cast
      ring
    rw [e, core_arithmetic_eq_lem_14696]
    exact_mod_cast hu w v

theorem convex_measure_le_lem_266 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) (e : ℕ) : 0 ≤ F.E.rho e := by
  rw [← F.E.toData2.witt_subspace_eq_lem_1346 hp e]
  exact ConvexMeasureNs826.matrix_le_lem_220 _

theorem log_abs_sum_mem_lem_4 (w : Fin k) :
    F.MatrixLinearNs596 w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.matrix_linear_eq_lem_10600 w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [WittSubspaceNs1028.matrix_linear_eq_lem_10600, WittSubspaceNs1028.polyProdDef_6, Polynomial.eval_prod]
  rw [WittSubspaceNs1028.MatrixLinearNs596, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v core_arithmetic_eq_lem_15176
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem log_le_lem_232 (w : Fin k) : 0 ≤ F.MatrixLinearNs596 w := by
  rw [log_abs_sum_mem_lem_4]
  refine Finset.sum_nonneg fun v core_arithmetic_eq_lem_15176 => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem exp_le_lem_62 {H : ℕ} (hH : 1 ≤ H) (coreArithmeticDef_2740 : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.MatrixLinearNs596 w ≤ k * Real.log (2 * H) := by
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [log_abs_sum_mem_lem_4]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
        have coeff_ne_zero_of_val_lem : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [coreArithmeticDef_2740 w, coreArithmeticDef_2740 v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem sum_eq_lem_1314 (d : ConvexMeasureNs62 A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.ConvexMeasureNs104 (matrixDef_52 (F.E.z v) F.MatrixLinearNs1918) := fun v => MatrixLinearNs110.matrix_linear_prop_lem_1896 fun i => (F.E.fin v).2 _
  rw [WittSubspaceNs1028.S, d.sum_eq_lem_538 hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : ConvexMeasureNs2026.ConvexMeasureNs836 (F.E.z v) F.MatrixLinearNs1918 := F.witt_subspace_eq_lem_1032 v ▸ F.E.int v
  rw [AnalyticZeroFree.sum_mem_lem_128 d (F.E.fin v) hR, neg_neg, matrixDef_52, d.sum_eq_lem_778 fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.MatrixLinearNs1918 : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.MatrixLinearNs1918 : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem core_arithmetic_prop_of_sum_lem_60 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) = ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))).step ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ))) := by
  rw [AnalyticZeroFree.ConvexMeasureNs806.sum_mem_of_coprime_lem_2 d F.E (coprime_ne_zero_lem_12 F a w) (matrix_linear_prop_lem_1208 F ha hu w)]
  have h2 : 2 * F.E.PolynomialRingsNs1248 = k * (2 * F.MatrixLinearNs1918) := by rw [combinatorics_graph_eq_lem_4562]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))).step
      ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.MatrixLinearNs1918)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))).step
      ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.MatrixLinearNs1918))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.MatrixLinearNs1918) - (k * (2 * F.MatrixLinearNs1918) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sum_eq_lem_854 (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.coreArithmeticDef_12 c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.coreArithmeticDef_12 c n) (fun c => f (F.coreArithmeticDef_12 c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.card_eq_lem_44, one_smul]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558
