module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 MeasureTheory

theorem ConvexMeasureNs898.sum_mem_lem_1168 (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem combinatorics_graph_eq_lem_4562 : F.E.PolynomialRingsNs1248 = k * F.MatrixLinearNs1918 := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.witt_subspace_eq_lem_1032]

theorem convex_measure_eq_lem_5938 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) (a : ℝ) :
    ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step a =
      (F.E.polynomialRingsDef_1168 ((2 * (F.E.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat)).map (matrixDef_770 p _) := by
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, F.E.toData2.matrix_linear_eq_lem_7882 hp]
  have h : F.E.toData2.IsArtinGaloisLtPred2 (a - (F.E.PolynomialRingsNs1248 : ℝ)) = (2 * (F.E.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem convex_measure_eq_lem_6778 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step a = ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step b := by
  rw [F.convex_measure_eq_lem_5938 hp, F.convex_measure_eq_lem_5938 hp, h]

theorem convex_measure_eq_lem_2824 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.convex_measure_eq_lem_5938 hp, F.E.toData2.sum_eq_lem_690 hp (by omega)]

theorem convex_measure_eq_zero_lem_498 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) {a : ℝ} (ha : 2 * (F.E.PolynomialRingsNs1248 : ℝ) < a) :
    val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step a) = 0 := by
  have hc : 2 * (F.E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.convex_measure_eq_lem_5938 hp, ConvexMeasureNs826.convex_measure_eq_lem_1920, F.E.toData2.witt_subspace_eq_lem_1346 hp, h0]
  simp [ConvexMeasureNs2026.Data2.rho]

theorem convex_measure_eq_lem_6042 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) {n : ℕ} (hn : n < 2 * F.E.PolynomialRingsNs1248) :
    val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step ((n : ℝ) + 1)) = F.E.rho (2 * F.E.PolynomialRingsNs1248 - n) := by
  rw [F.convex_measure_eq_lem_5938 hp, ConvexMeasureNs826.convex_measure_eq_lem_1920, F.E.toData2.witt_subspace_eq_lem_1346 hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem convex_measure_le_lem_266 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) (e : ℕ) : 0 ≤ F.E.rho e := by
  rw [← F.E.toData2.witt_subspace_eq_lem_1346 hp e, ← ConvexMeasureNs826.convex_measure_eq_lem_1920]
  exact FilteredRingGrading.convex_measure_le_lem_4022 _

theorem sum_le_lem_790 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) (e : ℕ) : F.E.rho e ≤ 1 := by
  rw [← F.E.toData2.witt_subspace_eq_lem_1346 hp e, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← A.mass, ← ConvexMeasureNs826.sum_mem_lem_2074]
  exact FilteredRingGrading.convex_measure_le_lem_156 _

theorem convex_measure_prop_of_sum_lem_50 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) :
    norm_integral_eq_of_measurable_lem ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ^ 2 =
      ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (2 * (n : ℝ) + 1) * F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) := by
  have hN : k * (2 * F.MatrixLinearNs1918) = 2 * F.E.PolynomialRingsNs1248 := by rw [F.combinatorics_graph_eq_lem_4562]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_2072 (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.PolynomialRingsNs1248 + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h_step_hyp_28838 : ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).schemes_curves_eq_lem_2 = μ := by
    refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
    have h_abs_hyp_36 : ∀ j ∈ Finset.range (2 * F.E.PolynomialRingsNs1248 + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (max a (j : ℝ))) -
            val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases polynomial_rings_lt_lem_106 : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right polynomial_rings_lt_lem_106, F.convex_measure_eq_lem_6778 hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at polynomial_rings_lt_lem_106
          rw [max_eq_left polynomial_rings_lt_lem_106.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.PolynomialRingsNs1248 + 1),
        0 ≤ val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (max a (j : ℝ))) -
          val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_2072 (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl h_abs_hyp_36,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_finrank_sum_mem_hyp := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248).step (max a (j : ℝ)))) (2 * F.E.PolynomialRingsNs1248 + 1)
    rw [h_finrank_sum_mem_hyp, F.convex_measure_eq_zero_lem_498 hp (a := max a ((2 * F.E.PolynomialRingsNs1248 + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.convex_measure_eq_lem_2824 hp le_rfl, F.convex_measure_eq_lem_2824 hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [FilteredRingGrading.integral_eq_lem_364, h_step_hyp_28838, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [ConvexMeasureNs898.sum_mem_lem_1168 V (2 * F.E.PolynomialRingsNs1248)]
  have hV0 : V (2 * F.E.PolynomialRingsNs1248 + 1) = 0 := by
    rw [hV]
    exact F.convex_measure_eq_zero_lem_498 hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.convex_measure_eq_lem_6042 hp hn]

theorem convex_measure_le_of_sum_lem_22 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) :
    ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) ≤
      norm_integral_eq_of_measurable_lem ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ^ 2 / (2 * k) := by
  rw [F.convex_measure_prop_of_sum_lem_50 hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.convex_measure_le_lem_266 hp (k * (2 * F.MatrixLinearNs1918) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ h_le_hyp_14672 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) / (2 * k) := by ring

theorem convex_measure_prop_of_sum_lem_38 {p : ℚ × ℚ} (hp : F.E.MatrixLinearNs2764 p) :
    norm_integral_eq_of_measurable_lem ((F.E.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ^ 2 / (2 * k) - 2 * k * (2 * F.MatrixLinearNs1918 : ℕ) ≤
      ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), ((n : ℝ) / k - 1) * F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.convex_measure_prop_of_sum_lem_50 hp]
  have hS : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) ≤ (k : ℝ) * (2 * F.MatrixLinearNs1918) := by
    calc ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)
        ≤ ∑ _n : Fin (k * (2 * F.MatrixLinearNs1918)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.sum_le_lem_790 hp _
      _ = (k : ℝ) * (2 * F.MatrixLinearNs1918) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) :=
    Finset.sum_nonneg fun n _ => F.convex_measure_le_lem_266 hp _
  have heq : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), ((n : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) =
      (∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (2 * (n : ℝ) + 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have h_le_hyp_2840 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) :=
    mul_le_mul_of_nonneg_right h_le_hyp_2840 hS0
  have h_step_hyp_14068 : (0 : ℝ) ≤ (k : ℝ) * (2 * F.MatrixLinearNs1918) := by positivity
  push_cast
  nlinarith

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810

