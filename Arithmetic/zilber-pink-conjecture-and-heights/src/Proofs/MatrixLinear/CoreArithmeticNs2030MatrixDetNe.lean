module

public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixInjSum
public import Proofs.MatrixLinear.AnalyticZeroFreeElementsMatrixEq1254
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixExistsInjPart2
public import Proofs.MatrixLinear.ConvexMeasureNs262BlocksMatrixLe220Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCalculusCoreArithmeticIff

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2030
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

variable {A : MatrixLinearNs110} {k : ℕ}

theorem matrix_det_ne_zero_lem_56 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.ConvexMeasureNs104 (polyDef_126 E s n e) :=
  MatrixLinearNs110.matrix_linear_eq_lem_3860 fun v => MatrixLinearNs110.matrix_eq_lem_2464 _ (MatrixLinearNs110.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem matrix_linear_eq_of_matrix_det_lem_76 (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_736 g e * ConvexMeasureNs2026.matrixDef_736 g⁻¹ e = 1 := by
  rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]

theorem matrix_linear_le_lem_1864 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : CoreArithmeticNs170.Sub.pow (Fin e) U ≤ artinGaloisDef_416 E v a e := by
  rw [← CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 (matrix_linear_eq_of_matrix_det_lem_76 (E.g v) (E.det v) e) U]
  refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
  rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
  exact ConvexMeasureNs2026.convex_measure_le_lem_480 hU

theorem matrix_eq_lem_750 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    matrixMatrixDef_262 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem convex_measure_eq_zero_lem_708 (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.submoduleZmodDef_2 ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.submoduleZmodDef_2 ⟨0, hk⟩ i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem sum_le_lem_1138 (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : CoreArithmeticNs3414 E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem sum_le_lem_400 (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : CoreArithmeticNs3414 E s W) (n : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1))
        (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
  have core_arithmetic_exists_lem_630 : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [MatrixLinearNs110.matrix_linear_prop_lem_1388, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs2026.sum_eq_lem_2432]
  have h1 := sum_le_lem_1468 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_exists_lem_630 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) = (∑ v, s v : ℕ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem log_sum_le_lem_154 (d : ConvexMeasureNs62 A) (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) (n : ℤ) :
    d.deg (polyDef_126 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (polyDef_126 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have h_le_hyp_14300 := sum_le_lem_1138 hk E hW
  have h_le_hyp_1782 := convex_measure_eq_zero_lem_708 hk E
  obtain ⟨MatrixLinearNs556, hinj, hN, h_measurable_hyp_90⟩ := matrix_inj_sum_eq_lem_2 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with IsConvexMeasureExistsPred82
  have h_eq_hyp_1896 : ∀ p : (Σ v, Fin (s v)), A.ConvexMeasureNs104 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have h_eq_hyp_4264 : A.ConvexMeasureNs104 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z) :=
    MatrixLinearNs110.convex_measure_eq_lem_7706 (matrix_det_ne_zero_lem_56 E s n _) (MatrixLinearNs110.matrix_linear_prop_lem_1896 h_eq_hyp_1896)
  have h_step_hyp_18994 : A.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
    exact MatrixLinearNs110.matrix_linear_prop_lem_1896 fun _ => hW.word _
  have hle : CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128]
    refine CoreArithmeticNs170.Sub.matrix_linear_le_lem_498 (le_iInf fun v => matrix_linear_le_lem_1864 E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
      refine ConvexMeasureNs2026.convex_measure_le_lem_480 fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ MatrixLinearNs556) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := log_card_le_of_matrix_inj_lem d h_eq_hyp_4264 h_step_hyp_18994 hle MatrixLinearNs556 hinj hN1 hN'
  rw [h_measurable_hyp_90] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have h_step_hyp_37250 : ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.IsAbsExistsPred156 MatrixLinearNs556 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := matrix_exists_of_inj_lem hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine ConvexMeasureNs262.matrix_linear_prop_of_matrix_lem_90 (s := ((q : ℚ)⁻¹) • matrixMatrixDef_262 ℚ s') ?_ _
    rw [Matrix.smul_mul, ← CoreArithmeticNs3282.matrix_eq_lem_312, hs', matrix_eq_lem_750, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have h_step_hyp_6472 : MatrixLinearNs110.IsAbsExistsPred156 MatrixLinearNs556 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 _ _) ?_
    rw [h_step_hyp_37250, ConvexMeasureNs826.card_eq_lem_550, ConvexMeasureNs826.card_eq_lem_550, hcard, Fintype.card_fin]
  have h_finrank_le_hyp_42 : d.deg (MatrixLinearNs110.IsAbsExistsPred156 MatrixLinearNs556 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [h_step_hyp_6472, ← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576, ← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576,
      d.sum_eq_lem_778 fun _ => hW.word _, d.sum_eq_lem_778 fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have h_step_hyp_30128 : d.deg (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (polyDef_126 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.convex_measure_eq_lem_4092 _ _ (matrix_det_ne_zero_lem_56 E s n _) (MatrixLinearNs110.matrix_linear_prop_lem_1896 h_eq_hyp_1896), d.sum_eq_lem_778 h_eq_hyp_1896]
  have h_le_hyp_10438 : ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := sum_le_lem_400 hk E hW n
  have h_step_hyp_41742 : ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) := by
    rw [ConvexMeasureNs826.card_eq_lem_550, hcard]
  have h_log_le_hyp_632 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast h_le_hyp_1782); linarith)
  have hΔ : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) :=
    sub_nonneg.2 (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hW.anti (by omega)))
  have ideal_iff_lem_88 : 3 * coreArithmeticDef_2634 (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : coreArithmeticDef_2634 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ coreArithmeticDef_2634 (12 * ∑ v, s v) :=
      mono_abs_le_lem_30 (by omega)
    have h2 : coreArithmeticDef_2634 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold coreArithmeticDef_2634
      push_cast
      ring_nf
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : (ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z) -
      ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) := by
    rw [h_log_le_hyp_632, h_step_hyp_41742]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast h_le_hyp_14300
    have hl : ConvexMeasureNs826.matrixLinearDef_900 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast h_le_hyp_14300
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg h_log_le_hyp_998 hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg h_log_le_hyp_998 hΔ]
  rw [h_finrank_le_hyp_42, h_step_hyp_30128] at hrel
  have hP := mvpoly_poly_tot_deg_le_lem_206
  have hM := ideal_iff_lem_88
  linarith

end AnalyticZeroFree.CoreArithmeticNs2030
