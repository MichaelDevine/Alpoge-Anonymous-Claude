import Proofs.CombinatoricsGraph.GCombinatoricsGraphEq
import Proofs.ComplexAnalytic.CoreArithmeticNs4000ComplexAnalytic116
import Proofs.MatrixLinear.MatrixLinearNs2372AbsLeMatrix
import Proofs.ArtinGalois.CurveReductionValIff282
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2

set_option autoImplicit false

noncomputable section
namespace CoreArithmeticNs1418.G
open MatrixLinearNs2372 MatrixLinearNs2372.N Matrix

theorem abs_le_lem_1170 (k x : ℕ) : absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ absDef_436 k x = z at h1 ⊢
    omega

theorem abs_le_lem_1644 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, core_arithmetic_eq_lem_20330]
    refine (abs_le_lem_1170 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem polynomial_rings_le_lem_1938 (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem polynomial_rings_prop_lem_1122 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (val_fld_6094 : MatrixLinearNs1428.IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : MatrixLinearNs1428.PolynomialRingsNs1402) (conn : MatrixLinearNs1428.IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : MatrixLinearNs1428.IsMatrixLinearEventuallyPred34)
    (p1 : CurveReduction.PolynomialRingsNs244) : IsAbelianHeightsLtPred4 := by
  intro g M hM hd
  obtain ⟨h_step_hyp_26672, hbase, hconj, log_height_finrank_log_le_lem_8, hrel⟩ := submodule_mem_lem_6
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, ContainsSpecialLinear R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (abs_le_lem_1644 (polynomial_rings_le_lem_1938 g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have val_iff_lem_160 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have h_le_hyp_9894 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : ContainsSpecialLinear M := (hR.E 4).mono h_le_hyp_9894
  have polynomialRingsDef_390 : g ≤ M := (core_arithmetic_le_lem_5026 4 hg).trans h_le_hyp_9894
  have abelianHeightsDef_526 := abelian_heights_lt_lem_88 g
  have r1 := abs_le_lem_1282 hR hg
  have h_le_hyp_3450 : zmodZmodDef g ≤ M := le_trans (by omega) ((up r1).trans h_le_hyp_9894)
  have h_le_hyp_2858 : ∀ n, n ≤ E 1 R → abelianHeightsDef_42 g n * abelianHeightsDef_840 g ∣ M := fun n hn => val_iff_lem_160 _ (Nat.mul_pos (abelian_heights_lt_lem_134 g n) (abelian_heights_lt_lem_144 g))
    (up (j := 2) (abs_le_lem_1444 1 1 R ▸ abs_le_lem_1448 (hR.E 1) (core_arithmetic_le_lem_5026 1 hg) (by omega) hn))
  obtain ⟨core_arithmetic_le_lem_3474, mvpoly_poly_eq_lem_1986, supp_coeff_eq_lem_16⟩ := hbase g (zmodZmodDef g) M abelianHeightsDef_526 hM ((dvd_mul_right _ _).trans (h_le_hyp_2858 _ (by omega)))
  obtain ⟨-, h_eq_hyp_6982, -⟩ := hbase g (8 * zmodZmodDef g) M (by omega) hM ((dvd_mul_right _ _).trans (h_le_hyp_2858 _ r1))
  have c0 : (0 : ℝ) < 1 / zmodZmodDef g := by positivity
  rw [show (1 : ℝ) / ((8 * zmodZmodDef g : ℕ) : ℝ) = 1 / zmodZmodDef g / 8 by push_cast; ring] at h_eq_hyp_6982
  have hL : ConvexMeasureCellNs8 g M (IsCoreArithmeticIffPred24 g M) := ⟨hM, core_arithmetic_le_lem_3474, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_step_hyp_26672 g).1 τ hτ).imp fun γ h => (h_step_hyp_26672 g).2 _ h, matrix_linear_le_lem_1694 g _ c0, h_eq_hyp_6982⟩
  have s1 := (log_height_finrank_log_le_lem_8 g).2 M hM (val_iff_lem_160 _ (log_height_finrank_log_le_lem_8 g).1 (combinatorics_graph_le_lem_2740 combinatorics_graph_eq_lem_3160 hR hg (combinatorics_graph_le_lem_30 hR)))
  have s2 := combinatorics_graph_le_lem_2542 combinatorics_graph_eq_lem_3160 bM polynomialRingsDef_390 le_rfl (combinatorics_graph_le_lem_30 bM)
  have witt_subspace_eq_lem_336 := (hrel g).2 M hM (val_iff_lem_160 _ (hrel g).1 (up (abs_le_lem_1306 hR hg)))
  have core_arithmetic_exists_lem_182 : rel g M ≤ E 20 M := up (combinatorics_graph_le_lem_2180 bM polynomialRingsDef_390 le_rfl)
  have e1 : matrix_linear_exists_lem_22 g (zmodZmodDef g) ≤ E 20 M := up (abs_le_lem_1976 bM polynomialRingsDef_390 h_le_hyp_3450)
  have witt_subspace_eq_lem_2272 : IsSumLtPred16 MatrixLinearNs1754.size g M ≤ E 20 M := up s2.1
  have witt_subspace_eq_lem_3180 : sumDef_424 MatrixLinearNs1754.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := core_arithmetic_le_lem_4468 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (abs_le_lem_1646 bM polynomialRingsDef_390 le_rfl).2
  generalize E 20 M = b at core_arithmetic_exists_lem_182 e1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 h1 h2 ⊢
  generalize IsSumLtPred16 MatrixLinearNs1754.size g M = A at s1 witt_subspace_eq_lem_2272
  generalize sumDef_424 MatrixLinearNs1754.size g = B at s1 witt_subspace_eq_lem_3180
  have e0 : (0 : ℝ) < matrix_linear_exists_lem_22 g (zmodZmodDef g) := Nat.cast_pos.2 (by unfold matrix_linear_exists_lem_22; positivity)
  have e2 : (matrix_linear_exists_lem_22 g (zmodZmodDef g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have matrix_linear_eq_lem_9940 : 1 / (b : ℝ) ≤ 1 / matrix_linear_exists_lem_22 g (zmodZmodDef g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (abs_le_lem_1646 hR hg hg).1).trans h_le_hyp_9894, ⟨h1, h2⟩, val_iff_lem_160 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    CoreArithmeticNs4000.complex_analytic_prop_lem_116 l1 sqrtNormIntegralDef (fun L h h' => ?_) (hconj g) hM (h_le_hyp_2858 1 (by omega)), MatrixLinearNs1428.complex_analytic_prop_lem_106 core_arithmetic_eq_lem_9840 val_fld_6094 matrix_linear_le_lem_2088 conn core_arithmetic_eq_lem_15440 hL,
    ⟨(h_step_hyp_26672 g).1, (h_step_hyp_26672 g).2, h_le_hyp_3450.trans h1⟩, mvpoly_poly_eq_lem_1986, fun τ hτ => ?_, fun τ k _ c₀ y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at linear_recurrence_eq_lem_500
    exact ⟨linear_recurrence_eq_lem_486, _, linear_recurrence_eq_lem_500⟩
  · obtain ⟨⟨i, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := supp_coeff_eq_lem_16 τ hτ
    refine ⟨⟨i, matrix_linear_eq_lem_9940.trans linear_recurrence_eq_lem_486⟩, fun i => (linear_recurrence_eq_lem_500 i).trans e2, fun T hT => (linear_recurrence_eq_lem_320 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 witt_subspace_eq_lem_2272)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) witt_subspace_eq_lem_3180) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, mvpolyPolyIdealDef_138, coreArithmeticDef_584⟩ := witt_subspace_eq_lem_336.1 c
    exact ⟨P, p0, mvpolyPolyIdealDef_138.mono core_arithmetic_exists_lem_182 (pow_le_pow_right₀ one_le_two core_arithmetic_exists_lem_182), fun τ hτ s => coreArithmeticDef_584 s τ hτ⟩
  · obtain ⟨P, p0, mvpolyPolyIdealDef_138, coreArithmeticDef_584⟩ := witt_subspace_eq_lem_336.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ mvpolyPolyIdealDef_138).1.trans core_arithmetic_exists_lem_182), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, tac_step_4, ← det_transpose]
      exact coreArithmeticDef_584 s τ hτ

end CoreArithmeticNs1418.G
