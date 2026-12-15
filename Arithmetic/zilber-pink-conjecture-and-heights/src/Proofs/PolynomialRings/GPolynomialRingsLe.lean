import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.PolynomialRings.GAbsLe1170
import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394
import Proofs.CombinatoricsGraph.AbelianHeightsNs132CombinatoricsGraph540

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.G
open MatrixLinearNs2372 MatrixLinearNs2372.N CoreArithmeticNs1418 CoreArithmeticNs1418.G Matrix

theorem polynomial_rings_le_lem_210 {k g M : ℕ} (h : ConvexMeasureSitesNs k g M) : ContainsSpecialLinear (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem polynomial_rings_prop_lem_922 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (val_fld_6094 : MatrixLinearNs1428.IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : MatrixLinearNs1428.PolynomialRingsNs1402) (conn : MatrixLinearNs1428.IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : MatrixLinearNs1428.IsMatrixLinearEventuallyPred34)
    (p1 : CurveReduction.PolynomialRingsNs244) {g M R : ℕ} (hM : 0 < M) (hR : ContainsSpecialLinear R) (hg : g ≤ R) (val_iff_lem_160 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (h_le_hyp_9894 : E 4 R ≤ M) : CoreArithmeticNs1418.CoreArithmeticNs3170 g M (E 20 M) := by
  obtain ⟨h_step_hyp_26672, hbase, hconj, log_height_finrank_log_le_lem_8, hrel⟩ := submodule_mem_lem_6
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

def IsPolynomialRingsEqPred708 : Prop := ∀ g M, ConvexMeasureSitesNs 5 g M → CoreArithmeticNs1418.CoreArithmeticNs3170 g M (E 20 M)

theorem polynomial_rings_prop_lem_552 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (val_fld_6094 : MatrixLinearNs1428.IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : MatrixLinearNs1428.PolynomialRingsNs1402) (conn : MatrixLinearNs1428.IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : MatrixLinearNs1428.IsMatrixLinearEventuallyPred34)
    (p1 : CurveReduction.PolynomialRingsNs244) {g M : ℕ} (h : ConvexMeasureSitesNs 4 g M) : CoreArithmeticNs1418.CoreArithmeticNs3170 g M (E 20 M) :=
  polynomial_rings_prop_lem_922 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 val_fld_6094 matrix_linear_le_lem_2088 conn core_arithmetic_eq_lem_15440 p1 h.1 (ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g) (Nat.le_add_right _ _) (fun _ => h.core_arithmetic_le_lem_20) h.le

theorem polynomial_rings_prop_lem_112 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (val_fld_6094 : MatrixLinearNs1428.IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : MatrixLinearNs1428.PolynomialRingsNs1402) (conn : MatrixLinearNs1428.IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : MatrixLinearNs1428.IsMatrixLinearEventuallyPred34)
    (p1 : CurveReduction.PolynomialRingsNs244) : IsPolynomialRingsEqPred708 := fun _ _ h => polynomial_rings_prop_lem_552 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 val_fld_6094 matrix_linear_le_lem_2088 conn core_arithmetic_eq_lem_15440 p1 (h.mono (by norm_num) le_rfl)

theorem polynomial_rings_eq_lem_206 {g M : ℕ} (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (z : Fin g → ℂ) :
    OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearSizeNs M τ c z = OptimalSubvarieties.B.witt_subspace_prop_lem_328 τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -OptimalSubvarieties.B.IsCoreArithmeticLePred4 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.IsCoreArithmeticLePred4]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = OptimalSubvarieties.B.coreArithmeticDef_42 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.coreArithmeticDef_42]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      OptimalSubvarieties.B.torusFourierDef n - OptimalSubvarieties.B.IsCoreArithmeticLePred4 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.IsCoreArithmeticLePred4, OptimalSubvarieties.B.torusFourierDef, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, OptimalSubvarieties.B.coreArithmeticDef_2226, neg_dotProduct]
  congr 1; ring

open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights MvPolynomial in
theorem mvpoly_poly_ne_zero_lem_246 {g M : ℕ} (hM : 0 < M) (hd : polynomialRingsDef_212 g ∣ M) (f : Option (MatrixLinearNs1428.complexAnalyticDef_106 g) → MatrixLinearNs1568 g M) (c : Fin (g + 2) → MatrixLinearNs1568 g M) :
    ∃ P : MvPolynomial (Option (MatrixLinearNs1428.complexAnalyticDef_106 g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ CurveReduction.MatrixLinearNs1270 P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ absDef_314 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (f i)) fun j => s' * OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearSizeNs M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, coreArithmeticDef_584⟩ := (CoreArithmeticNs58.core_arithmetic_prop_lem_3140 polynomial_rings_eq_lem_76 hM hd).2.2.2 (fun i => complex_analytic_eq_lem_4 (f i))
    fun j => complex_analytic_eq_lem_4 (c j)
  obtain ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, IsMatrixDetNeZeroPred8⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (n := 8 * M ^ 2) (by positivity) p0 (supp_coeff_le_of_mvpoly_poly_lem_108 pb)
    (fun o => (artinGaloisDef_26 (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, polynomial_rings_ne_zero_lem_82, inv_one]
  refine ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, fun τ hτ z s s' => IsMatrixDetNeZeroPred8 _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (coreArithmeticDef_584 ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := artin_galois_ne_zero_lem_426 (f i)
    simp only [Sum.elim_inl, core_arithmetic_eq_lem_6676]; field_simp
  · have := artin_galois_ne_zero_lem_426 (c j)
    simp only [Sum.elim_inr, polynomial_rings_eq_lem_206, OptimalSubvarieties.B.polynomial_rings_eq_lem_3656]; field_simp

theorem abs_le_lem_940 {R g D : ℕ} (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hD : D ≤ R) : AbelianHeightsNs132.combinatoricsGraphDef_540 g D ≤ E 1 R ∧ AbelianHeightsNs132.combinatoricsGraphDef_370 g D ≤ E 1 R := by
  unfold AbelianHeightsNs132.combinatoricsGraphDef_540 AbelianHeightsNs132.combinatoricsGraphDef_370
  refine ⟨matrix_linear_prop_of_surj_lem_4 hR ?_, matrix_linear_prop_of_surj_lem_4 hR ?_⟩
  all_goals repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem polynomial_rings_prop_lem_1222 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (val_fld_6094 : MatrixLinearNs1428.IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : MatrixLinearNs1428.PolynomialRingsNs1402) (conn : MatrixLinearNs1428.IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : MatrixLinearNs1428.IsMatrixLinearEventuallyPred34)
    (p1 : CurveReduction.PolynomialRingsNs244) (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) (norm_le_lem_740 : IsAbelianHeightsEqPred1150) (eqn : IsAbelianHeightsEqPred796) (ht : IsAbelianHeightsEqPred770) : IsWittSubspaceEqPred1046 := by
  intro g M h
  obtain ⟨hR, val_iff_lem_160, h_eq_hyp_192⟩ := polynomial_rings_le_lem_210 h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR val_iff_lem_160 h_eq_hyp_192 hg
  have tac_step_4 := polynomial_rings_prop_lem_922 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 val_fld_6094 matrix_linear_le_lem_2088 conn core_arithmetic_eq_lem_15440 p1 hM hR hg (fun a h0 l => val_iff_lem_160 a h0 (up l)) ((up le_rfl).trans h_eq_hyp_192)
  have bM : ContainsSpecialLinear M := (hR.E 6).mono h_eq_hyp_192
  have polynomialRingsDef_390 : g ≤ M := (core_arithmetic_le_lem_5026 6 hg).trans h_eq_hyp_192
  obtain ⟨e1, -⟩ := norm_le_lem_740 g M _ tac_step_4
  have lv : ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, hq g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have e2 := eqn g M _ tac_step_4 lv
  rw [abs_le_lem_1444] at e1 e2
  have idealNormIdealDiscrDef_2 : ∀ k, 50 ≤ k → PolynomialRingsNs1342 g M (E k M) := fun k hk =>
    ⟨tac_step_4.mono (core_arithmetic_le_lem_5820 (by omega) M), e1.mono (core_arithmetic_le_lem_5820 hk M), e2.mono (core_arithmetic_le_lem_5820 (by omega) M)⟩
  have h1 := ht g M _ lv (idealNormIdealDiscrDef_2 55 (by norm_num))
  rw [abs_le_lem_1444] at h1
  have r1 := abs_le_lem_1282 hR hg
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := abs_le_lem_940 (D := zmodZmodDef g) (hR.E 1) (core_arithmetic_le_lem_5026 1 hg) (by omega)
  rw [abs_le_lem_1444] at abelianHeightsDef_260 complexAnalyticDef_38
  have lw := AbelianHeightsNs132.combinatorics_graph_prop_lem_1142 (C := (E 95 M : ℕ)) (abelian_heights_lt_lem_88 g) ((up abelianHeightsDef_260).trans h_eq_hyp_192) (Nat.cast_le.2 (core_arithmetic_le_lem_5026 95 ((up complexAnalyticDef_38).trans h_eq_hyp_192)))
  have core_arithmetic_exists_lem_182 : rel g M ≤ E 95 M := up (combinatorics_graph_le_lem_2180 bM polynomialRingsDef_390 le_rfl)
  refine ⟨⟨idealNormIdealDiscrDef_2 95 (by norm_num), h1⟩, ⟨tac_step_4.polynomial_rings_prop_lem_952, ⟨one_div_pos.2 (Nat.cast_pos.2 (abelian_heights_lt_lem_88 g)), fun τ hτ =>
    (tac_step_4.red.1 τ hτ).imp fun γ h => tac_step_4.red.2.1 _ h⟩, tac_step_4.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (core_arithmetic_le_lem_4468 95 M)), lw⟩, tac_step_4.galois_mem_lem_4⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, mvpolyPolyIdealDef_138, coreArithmeticDef_584⟩ := mvpoly_poly_ne_zero_lem_246 hM (val_iff_lem_160 _ (polynomial_rings_eq_lem_6356 g).1 (up (abs_le_lem_1306 hR hg))) f c
  exact ⟨P, p0, mvpolyPolyIdealDef_138.mono core_arithmetic_exists_lem_182 (pow_le_pow_right₀ one_le_two core_arithmetic_exists_lem_182), coreArithmeticDef_584⟩

end ArtinGaloisNs298.G
