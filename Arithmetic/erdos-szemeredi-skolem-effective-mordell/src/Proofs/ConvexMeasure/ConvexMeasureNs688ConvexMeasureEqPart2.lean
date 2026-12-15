module
public import Proofs.ConvexMeasure.ConvexMeasureNs688ConvexMeasureEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {X Y : towerBound → ZMod (p ^ (m + 1))}
  (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y))
include hE

theorem convex_measure_eq_lem_6336 {x x' y y' : ConvexMeasureNs1340 W (m + 1)} (hx : ∀ E, MatrixLinearNs1134 E → x E = x' E) (hy : ∀ E, MatrixLinearNs1134 E → y E = y' E) :
    zmodZmodDef_26 x y X Y = zmodZmodDef_26 x' y' X Y ∧ zmodZmodDef_190 x y X Y = zmodZmodDef_190 x' y' X Y ∧ ∀ s, zmodZmodDef_252 x y X Y s = zmodZmodDef_252 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hE
  have hS := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [zmodZmodDef_26, zmodZmodDef_26, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [zmodZmodDef_190, zmodZmodDef_190, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [zmodZmodDef_252, zmodZmodDef_252, hx X hX, hx Y hY, hy Y hY, hx _ (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE _)).1]

variable [W.IsDense] (S : WittSubspaceNs1120 D) {η l : ℝ}

theorem zmod_le_lem_4 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) :
    submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y) = submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S (absDef_114 η l) X Y) ∧
      ∀ s : ZMod p, dist (convexMeasureDef_844 p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y) (linear_recurrence_le_lem p s)) (zmodDef_286 S (absDef_114 η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * absDef_16 η := by
  obtain ⟨L⟩ := tensor_liouville_exists_lem_56 (D := D) h
  have top : ∀ E, MatrixLinearNs1134 E → S.G (absDef_114 η l) (m + 1) (m + 1) E = ConvexMeasureNs1340.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.matrix_linear_eq_lem_7334 (measurable_subset_lem hI) _ le_rfl hE, S.convex_measure_le_lem_4182, S.link η l h hI L _ E hE]
  have low : ∀ E, MatrixLinearNs1134 E → S.G (absDef_114 η l) (m + 1) m E = ConvexMeasureNs1340.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.matrix_linear_eq_lem_7334 (measurable_subset_lem hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (inj_zmod_eq_lem_18 m.le_succ))))
  obtain ⟨eA, eB, coreArithmeticDef_2818⟩ := convex_measure_eq_lem_6336 hE top low
  simp only [zmodZmodDef_140, zmodZmodDef_114, zmodDef_286, eA, eB, coreArithmeticDef_2818]
  exact core_arithmetic_prop_of_zmod_lem_6 h L m hE

variable {ξ : CurveReduction p W.M} (s : ZMod p)

theorem convex_measure_le_lem_3532 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {t : ℝ} (ht : 0 < t) (core_arithmetic_eq_lem_1284 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * norm_integral_eq_of_measurable_lem ξ + 8) * t) * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) ≤
      tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (zmodDef_286 S (absDef_114 η l) X Y s) := by
  have fib := test.trans (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 _ _ (linear_recurrence_le_lem p s))
  rw [convex_measure_ne_lem_92 p _ _ (linear_recurrence_le_lem p s), convex_measure_eq_lem_6696] at fib
  have sum_ne_zero_of_abs_lem := (zmod_le_lem_4 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := convex_measure_le_lem_2004 h ht core_arithmetic_eq_lem_1284 hη
  have key := core_arithmetic_le_lem_374 fib le_rfl (y := zmodDef_286 S (absDef_114 η l) X Y s)
  rw [zmod_eq_lem_386 S hE ((measurable_subset_lem hI).smul _), ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le sum_ne_zero_of_abs_lem).trans e₁) (convex_measure_eq_zero_lem_728 ξ)
  linarith

theorem convex_measure_le_lem_1096 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p)
    (test : ∀ η l, MatrixLinearNs370.ConvexMeasureNs1122 p η l → coreArithmeticDef_804 η l ⊆ U →
      norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ξ) :
    (8 * m + 5) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤ tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (zmodDef_286 S (artinGaloisDef_1432 U) X Y s) := by
  have pf := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have h_step_hyp_62758 := convex_measure_eq_zero_lem_728 ξ
  rw [← zmod_eq_lem_386 S hE pf s]
  refine core_arithmetic_le_lem_4358 (8 * m + 5 + (12 * norm_integral_eq_of_measurable_lem ξ + 8)) fun t ht core_arithmetic_eq_lem_1284 => ?_
  obtain ⟨η, Λ, hη, prodDef_102, sub, sum_ne_zero_of_abs_lem⟩ := sum_exists_lem_30 S.val_fld_5902 hU hI (pow_pos ht 2)
  have log_height_finrank_le_of_prime_spectrum_inf_place_lem_2 : ∀ l ∈ Λ, CombinatoricsGraphNs812 p (absDef_114 η l) := fun l hl => (measurable_subset_lem ((sub l hl).trans hI)).smul _
  refine ⟨zmodDef_286 S (∑ l ∈ Λ, absDef_114 η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, convex_measure_eq_of_zmod_lem_300 S hE pf (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 log_height_finrank_le_of_prime_spectrum_inf_place_lem_2), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) sum_ne_zero_of_abs_lem.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => convex_measure_le_lem_3532 hE S s (prodDef_102.par l hl) ((sub l hl).trans hI) ht core_arithmetic_eq_lem_1284 hη.le
      (test η l (prodDef_102.par l hl) (sub l hl))).trans (sum_le_of_zmod_lem_22 S hE log_height_finrank_le_of_prime_spectrum_inf_place_lem_2 s _)
    rw [← Finset.mul_sum, ← sum_mem_lem_1150 prodDef_102 fun l hl => (sub l hl).trans hI] at sum
    rw [zmod_eq_lem_386 S hE (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 log_height_finrank_le_of_prime_spectrum_inf_place_lem_2), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * norm_integral_eq_of_measurable_lem ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
