module
public import Proofs.ConvexMeasure.ConvexMeasureNs688ConvexMeasureEqPart5

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {X Y : towerBound → ZMod (p ^ (m + 1))}
  (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y))
include hE

theorem convex_measure_eq_lem_6336 {x x' y y' : ConvexMeasureNs1340 W (m + 1)} (hx : ∀ E, MatrixLinearNs1134 E → x E = x' E)
    (hy : ∀ E, MatrixLinearNs1134 E → y E = y' E) : zmodZmodDef_26 x y X Y = zmodZmodDef_26 x' y' X Y ∧
      zmodZmodDef_190 x y X Y = zmodZmodDef_190 x' y' X Y ∧ ∀ s, zmodZmodDef_252 x y X Y s = zmodZmodDef_252 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hE
  simp [zmodZmodDef_26, zmodZmodDef_190, zmodZmodDef_252, hx X hX, hx Y hY, hx _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1, hy Y hY,
    fun c => hx _ (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE c)).1]

variable [W.IsDense] (S : WittSubspaceNs1120 D) {η l : ℝ}

theorem zmod_le_lem_4 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) :
    submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y) = submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S (absDef_114 η l) X Y) ∧
      ∀ s : ZMod p, dist (convexMeasureDef_844 p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y) (linear_recurrence_le_lem p s))
        (zmodDef_286 S (absDef_114 η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * absDef_16 η := by
  obtain ⟨L⟩ := tensor_liouville_exists_lem_56 (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (h_exp_le_hyp_114 : MatrixLinearNs1134 E) =>
    (S.matrix_linear_eq_lem_7334 (measurable_subset_lem hI) (lo η l).toNNReal hj h_exp_le_hyp_114).trans
    (congrArg _ (S.link η l h hI L j _ (h_exp_le_hyp_114.comp (inj_zmod_eq_lem_18 hj))))
  obtain ⟨a, b, c⟩ := convex_measure_eq_lem_6336 hE (fun E h_exp_le_hyp_114 => (G _ le_rfl E h_exp_le_hyp_114).trans (by
    rw [show zmodZmodDef p (m + 1) ∘ E = E from funext fun _ => zmod_le_lem_66 _])) (G m m.le_succ)
  simpa only [zmodZmodDef_140, zmodZmodDef_114, zmodDef_286, a, b, c] using core_arithmetic_prop_of_zmod_lem_6 h L m hE

variable {ξ : CurveReduction p W.M} (s : ZMod p)

theorem convex_measure_le_lem_3532 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {t : ℝ} (ht : 0 < t)
    (core_arithmetic_eq_lem_1284 : t ≤ 1) (hη : η ≤ t ^ 2) (test : norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ^ 2 ≤
      tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * norm_integral_eq_of_measurable_lem ξ + 8) * t) * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) ≤
      tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (zmodDef_286 S (absDef_114 η l) X Y s) := by
  have n := (zmod_le_lem_4 hE S h hI).2 s
  have e := convex_measure_le_lem_2004 h ht core_arithmetic_eq_lem_1284 hη
  have k := core_arithmetic_le_lem_374 (u := ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (by
    rw [← convex_measure_eq_lem_6696, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080]; exact test.trans (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080, zmod_eq_lem_386 S hE ((measurable_subset_lem hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (convex_measure_eq_zero_lem_728 ξ), e.2]

theorem convex_measure_le_lem_1096 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p)
    (test : ∀ η l, MatrixLinearNs370.ConvexMeasureNs1122 p η l → coreArithmeticDef_804 η l ⊆ U → norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p)
      (zmodZmodDef_140 S (absDef_114 η l) X Y)) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S (absDef_114 η l) X Y)) ξ) :
    (8 * m + 5) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤ tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (zmodDef_286 S (artinGaloisDef_1432 U) X Y s) := by
  have logSuppCoeffDef := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * norm_integral_eq_of_measurable_lem ξ + 8 := by linarith [convex_measure_eq_zero_lem_728 ξ]
  rw [← zmod_eq_lem_386 S hE logSuppCoeffDef s]
  refine core_arithmetic_le_lem_4358 (12 * norm_integral_eq_of_measurable_lem ξ + 8) fun t ht core_arithmetic_eq_lem_1284 => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := sum_exists_lem_30 S.val_fld_5902 hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, CombinatoricsGraphNs812 p (absDef_114 η l) := fun l hl => (measurable_subset_lem (hI' l hl)).smul _
  refine ⟨zmodDef_286 S (∑ l ∈ Λ, absDef_114 η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, convex_measure_eq_of_zmod_lem_300 S hE logSuppCoeffDef (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [zmod_eq_lem_386 S hE (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 pf), sum_mem_lem_1150 hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => convex_measure_le_lem_3532 hE S s (hΛ.par l hl) (hI' l hl) ht core_arithmetic_eq_lem_1284
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (sum_le_of_zmod_lem_22 S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
