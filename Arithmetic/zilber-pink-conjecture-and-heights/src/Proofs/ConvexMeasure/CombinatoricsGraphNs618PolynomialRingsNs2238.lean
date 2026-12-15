module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart43
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DistConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

abbrev PolynomialRingsNs2238 (G : ConvexMeasureNs1340 W j) (G' : ConvexMeasureNs1340 W (j + 1)) (α : ℝ≥0) : ConvexMeasureNs1340 W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem convex_measure_eq_zero_of_exp_lem_2 (h : ConvexMeasureNs1122 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (absDef_16 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * convexMeasureDef_566 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (convexMeasureDef_908 k γ μ : ℝ) = (k * α * lo η l - μ) * convexMeasureDef_566 η l μ ∧
      (absDef_546 γ μ : ℝ) = μ * convexMeasureDef_566 η l μ := by
  have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (absDef_16 η) := exp_lt_lem_32 h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk matrix_linear_eq_of_inj_lem_20.le]
    obtain ⟨on, off⟩ := convex_measure_eq_lem_6576 (k := k)    (matrix_linear_eq_of_inj_lem_20.trans hw.1) two
    rw [on, off, hγ, convex_measure_eq_zero_lem_594 hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [prime_eq_zero_lem_66 hw] using e μ
    simp [z, convexMeasureDef_908, absDef_546, prime_eq_zero_lem_66 hw]

private theorem core_arithmetic_le_lem_4308 (h : ConvexMeasureNs1122 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * convexMeasureDef_566 η l μ| ≤ η / k * convexMeasureDef_566 η l μ := by
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one, mul_one]
    have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [polynomial_rings_prop_lem_12, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.sum_le_lem_8] : (0 : ℝ) ≤ l) h.val_fld_3528.le)
        (by linarith [h.val_fld_1200] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div matrix_linear_eq_of_inj_lem_20).2 hw.1.le, h.val_fld_3528],
      by linarith [(div_le_iff₀ matrix_linear_eq_of_inj_lem_20).2 up]⟩) hk.le
  · simp [prime_eq_zero_lem_66 hw]

private def IsAbsLePred68 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)}.indicator (IsSuppAbsLePred η l)
private theorem convex_measure_eq_lem_1454 (k : ℕ) : ConvexMeasureNs1140 p (IsAbsLePred68 η l k) :=
  (integral_eq_lem_66 η l).convex_measure_prop_of_measurable_lem_4 (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (integral_eq_lem_66 (p := p) η l).1)))

private theorem abs_eq_zero_lem_398 (h : ConvexMeasureNs1122 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (IsAbsLePred68 η l k μ = 0 ∨ 2 * μ ≤ k * (IsAbsLePred68 η l k μ : ℝ) ∧ (IsAbsLePred68 η l k μ : ℝ) ≤ μ) ∧
      |(k * IsSuppAbsLePred η l μ : ℝ) - k * IsAbsLePred68 η l k μ| ≤ 2 * polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ ∧
      |(convexMeasureDef_908 k (IsAbsLePred68 η l k) μ : ℝ) - k * IsAbsLePred68 η l k μ| ≤ polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ ∧
      |(absDef_546 (IsAbsLePred68 η l k) μ : ℝ) - 0| ≤ polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ := by
  have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ := mul_nonneg (by rw [exp_lt_lem_32 h]; positivity) (by simp)
  have h_ne_zero_hyp_1074 : IsSuppAbsLePred η l μ ≠ 0 → μ ∈ coreArithmeticDef_804 η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)}
  by_cases hz : IsAbsLePred68 η l k μ = 0
  · obtain ⟨on, off⟩ := convex_measure_eq_zero_lem_104 (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, matrix_linear_eq_zero_lem_1390], by simp [off, matrix_linear_eq_zero_lem_1390]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : IsSuppAbsLePred η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), convex_measure_eq_zero_lem_594 (h_ne_zero_hyp_1074 hp), NNReal.coe_one, mul_one]
    linarith [(h_ne_zero_hyp_1074 hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : IsAbsLePred68 η l k μ = IsSuppAbsLePred η l μ := Set.indicator_of_mem hc _
  have hw := h_ne_zero_hyp_1074 (e ▸ hz)
  have core_arithmetic_ne_zero_lem_264 : 0 < μ := matrix_linear_eq_of_inj_lem_20.trans hw.1
  have hl : polynomial_rings_prop_lem_12 η l ≤ 2 * lo η l := by simp only [polynomial_rings_prop_lem_12, lo]; nlinarith [h.val_fld_3528, h.val_fld_1200, h.sum_le_lem_8]
  have le : (IsSuppAbsLePred η l μ : ℝ) ≤ μ := by
    rw [IsSuppAbsLePred, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) core_arithmetic_ne_zero_lem_264.le
  obtain ⟨on, off⟩ := convex_measure_eq_lem_6576 (k := k) core_arithmetic_ne_zero_lem_264 (e ▸ hc : 2 * μ ≤ k * (IsAbsLePred68 η l k μ : ℝ))
  rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos core_arithmetic_ne_zero_lem_264]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_prop_lem_1590 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • convexMeasureDef_566 η l) (PolynomialRingsNs2238 G G' α) := by
  have hb := ((O.convex_measure_prop_lem_1486 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem polynomial_rings_eq_of_sum_lem_6 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (g : MatrixLinearNs806 p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s =
      O.Z.F (convexMeasureDef_908 C.card γ) (matrixDef_2 g s) ⊞₂ O.Z.F (absDef_546 γ) (matrixDef_2 g (zmodZmodDef_6 s)) :=
  O.Z.card_abs_ne_zero_of_zmod_lem (lin_indep_zmod_eq_lem_8 g) hγ C e (lin_indep_zmod_ne_lem s)

theorem convex_measure_prop_of_exp_card_lem_10 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (absDef_16 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := zmodDef_82 (fun E => c • PolynomialRingsNs2238 G G' α E) (fun E => c • G.up (j + 1) E) g
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ^ 2 = C.card ^ 2 * norm_integral_eq_of_measurable_lem (x s) ^ 2 -
      2 * C.card * α * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) + (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (zmodDef_6 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • zmodDef_6 p C x s)
        (zmodDef_82 (PolynomialRingsNs2238 G G' (α - (C.card : ℝ≥0)⁻¹)) (PolynomialRingsNs2238 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * absDef_16 η) / C.card := by
  intro c x
  have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20.le
  have law := O.schemes_curves_eq_lem_2 h hG
  have d₀ := convex_measure_ne_zero_lem_134 g s
  have d₁ := convex_measure_ne_zero_lem_134 g (zmodZmodDef_6 s)
  have ind := lin_indep_zmod_prop_lem_2 (lin_indep_zmod_eq_lem_8 g) s
  have hq : O.Lift c (c • α • convexMeasureDef_566 η l) fun E => c • PolynomialRingsNs2238 G G' α E := by
    simpa using (convex_measure_prop_lem_1590 h hG hG' hα).smul h hG c
  set γ := c • α • convexMeasureDef_566 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * convexMeasureDef_566 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have convex_measure_ne_zero_lem_166 := convex_measure_eq_zero_of_exp_lem_2 h hα hk eγ
  have hon := convex_measure_eq_lem_1260 hq.convex_measure_ne_zero_lem_166 C.card
  have hoff := convex_measure_eq_zero_lem_422 hq.convex_measure_ne_zero_lem_166
  have polynomial_rings_mem_of_has_deriv_deriv_lem := polynomial_rings_eq_of_sum_lem_6 (O := O) hq.convex_measure_ne_zero_lem_166 g C (fun μ _ => (convex_measure_ne_zero_lem_166 μ).1) s
  have artin_galois_eq_of_log_lem_2 := convex_measure_eq_lem_1562 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(convex_measure_ne_zero_lem_166 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_3802 h hG hq, convex_measure_eq_lem_6354 h hG hq, polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_le_lem_3988, O.Z.integral_ne_zero_of_lin_indep_zmod_lem hon hoff ind, artin_galois_eq_of_log_lem_2,
      convex_measure_eq_lem_1562 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(convex_measure_ne_zero_lem_166 μ).2.1]; ring,
      convex_measure_eq_lem_1562 O.Z law h d₀ hq.convex_measure_ne_zero_lem_166 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [card_eq_of_zmod_lem_2 h hG hq, polynomial_rings_mem_of_has_deriv_deriv_lem, ← convex_measure_eq_lem_2852 (O.Z.F ((C.card : ℝ≥0) • γ) (matrixDef_2 g s)),
      ← integral_ne_zero_lem_4 O.Z d₁, convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z ind hon hoff (hq.convex_measure_ne_zero_lem_166.smul _) integrable_eq_zero_lem, integral_ne_zero_lem_4 O.Z d₁,
      ← norm_integral_eq_of_measurable_lem, artin_galois_eq_of_log_lem_2, convex_measure_eq_lem_4620 O.Z law h d₀ hon (hq.convex_measure_ne_zero_lem_166.smul _) 0 (-1) fun μ _ => by
        simp [(convex_measure_ne_zero_lem_166 μ).2.1, eγ]; ring]
    ring
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (absDef_16 η)]
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' linear_recurrence_eq_lem_476]
    exact linear_recurrence_eq_lem_486
  have IsNormNormLePred : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos linear_recurrence_eq_lem_476 matrix_linear_eq_of_inj_lem_20).ne'
  have l₀ := convex_measure_prop_lem_1590 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := convex_measure_prop_lem_1590 h hG hG' (inv.trans hα)
  obtain ⟨mem, matrixLinearDef_1292⟩ := card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', h_step_hyp_50778⟩ := convex_measure_eq_lem_6912 h hG l₀ l₁ g s
  have T := IsCoreArithmeticEqPred2 O h hG g
  rw [← (matrix_linear_eq_lem_7658 h hG O.T ((closed_eq_lem_12 h hG g).1.smul _ _ mem) (MatrixLinearNs606.convex_measure_mem_lem_182 mem')).1, O.T.convex_measure_mem_lem_444,
    ← ConvexMeasureNs1798.matrixLinearDef_1292, ← ConvexMeasureNs1798.matrixLinearDef_1292, matrixLinearDef_1292, h_step_hyp_50778, convex_measure_eq_lem_5054 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s), smul_smul,
    inv_mul_cancel₀ IsNormNormLePred, polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_eq_lem_5054, ← O.Z.convex_measure_eq_lem_2454 hon _ d₀, ← O.Z.convex_measure_eq_lem_2454 hoff _ d₁,
    T.convex_measure_eq_lem_7224 (T.zmod_mem_lem_10 (convex_measure_eq_lem_7208 O h hG g (hon.smul _) d₀) (convex_measure_eq_lem_7208 O h hG g (hoff.smul _) d₁))
      (T.zmod_mem_lem_10 (convex_measure_eq_lem_7208 O h hG g l₀.convex_measure_ne_zero_lem_166 d₀) (convex_measure_eq_lem_7208 O h hG g l₁.convex_measure_ne_zero_lem_166 d₁))]
  have h_card_le_hyp_152 : 0 ≤ η / C.card := div_nonneg h.val_fld_3528.le linear_recurrence_eq_lem_476.le
  have b₀ := convex_measure_le_of_abs_lem O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.convex_measure_ne_zero_lem_166 h_card_le_hyp_152 fun μ _ => by
    refine (core_arithmetic_le_lem_4308 h linear_recurrence_eq_lem_476 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (convex_measure_ne_zero_lem_166 μ).2.1]
    field_simp
    ring
  have b₁ := convex_measure_le_of_abs_lem O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.convex_measure_ne_zero_lem_166 h_card_le_hyp_152 fun μ _ => by
    refine (core_arithmetic_le_lem_4308 h linear_recurrence_eq_lem_476 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (convex_measure_ne_zero_lem_166 μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.val_fld_3528.le (Real.sqrt_nonneg _)) linear_recurrence_eq_lem_476.le)).1 ?_
  rw [convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z ind (hon.smul _) (hoff.smul _) l₀.convex_measure_ne_zero_lem_166 l₁.convex_measure_ne_zero_lem_166]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt polynomial_rings_lt_lem_158, Real.sq_sqrt (by linarith)]
  ring

theorem convex_measure_prop_of_zmod_lem_16 {q : ConvexMeasureNs1340 W (j + 1)} (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) (g : MatrixLinearNs806 p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := zmodDef_82 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) g
    dist (zmodDef_6 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(absDef_16 η) := by
  intro Φ
  have law := O.schemes_curves_eq_lem_2 h hG
  have hψ' := convex_measure_eq_lem_1454 (p := p) (η := η) (l := l) C.card
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ polynomial_rings_prop_lem_12 η l := by rw [exp_lt_lem_32 h]; exact mul_nonneg (convex_measure_le_lem_4258 h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (matrixDef_2 g v)
  have swap : ∀ v, dist (F (IsSuppAbsLePred η l) v) (F (IsAbsLePred68 η l C.card) v) ≤ 2 * polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := fun v =>
    convex_measure_le_of_abs_lem O.Z law h (convex_measure_ne_zero_lem_134 g v) (hq.convex_measure_ne_zero_lem_166.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (abs_eq_zero_lem_398 h C.card hμ).2.1
  have core_arithmetic_eq_lem_7248 : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsSuppAbsLePred η l) g C s) (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsAbsLePred68 η l C.card) g C s) ≤
      2 * polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := by
    refine (sum_le_lem_1458 C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (absDef_16 η)]
    have linear_recurrence_eq_lem_476 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ linear_recurrence_eq_lem_476.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 _ (convex_measure_ne_zero_lem_134 g v), O.Z.convex_measure_eq_lem_2454 hψ' _ (convex_measure_ne_zero_lem_134 g v),
      CoreArithmeticNs3666.convex_measure_eq_zero_lem] at this
    rw [le_div_iff₀' linear_recurrence_eq_lem_476]; exact_mod_cast this
  have han : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsAbsLePred68 η l C.card) g C s) (F (IsAbsLePred68 η l C.card) s) ≤
      polynomial_rings_prop_lem_12 η l * √(absDef_16 η) + polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := by
    rw [polynomial_rings_eq_of_sum_lem_6 hψ' g C (fun μ hμ => (abs_eq_zero_lem_398 h C.card hμ).1) s, ← convex_measure_eq_lem_2852 (F _ s),
      ← integral_ne_zero_lem_4 O.Z (convex_measure_ne_zero_lem_134 g (zmodZmodDef_6 s))]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine convex_measure_le_of_abs_lem O.Z law h (convex_measure_ne_zero_lem_134 g _) ?_ ?_ matrix_linear_eq_zero_lem_1390 fun μ hμ => ?_
    exacts [convex_measure_eq_lem_1260 hψ' _, hψ'.smul _, by simpa using (abs_eq_zero_lem_398 h C.card hμ).2.2.1,
      convex_measure_eq_zero_lem_422 hψ', integrable_eq_zero_lem, (abs_eq_zero_lem_398 h C.card hμ).2.2.2]
  have complex_analytic_ne_zero_lem_6 : 6 * polynomial_rings_prop_lem_12 η l ≤ 7 * l := by rw [polynomial_rings_prop_lem_12]; nlinarith [h.sum_le_lem_8, h.val_fld_1200]
  rw [card_eq_of_zmod_lem_2 h hG hq]
  refine (dist_triangle4 _ _ (F (IsAbsLePred68 η l C.card) s) _).trans
    ((add_le_add_three core_arithmetic_eq_lem_7248 han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right complex_analytic_ne_zero_lem_6 (Real.sqrt_nonneg (absDef_16 η))]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
