module

public import Proofs.ConvexMeasure.ConvexMeasureNs450ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs450DistConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

abbrev PolynomialRingsNs2238 (G : ConvexMeasureNs1340 W j) (G' : ConvexMeasureNs1340 W (j + 1)) (α : ℝ≥0) : ConvexMeasureNs1340 W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem convex_measure_eq_zero_of_exp_lem_2 (h : ConvexMeasureNs1122 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (absDef_16 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * convexMeasureDef_566 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (convexMeasureDef_908 k γ μ : ℝ) = (k * α * lo η l - μ) * convexMeasureDef_566 η l μ ∧ (absDef_546 γ μ : ℝ) = μ * convexMeasureDef_566 η l μ := by
  have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [convex_measure_eq_zero_lem_594 hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk matrix_linear_eq_of_inj_lem_20.le
      have := hw.2.trans_eq (exp_lt_lem_32 h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := convex_measure_eq_lem_6576 (matrix_linear_eq_of_inj_lem_20.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right matrix_linear_eq_of_inj_lem_20.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, convex_measure_eq_zero_lem_594 hw, NNReal.coe_one]
      ring
    · rw [b, convex_measure_eq_zero_lem_594 hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [prime_eq_zero_lem_66 hw] using e μ
    simp [e₀, convex_measure_eq_zero_lem_104 (k     := k) e₀, prime_eq_zero_lem_66 hw]

private theorem core_arithmetic_le_lem_4308 (h : ConvexMeasureNs1122 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * convexMeasureDef_566 η l μ| ≤ η / k * convexMeasureDef_566 η l μ := by
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (exp_lt_lem_32 h)).le.trans (by gcongr; exact h.core_arithmetic_le_lem_3084.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) matrix_linear_eq_of_inj_lem_20.le) hk.le)]
    gcongr
    rw [div_le_iff₀ matrix_linear_eq_of_inj_lem_20]
    linarith
  · simp [prime_eq_zero_lem_66 hw]

private def IsAbsLePred68 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)}.indicator (IsSuppAbsLePred η l)
private theorem convex_measure_eq_lem_1454 (k : ℕ) : ConvexMeasureNs1140 p (IsAbsLePred68 η l k) := (integral_eq_lem_66 η l).convex_measure_prop_of_measurable_lem_4 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (integral_eq_lem_66 (p := p) η l).1).const_mul _))
private theorem abs_eq_zero_lem_398 (h : ConvexMeasureNs1122 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (IsAbsLePred68 η l k μ = 0 ∨ 2 * μ ≤ k * (IsAbsLePred68 η l k μ : ℝ) ∧ (IsAbsLePred68 η l k μ : ℝ) ≤ μ) ∧
      |(k * IsSuppAbsLePred η l μ : ℝ) - k * IsAbsLePred68 η l k μ| ≤ 2 * polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ ∧
      |(convexMeasureDef_908 k (IsAbsLePred68 η l k) μ : ℝ) - k * IsAbsLePred68 η l k μ| ≤ polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ ∧
      |(absDef_546 (IsAbsLePred68 η l k) μ : ℝ) - 0| ≤ polynomial_rings_prop_lem_12 η l * convexMeasureDef_566 η l μ := by
  have core_arithmetic_ne_zero_lem_264 : 0 < μ := zero_lt_one.trans_le hμ.1
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ polynomial_rings_prop_lem_12 η l := mul_nonneg (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_3528])
  obtain ⟨small, supp⟩ := h.convex_measure_le_lem_36 μ
  by_cases matrix_linear_mem_of_mvpoly_poly_lem_134 : 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)
  · have e : IsAbsLePred68 η l k μ = IsSuppAbsLePred η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)}) matrix_linear_mem_of_mvpoly_poly_lem_134 _
    have hw : μ ∈ coreArithmeticDef_804 η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at matrix_linear_mem_of_mvpoly_poly_lem_134; simp at matrix_linear_mem_of_mvpoly_poly_lem_134; linarith)
    obtain ⟨a, b⟩ := convex_measure_eq_lem_6576 (γ := IsAbsLePred68 η l k) core_arithmetic_ne_zero_lem_264 (e ▸ matrix_linear_mem_of_mvpoly_poly_lem_134)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.sqrtNormIntegralDef, h.val_fld_3528, h.val_fld_1200]
    rw [a, b, e, convex_measure_eq_zero_lem_594 hw]
    refine ⟨.inr ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, small.trans (low.trans hw.1.le)⟩, by simpa using matrix_linear_eq_zero_lem_1390, ?_, ?_⟩ <;>
      simpa [abs_of_pos core_arithmetic_ne_zero_lem_264] using hw.2.le
  · have e : IsAbsLePred68 η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (IsSuppAbsLePred η l μ : ℝ)}) matrix_linear_mem_of_mvpoly_poly_lem_134 _
    obtain ⟨a, b⟩ := convex_measure_eq_zero_lem_104 (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg matrix_linear_eq_zero_lem_1390 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg matrix_linear_eq_zero_lem_1390 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ coreArithmeticDef_804 η l
    · rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 matrix_linear_mem_of_mvpoly_poly_lem_134]
    · simp [prime_eq_zero_lem_66 hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_prop_lem_1590 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • convexMeasureDef_566 η l) (PolynomialRingsNs2238 G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.convex_measure_prop_lem_1486 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem polynomial_rings_eq_of_sum_lem_6 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s = O.Z.F (convexMeasureDef_908 C.card γ) (matrixDef_2 g s) ⊞₂ O.Z.F (absDef_546 γ) (matrixDef_2 g (zmodZmodDef_6 s)) :=
  O.Z.card_abs_ne_zero_of_zmod_lem (lin_indep_zmod_eq_lem_8 g) hγ C e (lin_indep_zmod_ne_lem s)

theorem convex_measure_prop_of_exp_card_lem_10 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : MatrixLinearNs806 p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (absDef_16 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := zmodDef_82 (fun E => c • PolynomialRingsNs2238 G G' α E) (fun E => c • G.up (j + 1) E) g
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ^ 2 = C.card ^ 2 * norm_integral_eq_of_measurable_lem (x s) ^ 2 - 2 * C.card * α * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) +
      (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (zmodDef_6 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • zmodDef_6 p C x s) (zmodDef_82 (PolynomialRingsNs2238 G G' (α - (C.card : ℝ≥0)⁻¹)) (PolynomialRingsNs2238 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * absDef_16 η) / C.card := by
  intro c x
  have matrix_linear_eq_of_inj_lem_20 := convex_measure_le_lem_4258 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20.le
  have hq : O.Lift c (c • α • convexMeasureDef_566 η l) fun E => c • PolynomialRingsNs2238 G G' α E := by
    simpa using (convex_measure_prop_lem_1590 h hG hG' hα).smul h hG c
  set γ := c • α • convexMeasureDef_566 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * convexMeasureDef_566 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have convex_measure_ne_zero_lem_166 := convex_measure_eq_zero_of_exp_lem_2 h hα hk eγ
  have polynomial_rings_mem_of_has_deriv_deriv_lem := polynomial_rings_eq_of_sum_lem_6 (O := O) hq.convex_measure_ne_zero_lem_166 g C (fun μ _ => (convex_measure_ne_zero_lem_166 μ).1) s
  have law := O.schemes_curves_eq_lem_2 h hG
  have d₀ := convex_measure_ne_zero_lem_134 g s
  have d₁ := convex_measure_ne_zero_lem_134 g (zmodZmodDef_6 s)
  have ind := lin_indep_zmod_prop_lem_2 (lin_indep_zmod_eq_lem_8 g) s
  have on := convex_measure_eq_lem_1260 hq.convex_measure_ne_zero_lem_166 C.card
  have off := convex_measure_eq_zero_lem_422 hq.convex_measure_ne_zero_lem_166
  have h_eq_hyp_5048 := convex_measure_eq_lem_1562 O.Z law h d₁ off 0 1 fun μ _ => by rw [(convex_measure_ne_zero_lem_166 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_3802 h hG hq, convex_measure_eq_lem_6354 h hG hq, polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_le_lem_3988, O.Z.integral_ne_zero_of_lin_indep_zmod_lem on off ind, h_eq_hyp_5048,
      convex_measure_eq_lem_1562 O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(convex_measure_ne_zero_lem_166 μ).2.1]; ring,
      convex_measure_eq_lem_1562 O.Z law h d₀ hq.convex_measure_ne_zero_lem_166 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [card_eq_of_zmod_lem_2 h hG hq, polynomial_rings_mem_of_has_deriv_deriv_lem, ← convex_measure_eq_lem_2852 (O.Z.F (_ • γ) _), ← integral_ne_zero_lem_4 O.Z d₁,
      convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z ind on off (hq.convex_measure_ne_zero_lem_166.smul _) integrable_eq_zero_lem, integral_ne_zero_lem_4 O.Z d₁, ← norm_integral_eq_of_measurable_lem, h_eq_hyp_5048,
      convex_measure_eq_lem_4620 O.Z law h d₀ on (hq.convex_measure_ne_zero_lem_166.smul _) 0 (-1) fun μ _ => by simp [(convex_measure_ne_zero_lem_166 μ).2.1, eγ]; ring]
    ring
  have matrixLinearDef_800 : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (absDef_16 η), h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]) hk
  have linear_recurrence_eq_lem_500 : (2 : ℝ) ≤ C.card := matrixLinearDef_800.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' linear_recurrence_eq_lem_476]
    linarith
  have IsNormNormLePred : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos linear_recurrence_eq_lem_476 matrix_linear_eq_of_inj_lem_20).ne'
  have l₀ := convex_measure_prop_lem_1590 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := convex_measure_prop_lem_1590 h hG hG' (inv.trans hα)
  obtain ⟨mem, matrixLinearDef_1292⟩ := card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', h_step_hyp_50778⟩ := convex_measure_eq_lem_6912 h hG l₀ l₁ g s
  have T := IsCoreArithmeticEqPred2 O h hG g
  rw [← (matrix_linear_eq_lem_7658 h hG O.T ((closed_eq_lem_12 h hG g).1.smul _ _ mem) (MatrixLinearNs606.convex_measure_mem_lem_182 mem')).1, O.T.convex_measure_mem_lem_444, ← ConvexMeasureNs1798.matrixLinearDef_1292, ← ConvexMeasureNs1798.matrixLinearDef_1292,
    matrixLinearDef_1292, h_step_hyp_50778, convex_measure_eq_lem_5054 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s), smul_smul, inv_mul_cancel₀ IsNormNormLePred, polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_eq_lem_5054, ← O.Z.convex_measure_eq_lem_2454 on _ d₀,
    ← O.Z.convex_measure_eq_lem_2454 off _ d₁,
    T.convex_measure_eq_lem_7224 (T.zmod_mem_lem_10 (convex_measure_eq_lem_7208 O h hG g (on.smul _) d₀) (convex_measure_eq_lem_7208 O h hG g (off.smul _) d₁))
      (T.zmod_mem_lem_10 (convex_measure_eq_lem_7208 O h hG g l₀.convex_measure_ne_zero_lem_166 d₀) (convex_measure_eq_lem_7208 O h hG g l₁.convex_measure_ne_zero_lem_166 d₁))]
  have val_fld_3528 : 0 ≤ η / C.card := div_nonneg h.val_fld_3528.le linear_recurrence_eq_lem_476.le
  have b₀ := convex_measure_le_of_abs_lem O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.convex_measure_ne_zero_lem_166 val_fld_3528 fun μ _ => by
    refine (core_arithmetic_le_lem_4308 h linear_recurrence_eq_lem_476 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (convex_measure_ne_zero_lem_166 μ).2.1]
    field_simp
    ring
  have b₁ := convex_measure_le_of_abs_lem O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.convex_measure_ne_zero_lem_166 val_fld_3528 fun μ _ => by
    refine (core_arithmetic_le_lem_4308 h linear_recurrence_eq_lem_476 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (convex_measure_ne_zero_lem_166 μ).2.2]
    ring
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.val_fld_3528.le (Real.sqrt_nonneg _)) linear_recurrence_eq_lem_476.le)).1 ?_
  rw [convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z ind (on.smul _) (off.smul _) l₀.convex_measure_ne_zero_lem_166 l₁.convex_measure_ne_zero_lem_166]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt polynomial_rings_lt_lem_158, Real.sq_sqrt (by linarith)]
  ring

theorem convex_measure_prop_of_zmod_lem_16 {q : ConvexMeasureNs1340 W (j + 1)} (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := zmodDef_82 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) g
    dist (zmodDef_6 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(absDef_16 η) := by
  intro Φ
  have law := O.schemes_curves_eq_lem_2 h hG
  have ψ' := convex_measure_eq_lem_1454 (p := p) (η := η) (l := l) C.card
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ polynomial_rings_prop_lem_12 η l := mul_nonneg (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_3528])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • IsSuppAbsLePred η l) (matrixDef_2 g v))
      (O.Z.F ((C.card : ℝ≥0) • IsAbsLePred68 η l C.card) (matrixDef_2 g v)) ≤ 2 * polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := fun v => convex_measure_le_of_abs_lem O.Z law h (convex_measure_ne_zero_lem_134 g v) (hq.convex_measure_ne_zero_lem_166.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (abs_eq_zero_lem_398 h C.card hμ).2.1
  have core_arithmetic_eq_lem_7248 : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsSuppAbsLePred η l) g C s) (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsAbsLePred68 η l C.card) g C s) ≤ 2 * polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (sum_le_lem_1458 _ s).trans (by rw [Finset.sum_empty]; positivity)
    have linear_recurrence_eq_lem_476 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (sum_le_lem_1458 C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * polynomial_rings_prop_lem_12 η l * √(absDef_16 η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 _ (convex_measure_ne_zero_lem_134 g v), O.Z.convex_measure_eq_lem_2454 ψ' _ (convex_measure_ne_zero_lem_134 g v), CoreArithmeticNs3666.convex_measure_eq_zero_lem] at this
      rwa [le_div_iff₀' linear_recurrence_eq_lem_476]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ linear_recurrence_eq_lem_476.ne']
  have han : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O (IsAbsLePred68 η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • IsAbsLePred68 η l C.card) (matrixDef_2 g s)) ≤
      polynomial_rings_prop_lem_12 η l * √(absDef_16 η) + polynomial_rings_prop_lem_12 η l * √(absDef_16 η) := by
    rw [polynomial_rings_eq_of_sum_lem_6 ψ' g C fun μ hμ => (abs_eq_zero_lem_398 h C.card hμ).1, ← convex_measure_eq_lem_2852 (O.Z.F (_ • _) _),
      ← integral_ne_zero_lem_4 O.Z (convex_measure_ne_zero_lem_134 g (zmodZmodDef_6 s))]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add
      (convex_measure_le_of_abs_lem O.Z law h (convex_measure_ne_zero_lem_134 g s) (convex_measure_eq_lem_1260 ψ' _) (ψ'.smul _) matrix_linear_eq_zero_lem_1390 fun μ hμ => by
        simpa using (abs_eq_zero_lem_398 h C.card hμ).2.2.1)
      (convex_measure_le_of_abs_lem O.Z law h (convex_measure_ne_zero_lem_134 g _) (convex_measure_eq_zero_lem_422 ψ') integrable_eq_zero_lem matrix_linear_eq_zero_lem_1390 fun μ hμ =>
        (abs_eq_zero_lem_398 h C.card hμ).2.2.2))
  have complex_analytic_ne_zero_lem_6 : 6 * polynomial_rings_prop_lem_12 η l ≤ 7 * l := by rw [polynomial_rings_prop_lem_12]; nlinarith [h.sqrtNormIntegralDef, h.val_fld_1200]
  rw [card_eq_of_zmod_lem_2 h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three core_arithmetic_eq_lem_7248 han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right complex_analytic_ne_zero_lem_6 (Real.sqrt_nonneg (absDef_16 η))]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
