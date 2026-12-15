module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs804

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}
variable (S : WittSubspaceNs1120 D) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} {σ : AbsAbsStruct r}

theorem inf_place_finrank_le_of_ideal_norm_lem_2 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hσ : IsConvexMeasureEqPred56 n σ) {J' : Type} {polynomialRingsDef_766 : J' → AbsAbsStruct r} {δ' : ℝ}
    (c : ConvexMeasureNs804 S n σ Z polynomialRingsDef_766 δ') {t : ℝ≥0} (ideal_zmod_eventually_lem : J') (hj0 : polynomialRingsDef_766 ideal_zmod_eventually_lem = t • σ) (h_abs_lt_hyp_28 : IsConvexMeasureEqPred56 n (t • σ))
    (h_step_hyp_60368 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (h_lt_hyp_1018 : 0 < g) (h_norm_le_hyp_128 : (t : ℝ) = g⁻¹) {A : ℝ} (h_ne_zero_hyp_1368 : 0 ≤ A)
    (hnA : ∀ v : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n σ Z v) = A) (val_fld_4130 : 0 < δ') (h_le_hyp_926 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h_step_hyp_6638 : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, tensorLiouvilleDef_126 u (zmodZmodDef_46 S n σ Z v) -
        norm_integral_eq_of_measurable_lem u * (√(2 * g * sumPrimeDef_10 p n σ / p) + δ) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set MatrixLinearNs996 : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with val_fld_4070
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) with h_step_hyp_21172
  have hinj : Function.Injective (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective
  set N' : Finset (OnePoint (AlgClosureLoc6 p)) := MatrixLinearNs996.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) with hN'
  set z' : OnePoint (AlgClosureLoc6 p) → W.M.F := fun w => z0 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w) with hz'
  have h_step_hyp_25618 : ∀ F : OnePoint (AlgClosureLoc6 p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', val_fld_4070, Finset.sum_map, Function.Embedding.coeFn_mk]
  have h_step_hyp_53836 : ∀ x : ZMod p, z' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p))) =
      t • IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have h_mem_hyp_1784 : ∀ x : ZMod p, Node2.IsSubmoduleIffPred p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [Node2.IsSubmoduleIffPred, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h_step_hyp_9926 : primeSumPrimeDef p n (t • σ) σ = t * A ^ 2 := by
    rw [← convex_measure_eq_lem_1360 S h_abs_lt_hyp_28 hσ IsConvexMeasureExistsPred82 (some 0), convex_measure_eq_lem_6202 S hσ t IsConvexMeasureExistsPred82, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, hnA]
  have coreArithmeticDef_2740 : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p))) (t • IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con ideal_zmod_eventually_lem (by rw [hj0]; exact h_step_hyp_60368) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, h_mem_hyp_1784, convex_measure_eq_lem_6202 S hσ t IsConvexMeasureExistsPred82, h_step_hyp_9926] at h1
    exact h1
  have h_step_hyp_31798 : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.matrix_linear_le_lem_12 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => coreArithmeticDef_2740 x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η = ∑ x : ZMod p, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p)))
        (t • IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) η - η.matrix_linear_le_lem_12 := by
      simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs]
      rw [h_step_hyp_25618 (fun w => ConvexMeasureNs1422.convex_measure_le_lem_46 w (z' w) η)]
      simp only [h_step_hyp_53836]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have h_mem_hyp_1580 : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, h_norm_le_hyp_128]
  have ha0 : (0 : ℝ) < a := by rw [h_mem_hyp_1580]; exact mul_pos hp0 (inv_pos.2 h_lt_hyp_1018)
  have h_le_hyp_8424 : (a : ℝ) * g = p := by rw [h_mem_hyp_1580]; field_simp
  set h := submoduleDef p N' z' with hh
  have ConvexMeasureNs2026 := convex_measure_eq_lem_3984 p N' z'
  have h_step_hyp_56116 : ∀ (w : OnePoint (AlgClosureLoc6 p)) (submoduleDef_176 : W.M.F), ConvexMeasureNs1422.convex_measure_le_lem_46 w submoduleDef_176 h ≤ norm_integral_eq_of_measurable_lem submoduleDef_176 * norm_integral_eq_of_measurable_lem h := fun w submoduleDef_176 => by
    have h1 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := h) (s := w) (z := submoduleDef_176)
    have h2 := le_abs_self (tensorLiouvilleDef_126 submoduleDef_176 (h.convex_measure_eq_lem_120 w))
    have h3 := abs_le_lem_606 submoduleDef_176 (h.convex_measure_eq_lem_120 w)
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080] at h3
    linarith
  have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem h ≤ a * A := by
    have hD : ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' h ≤ (a : ℝ) * A * norm_integral_eq_of_measurable_lem h := by
      simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs]
      rw [h_step_hyp_25618 (fun w => ConvexMeasureNs1422.convex_measure_le_lem_46 w (z' w) h)]
      have matrix_linear_eq_lem_5466 : 0 ≤ h.matrix_linear_le_lem_12 := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p)))
          (z' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * norm_integral_eq_of_measurable_lem h :=
        Finset.sum_le_sum fun x _ => by
          rw [h_step_hyp_53836]
          have := h_step_hyp_56116 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (x : OnePoint (ZMod p))) (t • IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ)))
          rwa [convex_measure_eq_lem_6884, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have prop_fld_1970 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [prop_fld_1970]
      linarith
    rw [ConvexMeasureNs2026.eq] at hD
    have hx := convex_measure_eq_zero_lem_728 h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le h_ne_zero_hyp_1368
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < norm_integral_eq_of_measurable_lem h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have h_le_hyp_8626 : norm_integral_eq_of_measurable_lem η ≤ A + δ' := by
    have h1 := c.zmod_le_fld_6 (some 0)
    set q := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (Node2.IsSubmoduleIffPred p (some 0))
    have h2 := dist_triangle (η.convex_measure_eq_lem_120 q) (IsAbsZmodPropPred8 S n σ Z (some 0)) 0
    have e1 : norm_integral_eq_of_measurable_lem (η.convex_measure_eq_lem_120 q) = dist (η.convex_measure_eq_lem_120 q) 0 := rfl
    have e2 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n σ Z (some 0)) = dist (IsAbsZmodPropPred8 S n σ Z (some 0)) 0 := rfl
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have h_eq_hyp_5870 := ConvexMeasureNs2026.coreArithmeticDef_2430 (c.convex_measure_eq_lem_2858.smul a)
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884] at h_eq_hyp_5870
  have has_deriv_eq_lem_62 : dist h (a • η) ^ 2 ≤
      2 * a * η.matrix_linear_le_lem_12 + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * norm_integral_eq_of_measurable_lem η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_8626 ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (convex_measure_eq_zero_lem_728 _)) this 2
    have e2 : norm_integral_eq_of_measurable_lem h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_eq_hyp_2362 2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h_step_hyp_31798 ha0.le
    have matrix_linear_eq_lem_662 : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have prop_fld_1970 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [prop_fld_1970]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) u ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) h := by
    have hfc : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u).ConvexMeasureNs310 := by
      simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]
    have h1 := ConvexMeasureNs2026.le (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) hfc
    rw [ConvexMeasureNs1422.sum_le_lem_1438, h_step_hyp_25618 (fun w => tensorLiouvilleDef_126 (z' w) u)] at h1
    simp only [h_step_hyp_53836, convex_measure_eq_lem_1146] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : norm_integral_eq_of_measurable_lem (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) = norm_integral_eq_of_measurable_lem u := by
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ := ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) (s := OnePoint.infty), ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  have hlip := abs_le_lem_896 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) h (a • η)
  rw [hcst, convex_measure_eq_lem_5064] at hlip
  have h_eq_hyp_7488 := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * sumPrimeDef_10 p n σ / p with hX
  have prop_fld_1538 : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have h_step_hyp_34626 : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with h_step_hyp_61424 | h_step_hyp_61424
    · have e1 := Real.sq_sqrt h_step_hyp_61424
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 h_step_hyp_61424.le]
      linarith
  have h_lt_hyp_2120 : (a : ℝ) ^ 2 * X = 2 * a * sumPrimeDef_10 p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * sumPrimeDef_10 p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, h_le_hyp_8424, div_self hp0.ne', mul_one]
  have h_step_hyp_16342 : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left h_step_hyp_6638 (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, h_le_hyp_8424, div_self hp0.ne'] at f1
    have linear_recurrence_eq_lem_228 : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right val_fld_4130.le h_le_hyp_926
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_228 (sq_nonneg (a : ℝ))
    linarith
  have h_step_hyp_3190 : dist h (a • η) ≤ a * (√X + δ) := by
    have matrix_linear_eq_lem_5466 := c.matrix_linear_le_lem_882
    have matrix_linear_eq_lem_8308 : 2 * (a : ℝ) * η.matrix_linear_le_lem_12 ≤ 2 * a * (sumPrimeDef_10 p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5466 ha0.le
      linarith
    have core_arithmetic_eq_lem_18972 : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left h_step_hyp_34626 (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le prop_fld_1538
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have h_sum_hyp_94 : ∑ v ∈ Finset.range p, tensorLiouvilleDef_126 u (zmodZmodDef_46 S n σ Z v) =
      ∑ x : ZMod p, tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v core_arithmetic_eq_lem_15176; exact ZMod.val_cast_of_lt (Finset.mem_range.1 core_arithmetic_eq_lem_15176)
    · intro x _; rw [convex_measure_eq_lem_500]; rfl
  rw [h_sum_hyp_94]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n σ Z (some (x.val : ℤ))) u -
      norm_integral_eq_of_measurable_lem u * (√X + δ)) ≤ a * tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [h_mem_hyp_1580, h_norm_le_hyp_128]; field_simp
    have h_eq_hyp_2426 := convex_measure_eq_zero_lem_728 u
    have hm := mul_le_mul_of_nonneg_left h_step_hyp_3190 h_eq_hyp_2426
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
