module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1564MatrixLinearMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ConvexMeasureNs1564

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem zmod_le_of_log_lem_4 {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (_J : w.ConvexMeasureNs1206 sc Q a) {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q' a}
    (hζ : AbsZmodStruct2 ζ) (hζ' : AbsZmodStruct2 ζ') {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'}
    (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
      (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ tendstoDef sc 2 := by
  classical
  obtain ⟨h_le_hyp_13692, he, h_log_le_hyp_872⟩ := log_le_lem_578 hT h_step_hyp_55370
  set W := w.A.toConvexMeasureNs210 with hW
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by nlinarith
  have h_le_hyp_11128 : q' ≤ q := by exact_mod_cast h_step_hyp_25678
  have h_step_hyp_4534 : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have h_log_hyp_70 : Real.log q ≤ Real.log Q := Real.log_le_log polynomial_rings_eq_lem_1442 h_step_hyp_4534
  have h_log_hyp_356 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : towerBound → ZMod q × ZMod q' := mvpoly_poly_eq_lem_28 Z X' with h_step_hyp_13634
  have hcU : MatrixLinearNs1134 c := h_eq_hyp_4346
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hcU
  have h_step_hyp_29794 : Indep Z X' := ((convex_measure_iff_lem_102).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q) hcU.1
  set X : towerBound → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with h_step_hyp_37742
  have h_card_eq_hyp_30 : IsConvexMeasureEqPred184 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_le_hyp_10292 : MatrixLinearNs1134 X :=
    (Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_29794 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have h_step_hyp_24746 := Indep.wittSubspaceDef_454 hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : towerBound → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with h_step_hyp_29318
  have h_step_hyp_43050 : MatrixLinearNs1134 B' := h_step_hyp_24746.1
  have h_val_hyp_114 : Indep B' c := h_step_hyp_24746.2
  have h_zmod_eq_hyp_42 := Indep.wittSubspaceDef_454 hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : towerBound → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with h_step_hyp_33204
  have h_step_hyp_16238 : MatrixLinearNs1134 B₁ := h_zmod_eq_hyp_42.1
  have h_step_hyp_47080 : Indep B₁ c := h_zmod_eq_hyp_42.2
  have hU : mvpolyPolyDef_12 B₁ (core_arithmetic_iff_lem_206 X) = mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 X') := by
    funext o
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, B₁, B', Int.cast_natCast]
    ring
  have h_step_hyp_8286 : Indep B₁ Z := Indep.mono h_step_hyp_47080 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z X')
  have h_step_hyp_62732 : Indep B' Z := Indep.mono h_val_hyp_114 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z X')
  have h_eq_hyp_8376 := (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_8286).1
  have h_eq_hyp_8806 := (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_62732).1
  have sY := Indep.wittSubspaceDef_454 h_step_hyp_16238 h_step_hyp_8286 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : towerBound → ZMod Q × ZMod q := mvpoly_poly_eq_lem_28 (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with h_eq_hyp_166
  have h_step_hyp_60066 : MatrixLinearNs1134 Y₁ := (convex_measure_iff_lem_102).2 ⟨sY.1, IsConvexMeasureExistsPred82, sY.2⟩
  have h_step_hyp_58928 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_43050, IsConvexMeasureExistsPred82, h_step_hyp_62732⟩
  have h_step_hyp_36514 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B₁ Z) = IsMvpolyPolyIdealEqZeroPred12 W Y₁ := by
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have h_card_hyp_82 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω, Y₁ ω ≠ mvpoly_poly_eq_lem_28 B' Z ω → Z ω ∈ A := by
    intro ω coeff_ne_zero_of_val_lem
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply coeff_ne_zero_of_val_lem
    have h_zmod_lt_hyp_4 : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have h_step_hyp_60080 : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h_zmod_lt_hyp_4 h_le_hyp_11128),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', h_step_hyp_60080, Nat.cast_add]
    ring
  have hpr : card_abs_prod_le_lem (fun ω => Y₁ ω ≠ mvpoly_poly_eq_lem_28 B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have h_step_hyp_34548 : (A.card : ℝ) ≤ q' := by exact_mod_cast h_card_hyp_82
    calc card_abs_prod_le_lem (fun ω => Y₁ ω ≠ mvpoly_poly_eq_lem_28 B' Z ω) ≤ card_abs_prod_le_lem (fun ω => Z ω ∈ A) := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_iff_lem_124 matrix_linear_eq_of_mvpoly_poly_lem_12
      _ ≤ A.card / Fintype.card (ZMod q) := PlacedTensorLiouville.Heights.ConvexMeasureNs320.card_le_lem_1070 IsConvexMeasureExistsPred82 A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ polynomial_rings_eq_lem_1442]
        linarith
  have h_le_hyp_8572 : sc.T ≤ sc.T ^ 4 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_hyp_30140 := convex_measure_le_of_log_card_lem_4 W h_step_hyp_60066.1 h_step_hyp_58928.1 hpr hτ2 h_log_hyp_356
  have h_step_hyp_44940 : coreArithmeticDef_620 (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply core_arithmetic_le_lem_862 (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos val_fld_2864 4)
      linarith
    · apply core_arithmetic_le_lem_614 (by positivity) val_fld_2864.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_9014 : dist (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ 6 / sc.T := by
    rw [← h_eq_hyp_8376, ← h_eq_hyp_8806, h_step_hyp_36514]
    calc _ ≤ 2 * coreArithmeticDef_620 (sc.T ^ 4)⁻¹ sc.T := h_step_hyp_30140
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (matrix_linear_prop_of_matrix_lem h_le_hyp_13692 he h_log_le_hyp_872 hQ hQ' h_log_hyp_356 _J hζ hζ' hcU h_le_hyp_10292 h_card_eq_hyp_30 h_step_hyp_16238 h_step_hyp_47080 h_step_hyp_43050 h_val_hyp_114 hU h_le_hyp_9014).trans
    (abelian_heights_le_of_log_lem_2 sc.T hT.1 le_rfl)

theorem convex_measure_eq_of_log_zmod_lem_4 {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (_J : w.ConvexMeasureNs1206 sc Q a) {ζ : ZmodLogZmodStruct w sc (q' * r) a}
    {ζ' : ZmodLogZmodStruct w sc q' a} (hζ : AbsZmodStruct2 ζ) (hζ' : AbsZmodStruct2 ζ') {V : towerBound → ZMod r} {D : towerBound → ZMod q'}
    (h_step_hyp_26468 : MatrixLinearNs1134 fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V)
      (ζ'.Y D ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤ tendstoDef sc 2 := by
  classical
  obtain ⟨h_le_hyp_13692, he, h_log_le_hyp_872⟩ := log_le_lem_578 hT h_step_hyp_55370
  set W := w.A.toConvexMeasureNs210 with hW
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_le_hyp_4490 : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [h_le_hyp_4490] at hQ
  have h_le_hyp_9076 : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have h_le_hyp_9966 : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) h_le_hyp_10924
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right h_le_hyp_9076 (by positivity)) hQ
  have h_ne_zero_hyp_1326 : (r : ℝ) ≤ Q := le_trans (h_le_hyp_9966.trans (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010)) hQ
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) h_ne_zero_hyp_1326
    linarith
  rw [← h_le_hyp_4490] at hQ
  set c : towerBound → ZMod r × ZMod q' := mvpoly_poly_eq_lem_28 V D with h_step_hyp_13634
  have hcU : MatrixLinearNs1134 c := h_step_hyp_26468
  have hV : MatrixLinearNs1134 V := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hcU
  obtain ⟨B, hB, hBc⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have h_step_hyp_6358 : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have h_le_hyp_7746 : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (h_step_hyp_6358 y).symm.trans (h ▸ h_step_hyp_6358 y')
    have artin_galois_le_lem_2990 : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have matrix_linear_eq_lem_13958 : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div h_le_hyp_7746, Nat.mul_add_div h_le_hyp_7746, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ matrix_linear_eq_lem_13958) (ZMod.val_injective _ artin_galois_le_lem_2990)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : towerBound → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with h_step_hyp_37742
  have h_le_hyp_10292 : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hcU (Equiv.ofBijective f hfbij)
  have h_step_hyp_60080 : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => h_step_hyp_6358 (V o, D o)
  have h_card_eq_hyp_30 : IsConvexMeasureEqPred184 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_step_hyp_24746 := Indep.wittSubspaceDef_454 hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : towerBound → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with h_step_hyp_29318
  have h_step_hyp_43050 : MatrixLinearNs1134 B' := h_step_hyp_24746.1
  have h_val_hyp_114 : Indep B' c := h_step_hyp_24746.2
  have hU : mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) = mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [h_step_hyp_60080 o]
    push_cast
    ring
  have h_prod_eq_hyp_14 : Indep B V := Indep.mono hBc (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 V D)
  have h_step_hyp_49598 : Indep B' V := Indep.mono h_val_hyp_114 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 V D)
  have hδ : dist (IsMvpolyPolyIdealEqZeroPred12 W B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W V) (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W V) ≤ 0 := by
    rw [← (convex_measure_eq_zero_lem_1022 (W := W) h_prod_eq_hyp_14).1, ← (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_49598).1]
    have hcg : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B V) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B' V) := by
      apply convex_measure_eq_lem_5488
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (matrix_linear_prop_of_matrix_lem h_le_hyp_13692 he h_log_le_hyp_872 hQ hQ' diff_on_diff_exists_lem_8 _J hζ hζ' hcU h_le_hyp_10292 h_card_eq_hyp_30 hB hBc h_step_hyp_43050 h_val_hyp_114 hU hδ).trans
    (abelian_heights_le_of_log_lem_2 sc.T hT.1 (by positivity))

end ArtinDedekindLSeries.ConvexMeasureNs1482
