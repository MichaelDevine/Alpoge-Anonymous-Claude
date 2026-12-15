module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart8
public import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisEqPart2
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsConvexMeasureExistsPred32 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_55798 Q₂ Q q₁ artinGaloisDef_686 : ℕ} [NeZero h_step_hyp_55798] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_hyp_55798 → h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 → Real.log h_step_hyp_55798 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55798 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
        ∀ (v : Fin 3) (A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)
          (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686), MatrixLinearNs1134 (fun o => (A o, (B' o, Z o))) →
          norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ∧
            norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ∧
            norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)

namespace ConvexMeasureNs1476

theorem convex_measure_prop_lem_1508 {c : ℕ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 : ℕ} [NeZero MatrixLinearNs900]
    (hR : ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0)
    (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) :
    (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) ≤
      Θ * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := AnalyticZeroFree.MatrixLinearNs1712.zmod_exists_lem_12 MatrixLinearNs900 MatrixLinearNs900
  have hX : MatrixLinearNs1134 X := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.computable_eq_lem_10 hXY
  calc (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))
        ≤ ∑ _x : ArtinGaloisNs1314 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureConeNs20.log_le_of_zmod_lem_12 (J x) hX).trans hR.env.log_le_fld_74
    _ = Θ * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem convex_measure_eq_lem_3796 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) :
    coreArithmeticDef_414 (ConvexMeasureNs1988.smul c y) = c * coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs with h
  · exact convex_measure_eq_lem_6884 _ _
  · simp

theorem convex_measure_le_lem_2452 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) : 0 ≤ coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs
  · exact convex_measure_eq_zero_lem_728 _
  · exact le_refl _

theorem convex_measure_prop_lem_410 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q artinGaloisDef_686 : ℕ} [NeZero q]
    [NeZero artinGaloisDef_686] (v : Fin 3) (P : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) :
    coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) artinGaloisDef_686 P) ≤ coreArithmeticDef_414 P := by
  unfold convex_measure_eq_lem_6218
  rw [convex_measure_eq_lem_3796]
  have h1 := CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 (q' := fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) (some (primeDef_168 v)) (2 * r : ℝ≥0)
    (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) P)
  rw [convex_measure_eq_lem_3796] at h1
  by_cases hρ : (convexMeasureDef_276 β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact convex_measure_le_lem_2452 _
  · calc ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * coreArithmeticDef_414 _ ≤ ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((convexMeasureDef_276 β r : ℝ≥0) * coreArithmeticDef_414 P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = coreArithmeticDef_414 P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem sum_le_of_zmod_lem_54 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, ConvexMeasureNs1988 w (ZMod (q x))) (b : σ → ℝ) (polynomial_rings_eq_lem_496 : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : towerBound → ZMod (q x)), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((F x).Y X) ^ 2 ≤ b x) :
    coreArithmeticDef_414 (ConvexMeasureNs1988.coreArithmeticDef_34 F) ^ 2 ≤ ∑ x, b x := by
  have h_step_hyp_14068 : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => polynomial_rings_eq_lem_496 x
  unfold coreArithmeticDef_414
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hx hx
    show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using h_step_hyp_14068

theorem convex_measure_le_lem_1448 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_step_hyp_54196 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_hyp_54196 (by norm_num)

theorem convex_measure_le_lem_4324 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ sumIntegralDef n a b := by
  unfold sumIntegralDef
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end ConvexMeasureNs1476

open ConvexMeasureNs1476 in
theorem polynomial_rings_prop_of_finrank_lem : IsConvexMeasureExistsPred32 := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_55798 Q₂ Q q₁ artinGaloisDef_686 _ _ _ _ _ hN hR h_le_hyp_8790 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_540 h_lt_hyp_74 h_mem_hyp_1610
    J₂ ζ hζ v A B' Z hU
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := convex_measure_le_lem_1448 val_fld_5822 (le_refl _) hR.env.prop_fld_1010
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_49246
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_hyp_9926 := convex_measure_prop_lem_1508 hR J₂
  obtain ⟨hA, h_step_hyp_11636, -⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨hB', IsConvexMeasureExistsPred82, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_11636
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.tot_deg_le_lem_36
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) val_fld_2864.le
    rwa [inv_mul_cancel₀ val_fld_2864.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  set G := ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
    ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) with h_step_hyp_24394
  have h_sum_hyp_240 : ∀ t : ℝ, ∑ x : ArtinGaloisNs1314 Φ β r, (sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
      ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_hyp_13836 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ prop_fld_1538
  refine ⟨?_, ?_, ?_⟩
  · rw [← matrix_linear_exists_lem_1344 _ A hA]
    refine le_trans (pow_le_pow_left₀ (convex_measure_le_lem_2452 _) (convex_measure_prop_lem_410 v _) 2) ?_
    refine le_trans (sum_le_of_zmod_lem_54 (fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)
      (fun x => sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (convex_measure_le_lem_4324 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).abs_le_of_zmod_lem w hX)).2)) ?_
    rw [h_sum_hyp_240]
    nlinarith
  · rw [← matrix_linear_exists_lem_1344 _ Z IsConvexMeasureExistsPred82]
    refine le_trans (pow_le_pow_left₀ (convex_measure_le_lem_2452 _) (convex_measure_prop_lem_410 v _) 2) ?_
    refine le_trans (sum_le_of_zmod_lem_54 (fun x => (ζ x).toConvexMeasureNs1988)
      (fun x => sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) +
        1 / sc.T) (fun x => add_nonneg (convex_measure_le_lem_4324 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).finrank_abs_zmod_eq_lem _ hX)).2)) ?_
    rw [h_sum_hyp_240]
    have h_ideal_le_hyp_20 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
    nlinarith
  · have h1 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hB'.1
    rw [MatrixLinearNs1134.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_540.trans hR.prop_fld_1702
    have h2 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ prop_fld_1538
    nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
