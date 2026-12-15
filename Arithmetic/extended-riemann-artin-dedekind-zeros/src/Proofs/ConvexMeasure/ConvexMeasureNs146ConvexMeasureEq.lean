module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1198AbsLe1790
public import Proofs.ConvexMeasure.ConvexMeasureNs1198ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

namespace ConvexMeasureNs1800

theorem convex_measure_eq_lem_2230 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) :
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

theorem card_sum_le_lem_90 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.ConvexMeasureNs1206 sc q (a x)) :
    coreArithmeticDef_414 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988) ^ 2 ≤
      ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.polynomial_rings_lt_lem_40
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_14068 : 0 ≤ ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => convex_measure_le_lem_310 _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold coreArithmeticDef_414
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => h.choose o x).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (fun o => h.choose o x) ((J x).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (hU x), (J x).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hx hx
    have hper : ∀ x, norm_integral_eq_of_measurable_lem ((J x).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2 ≤
        sumIntegralDef sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J x) (hU x))).2
      change norm_integral_eq_of_measurable_lem ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm_integral_eq_of_measurable_lem ((J x).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (sumIntegralDef sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using h_step_hyp_14068

theorem card_sum_le_lem_70 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc q (a x))
    (v : Node2) (X : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 v Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) ^ 2 ≤
      ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← matrix_linear_exists_lem_1344 _ X hX]
  set P := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988 with hP
  have hle : coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) v Q P) ≤ coreArithmeticDef_414 P := by
    unfold convex_measure_eq_lem_6218
    rw [convex_measure_eq_lem_2230]
    have h1 := CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) v (2 * r : ℝ≥0)
      (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) P)
    rw [convex_measure_eq_lem_2230] at h1
    by_cases hρ : (convexMeasureDef_276 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact convex_measure_le_lem_2452 _
    · calc ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * coreArithmeticDef_414 _ ≤ ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((convexMeasureDef_276 β r : ℝ≥0) * coreArithmeticDef_414 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = coreArithmeticDef_414 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc coreArithmeticDef_414 (convex_measure_eq_lem_6218 v Q P) ^ 2 ≤ coreArithmeticDef_414 P ^ 2 := pow_le_pow_left₀ (convex_measure_le_lem_2452 _) hle 2
    _ ≤ _ := card_sum_le_lem_90 J

theorem convex_measure_le_lem_3212 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 100 * sc.e * sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := mvpoly_poly_supp_mem_lem_114.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have h3 : ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)

theorem sqrt_le_lem_174 {sc : CoreArithmeticNs3364} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have he1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  calc ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ ConvexMeasureNs1482.tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold ConvexMeasureNs1482.tendstoDef; rw [Real.rpow_add val_fld_2864]
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end ConvexMeasureNs1800

def IsConvexMeasureExistsPred114 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q h_step_hyp_55798 Q₂ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero h_step_hyp_55798] [NeZero Q₂] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_hyp_55798 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 → Real.log h_step_hyp_55798 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), ∀ J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55798 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ (v : Fin 3) (A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)
          (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686), MatrixLinearNs1134 (fun o => (A o, (B' o, Z o))) →
          norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) ^ 2 + C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)

theorem exp_norm_le_of_coeff_deg_lem : IsConvexMeasureExistsPred114 := by
  obtain ⟨c₁, hK⟩ := ConvexMeasureNs1006.convex_measure_prop_of_log_lem_14
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q h_step_hyp_55798 Q₂ artinGaloisDef_686 _ _ _ _ _ hN hR h_le_hyp_8790 h_step_hyp_27704 hY hQ₂ hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314
    J J₂ v A B' Z hU
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := sq_nonneg _
  have h_step_hyp_11636 : MatrixLinearNs1134 fun o => (B' o, Z o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ hU
  have hX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := by
    have h0 := convex_measure_eq_of_zmod_lem_468 (q := fun _ : ArtinGaloisNs1314 Φ β r => Q) h_step_hyp_11636 (fun d α => ((d α).val : ZMod Q))
    exact h0
  have mvpoly_poly_ideal_exists_lem_42 := ConvexMeasureNs1800.card_sum_le_lem_70 J (some (primeDef_168 v)) _ hX
  have h_eq_hyp_2348 := mul_le_mul_of_nonneg_left (ConvexMeasureNs1800.convex_measure_le_lem_3212 mvpoly_poly_supp_mem_lem_114) prop_fld_1538
  have h_ne_zero_hyp_1506 : 0 ≤ ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
      ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) := Finset.sum_nonneg fun _ _ => convex_measure_le_lem_310 _ _ _
  suffices polynomial_rings_le_of_mvpoly_poly_lem_152 : ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
      ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ≤
      norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) ^ 2 +
        8 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) by
    have h_eq_hyp_32 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 =
        ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := mul_comm _ _
    nlinarith [mvpoly_poly_ideal_exists_lem_42, h_eq_hyp_2348, polynomial_rings_le_of_mvpoly_poly_lem_152, h_eq_hyp_32]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
        ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have h1 := ConvexMeasureNs1198.convex_measure_le_lem_466 hN
    unfold convexMeasureDef_276
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have h_log_le_hyp_998 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  obtain ⟨val_fld_1388, h_step_hyp_47996⟩ := hK hN hR₁ h_step_hyp_1076 (by linarith) J₂
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hR.env.polynomial_rings_le_lem_1844
  have val_fld_6406 : 1 ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_hyp_2814 : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_6406
  have h_step_hyp_2524 : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_2814 h_ne_zero_hyp_604]
  have h_mem_hyp_4282 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left h_step_hyp_2524 sc.core_arithmetic_lt_lem_244.le
  have h_le_hyp_10792 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_step_hyp_32994 | h_step_hyp_32994
    · have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_step_hyp_26376 (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.core_arithmetic_lt_lem_244.le (Nat.cast_nonneg _)
      linarith
  have h_log_hyp_336 : Real.log h_step_hyp_55798 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.prop_fld_1702]
  have hA : MatrixLinearNs1134 A := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ hU
  have hl := ConvexMeasureNs1198.convex_measure_prop_of_card_lem_2 hN mvpoly_poly_supp_mem_lem_114 hR.env.prop_fld_500 J₂ val_fld_1388 h_step_hyp_47996 h_step_hyp_27704 h_le_hyp_10792 h_log_hyp_336 v A hA
  have h_lt_hyp_894 : (convexMeasureDef_276 β r : ℝ) ≠ 0 := by positivity
  have hδ : (convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) / (convexMeasureDef_276 β r : ℝ) =
      ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by field_simp
  have h_norm_lt_hyp_10 := ConvexMeasureNs1800.sqrt_le_lem_174 val_fld_5822 hR.env.prop_fld_500
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_step_hyp_21832 : ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := div_le_self h_le_hyp_5278 h_le_hyp_10326
  rw [hδ] at hl
  set G : ℝ := ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
      ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) with h_step_hyp_17858
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  set x₂ : ℝ := norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ x₂ := by linarith
  have hs := ConvexMeasureNs1198.convex_measure_le_lem_3698 (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt h_ne_zero_hyp_1506] at hs
  have hB : G ≤ Θ * M := ConvexMeasureNs1198.convex_measure_prop_lem_256 hR J
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.val_fld_5334
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_step_hyp_22732]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h_step_hyp_17510 : Θ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 :=
    ConvexMeasureNs1198.convex_measure_le_lem_1850 (le_max_right _ _) hR.env.prop_fld_1010
  have h_le_hyp_344 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
    have := ConvexMeasureNs1198.convex_measure_le_lem_1850 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact val_fld_5822)
    simpa using this
  have h_eq_hyp_322 : 2 * Real.sqrt G * (2 * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 8 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * ConvexMeasureNs1482.tendstoDef sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * ConvexMeasureNs1482.tendstoDef sc 5) = 4 * M * (ConvexMeasureNs1482.tendstoDef sc 5 + Θ * ConvexMeasureNs1482.tendstoDef sc 5) := by ring
    have h5 : 4 * M * (ConvexMeasureNs1482.tendstoDef sc 5 + Θ * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 4 * M * (2 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have core_arithmetic_eq_lem_23628 : 4 * M * (2 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2) = 8 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by ring
    linarith
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
