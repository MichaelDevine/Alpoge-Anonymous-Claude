module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20
public import Proofs.ArtinGalois.ArtinGaloisNs3054ArtinGaloisLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_3100 (E : SchemesCurvesNs564 L) {m q : ℕ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1154 m a q) :
    ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩

theorem card_le_lem_804 (E : SchemesCurvesNs564 L) {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a) :
    sumDef_634 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold sumDef_634
  calc ∑ τ, sumIntegralDef m (a τ) (a τ) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => convex_measure_le_of_measurable_lem_44 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_exp_le_lem_84 : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have h_dvd_hyp_98 : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h_eq_hyp_32 : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (h_dvd_hyp_98 ▸ h5) h1
  norm_num at h_eq_hyp_32

theorem polynomial_rings_le_lem_918 {d : ℕ} {m x Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have h_diff_hyp : 0 < Z := by linarith
  set t := Real.log Z with ht
  have h_eq_hyp_2662 : Real.exp t = Z := Real.exp_log h_diff_hyp
  have hxt : x ≤ t := (Real.le_log_iff_exp_le h_diff_hyp).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have matrix_linear_prop_lem_1010 : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le h_diff_hyp]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [h_eq_hyp_2662] at this
    simpa [Nat.factorial] using this
  have polynomial_rings_eq_lem_2624 : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have h_mem_hyp_1610 := log_exp_le_lem_84
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have h_mem_hyp_1130 : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have h_step_hyp_62312 : 0 ≤ (d : ℝ) * x := mul_nonneg core_arithmetic_exists_lem_828 hx0
  nlinarith

theorem artin_galois_le_lem_2974 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have core_arithmetic_prop_lem_2528 := artin_galois_prop_lem_3100 E hF
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := hE.1
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) norm_le_lem_26 core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hF.2.2.2.2 hX
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 norm_le_lem_26
    have hpos : 0 < E.sc.T ^ E.matrixDef_284 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := card_le_lem_804 E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have h_step_hyp_29356 : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) h_step_hyp_29356 _) E.pow_le
  have h_le_hyp_7728 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.val_fld_6058.le
  have hfin := polynomial_rings_le_lem_918 E.prop_fld_1142 hd h_le_hyp_7728 E.exp_le_of_log_lem_10 (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem card_le_lem_878 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      (∀ i, MatrixLinearNs1134 (X i)) → norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := artin_galois_le_lem_2974 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have h_diff_hyp : 0 ≤ E.Z := by linarith [E.prop_fld_1142]
  have hi : ∀ i, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) h_diff_hyp two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a q X) ≤ ∑ i, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) :=
        AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054.sum_le_lem_1500 E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν h_diff_hyp
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem log_card_eq_lem_40 (E : SchemesCurvesNs564 L) {Γ : Type} [Fintype Γ] (V : towerBound → Γ) (hV : MatrixLinearNs1134 V) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [convex_measure_eq_lem_5852 hV.1, MatrixLinearNs1134.H hV]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
