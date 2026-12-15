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

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

private theorem convex_measure_eq_lem_4512 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) :
    coreArithmeticDef_414 (ConvexMeasureNs1988.smul c y) = c * coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs with h
  · exact convex_measure_eq_lem_6884 _ _
  · simp

private theorem card_sum_le_lem_42 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) : 0 ≤ coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs
  · exact convex_measure_eq_zero_lem_728 _
  · exact le_refl _

private theorem card_sum_le_lem_168 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodLogZmodStruct w sc q (a x)) (hζ : ∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) :
    coreArithmeticDef_414 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988) ^ 2 ≤
      ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_14068 : 0 ≤ ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => convex_measure_le_lem_310 _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold coreArithmeticDef_414
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toConvexMeasureNs1988.Y fun o => h.choose o x).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (fun o => h.choose o x) ((ζ x).toConvexMeasureNs1988.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toConvexMeasureNs1988.mean _ (hU x), (ζ x).toConvexMeasureNs1988.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hx hx
    have hper : ∀ x, norm_integral_eq_of_measurable_lem ((ζ x).toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2 ≤ sumIntegralDef sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).finrank_abs_zmod_eq_lem _ (hU x)
        linarith [(abs_le.mp this).2]
    show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun x => (ζ x).toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm_integral_eq_of_measurable_lem ((ζ x).toConvexMeasureNs1988.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (sumIntegralDef sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, sumIntegralDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using h_step_hyp_14068

theorem convex_measure_prop_lem_602 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ artinGaloisDef_686 : ℕ} [NeZero q₁] [NeZero artinGaloisDef_686]
    (ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) (hζ : ∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x))
    (v : Fin 3) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z) ^ 2 ≤
      ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) +
        (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) / sc.T := by
  rw [← matrix_linear_exists_lem_1344 _ Z IsConvexMeasureExistsPred82]
  set P := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988 with hP
  have hle : coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) artinGaloisDef_686 P) ≤ coreArithmeticDef_414 P := by
    unfold convex_measure_eq_lem_6218
    rw [convex_measure_eq_lem_4512]
    have h1 := CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 (q' := fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) P)
    rw [convex_measure_eq_lem_4512] at h1
    by_cases hρ : (convexMeasureDef_276 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact card_sum_le_lem_42 _
    · calc ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * coreArithmeticDef_414 _ ≤ ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((convexMeasureDef_276 β r : ℝ≥0) * coreArithmeticDef_414 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = coreArithmeticDef_414 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := card_sum_le_lem_42 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) artinGaloisDef_686 P)
  calc coreArithmeticDef_414 (convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 P) ^ 2 ≤ coreArithmeticDef_414 P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := card_sum_le_lem_168 ζ hζ

def IsConvexMeasureExistsPred48 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
        ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) - C * ConvexMeasureNs1482.tendstoDef sc 5 ≤ norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))

theorem convex_measure_le_lem_3004 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ sumIntegralDef n a b := by
  unfold sumIntegralDef
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem convex_measure_le_lem_3698 {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with core_arithmetic_eq_lem_4516 | core_arithmetic_eq_lem_4516
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem combinatorics_graph_le_lem_2124 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_eq_hyp_4022 : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) h_eq_hyp_4022 (by norm_num)

theorem convex_measure_le_lem_1850 {Θ : ℝ} {sc : CoreArithmeticNs3364} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h1 := combinatorics_graph_le_lem_2124 hT hc hΘ
  unfold ConvexMeasureNs1482.tendstoDef
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  rw [e, Real.rpow_add val_fld_2864]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg val_fld_2864.le _)

def IsConvexMeasureExistsPred70 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
        ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) - C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2

theorem convex_measure_prop_lem_256 {c : ℕ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 : ℕ} [NeZero MatrixLinearNs900]
    (hR : ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0)
    (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) :
    (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) ≤ Θ * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := AnalyticZeroFree.MatrixLinearNs1712.zmod_exists_lem_12 MatrixLinearNs900 MatrixLinearNs900
  have hX : MatrixLinearNs1134 X := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.computable_eq_lem_10 hXY
  calc (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) ≤ ∑ _x : ArtinGaloisNs1314 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureConeNs20.log_le_of_zmod_lem_12 (J x) hX).trans hR.env.log_le_fld_74
    _ = Θ * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem convex_measure_eq_lem_1534 (h₁ : IsConvexMeasureExistsPred48) : IsConvexMeasureExistsPred70 := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 hq₁ hQ hY hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hQ₁ : sc.T ^ C₁ * (artinGaloisDef_686 : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ h_le_hyp_8790 hq₁ hQ₁ hY hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946 J v B' Z hU
  have hB := convex_measure_prop_lem_256 hR J
  set N : ℝ := (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) with h_step_hyp_57466
  set x : ℝ := norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) with h_step_hyp_6264
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with hM
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.val_fld_5334
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith) _
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := sq_nonneg _
  have h_step_hyp_17510 : Θ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 :=
    convex_measure_le_lem_1850 (le_max_right _ _) hR.env.prop_fld_1010
  have h_le_hyp_344 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
    have := convex_measure_le_lem_1850 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact val_fld_5822)
    simpa using this
  have val_fld_4070 : 0 ≤ N := by
    rw [h_step_hyp_57466]; exact Finset.sum_nonneg fun _ _ => convex_measure_le_lem_3004 _ _ _
  have hs := convex_measure_le_lem_3698 (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) h_le_hyp_5278)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt val_fld_4070] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (ArtinGaloisNs1314 Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have h_eq_hyp_322 : 2 * Real.sqrt N * (|C₁| * ConvexMeasureNs1482.tendstoDef sc 5) ≤ K * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * ConvexMeasureNs1482.tendstoDef sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) h_le_hyp_5278)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * ConvexMeasureNs1482.tendstoDef sc 5) =
        2 * |C₁| * M * (ConvexMeasureNs1482.tendstoDef sc 5 + Θ * ConvexMeasureNs1482.tendstoDef sc 5) := by ring
    have h5 : 2 * |C₁| * M * (ConvexMeasureNs1482.tendstoDef sc 5 + Θ * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 2 * |C₁| * M * (2 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have core_arithmetic_eq_lem_23628 : 2 * |C₁| * M * (2 * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2) = K * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M ≤ max C₁ K * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) h_exp_le_hyp_48) prop_fld_1538
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198
