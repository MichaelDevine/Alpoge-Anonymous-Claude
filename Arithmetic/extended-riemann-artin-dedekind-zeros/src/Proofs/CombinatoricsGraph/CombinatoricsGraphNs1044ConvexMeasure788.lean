module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CombinatoricsGraphNs1044

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def convexMeasureDef_788 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.ConvexMeasureNs1206 sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).eqv
  mean := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).mean
  fix := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).fix
  approx X hX := w.convex_measure_prop_lem_1710 (J.approx X hX) hc (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    show dist (c • w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.combinatorics_graph_eq_of_prime_zmod_lem_6 P J.convex_measure_eq_lem_2594 c hE.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  convex_measure_eq_lem_2594 := J.convex_measure_eq_lem_2594.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  log_le_fld_12 := J.log_le_fld_12

theorem combinatorics_graph_eq_lem_2196 (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, ConvexMeasureNs1988 w (Γ α))
    (X : towerBound → ∀ α, Γ α) : (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul c (F α)).Y X := by
  show c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => X o α) =
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold core_arithmetic_prop_lem_1546
  induction (Finset.univ : Finset σ).toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

theorem sqrt_card_sum_eq_lem_2 (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem combinatorics_graph_le_lem_1508 (hT : IsTendstoEqPred20 sc) : 3 * tendstoDef sc 2 + tendstoDef sc 3 ≤ tendstoDef sc 4 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_prime_mem_hyp_6 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h23 : tendstoDef sc 2 ≤ tendstoDef sc 3 := by
    unfold tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_50432 : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) val_fld_2864
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have matrix_linear_eq_lem_662 : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← matrix_linear_eq_lem_662]
    exact Real.rpow_le_rpow (by positivity) h_step_hyp_50432 (by norm_num)
  have hsplit : tendstoDef sc 3 = tendstoDef sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold tendstoDef
    rw [← Real.rpow_neg h_prime_mem_hyp_6.le, ← Real.rpow_add h_prime_mem_hyp_6]
    norm_num
  have h_ne_zero_hyp_668 : (0 : ℝ) < tendstoDef sc 4 := by unfold tendstoDef; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : tendstoDef sc 3 ≤ tendstoDef sc 4 / 4 := by
    rw [hsplit]
    calc tendstoDef sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ tendstoDef sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv h_ne_zero_hyp_668.le
      _ = tendstoDef sc 4 / 4 := by ring
  linarith

theorem combinatorics_graph_prop_of_log_card_lem_4 {a : σ → ℕ → ℝ → ℝ≥0} (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    (hζ' : ∀ α, AbsZmodStruct2 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α))
    (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (h_step_hyp_59056 : ∀ α, w.ConvexMeasureNs1206 sc (q' α) (a α)) :
    MatrixLinearExpansionNs (IsZmodZmodPropPred24 (1 / 2) q' (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)))
      (tendstoDef sc 4 * √(Fintype.card σ)) := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_prime_mem_hyp_6 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have h_le_hyp_8732 : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have h_card_hyp_30 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) val_fld_2864
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have complex_analytic_lt_lem_12 : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have h_step_hyp_41914 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => convexMeasureDef_788 (_J α) _ hc1
  have h_step_hyp_31954 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    complex_analytic_lt_lem_12 α ▸ convexMeasureDef_788 (_J α) _ h_le_hyp_8732
  have h_step_hyp_54344 : ∀ α, w.ConvexMeasureNs1206 sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => convexMeasureDef_788 (h_step_hyp_23598 α) _ hc1
  have h_step_hyp_33636 : ∀ α, w.ConvexMeasureNs1206 sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    complex_analytic_lt_lem_12 α ▸ convexMeasureDef_788 (h_step_hyp_23598 α) _ h_le_hyp_8732
  have h_step_hyp_28578 : ∀ α, w.ConvexMeasureNs1206 sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => convexMeasureDef_788 (h_step_hyp_59056 α) _ hc1
  have h_step_hyp_52404 : ∀ α, w.ConvexMeasureNs1206 sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    complex_analytic_lt_lem_12 α ▸ convexMeasureDef_788 (h_step_hyp_59056 α) _ h_le_hyp_8732
  have h_step_hyp_4534 : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) (hQ α)
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1524) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_hyp_4534 α)) (h_step_hyp_55370 α)
  have h_step_hyp_14350 : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_hyp_25678 α)) (hlq α)
  have h_step_hyp_44270 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (h_step_hyp_25678 α) (by positivity)) (hQ α)
  choose h_step_hyp_54080 _ h_le_hyp_6502 using fun α => convex_measure_eq_of_log_lem_16 hT (hlq α) (h_step_hyp_54344 α)
  choose h_step_hyp_48118 _ h_mem_hyp_3952 using fun α => convex_measure_eq_of_log_lem_16 hT (hlq α) (h_step_hyp_33636 α)
  choose h_step_hyp_3414 _ h_step_hyp_18236 using fun α => convex_measure_eq_of_log_lem_16 hT (h_step_hyp_14350 α) (h_step_hyp_28578 α)
  choose h_step_hyp_28566 _ h_step_hyp_60424 using fun α => convex_measure_eq_of_log_lem_16 hT (h_step_hyp_14350 α) (h_step_hyp_52404 α)
  have hA := fun α => convex_measure_prop_of_log_lem_18 (1 / 2) (hQ α) (h_step_hyp_55370 α) hT (_J α) (h_step_hyp_41914 α) (h_step_hyp_31954 α) (h_mem_hyp_3952 α) (hζ α) (h_le_hyp_6502 α)
  have hA' := fun α => convex_measure_prop_of_log_lem_18 (1 / 2) (h_step_hyp_44270 α) (h_step_hyp_55370 α) hT (_J α) (h_step_hyp_41914 α) (h_step_hyp_31954 α) (h_step_hyp_60424 α) (hζ' α) (h_step_hyp_18236 α)
  have h_lt_hyp_302 : 0 ≤ tendstoDef sc 2 := by unfold tendstoDef; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * tendstoDef sc 2 with val_fld_1674
  have h_ne_zero_hyp_1118 : 0 ≤ E2 := by rw [val_fld_1674, hc]; positivity
  have h_step_hyp_24758 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (1 / 2) (ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54080 α).toConvexMeasureNs1988)
      (E2 * √(Fintype.card σ)) := by
    have h := PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrt_card_sum_eq_lem_2 E2 h_ne_zero_hyp_1118] at h
  have h_step_hyp_53636 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (1 / 2) (ζ' α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_3414 α).toConvexMeasureNs1988)
      (E2 * √(Fintype.card σ)) := by
    have h := PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrt_card_sum_eq_lem_2 E2 h_ne_zero_hyp_1118] at h
  have hB := convex_measure_prop_of_log_card_lem_6 (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) h_card_hyp_30 hc1 hT hσ h_step_hyp_54080 h_step_hyp_3414 h_le_hyp_6502 h_step_hyp_18236 hq hQ h_step_hyp_55370 h_step_hyp_41914
  have h_step_hyp_47996 : MatrixLinearExpansionNs (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
      (convex_measure_prop_lem_130 (1 / 2) id (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54080 α).toConvexMeasureNs1988)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))).Y X =
        (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X := rfl
    have e2 : (convex_measure_prop_lem_130 (1 / 2) id (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54080 α).toConvexMeasureNs1988)).Y X =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54080 α).toConvexMeasureNs1988).Y X ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := rfl
    rw [e1, e2, convex_measure_eq_lem_5090 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54080 α).toConvexMeasureNs1988).Y X)]
    refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
    rw [dist_self, zero_add, combinatorics_graph_eq_lem_2196]
    exact h_step_hyp_24758 X hX
  intro V hV
  have hV2 : MatrixLinearNs1134 fun o => (V o).2 := convex_measure_eq_lem_7358 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := ConvexMeasureNs1482.MatrixLinearExpansionNs.IsZmodZmodPropPred24 (q' := q') (1 / 2) h_step_hyp_47996 V hV
  have h2 := hB V hV
  have h3 : dist ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_3414 α).toConvexMeasureNs1988)).Y V)
      ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have matrix_linear_eq_lem_9940 : ∀ (y : ConvexMeasureNs1988 w (∀ α, ZMod (q' α))),
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) y).Y V =
          (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2) : ConvexMeasureNs1988 w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940]
    refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
    rw [dist_self, zero_add, combinatorics_graph_eq_lem_2196, dist_comm]
    exact h_step_hyp_53636 _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := combinatorics_graph_le_lem_1508 hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + tendstoDef sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * tendstoDef sc 2 + tendstoDef sc 3) * √(Fintype.card σ) := by rw [val_fld_1674, hc]; ring
    _ ≤ tendstoDef sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CombinatoricsGraphNs1044
