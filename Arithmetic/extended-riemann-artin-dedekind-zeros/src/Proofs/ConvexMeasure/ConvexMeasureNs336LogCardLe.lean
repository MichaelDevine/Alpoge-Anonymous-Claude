module

public import Proofs.ConvexMeasure.FilterExpEq
import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasure1624
import Proofs.ConvexMeasure.FilterMono
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs336

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

section CoreArithmeticNs2644

theorem log_card_le_lem_104 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (MatrixLinearNs796 (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : MatrixLinearNs1586 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]

theorem convex_measure_le_lem_1060 (sc : CoreArithmeticNs3364) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_le_hyp_1528
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_7042 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 3 = u⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [hu, ← Real.rpow_neg val_fld_2864.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have h_step_hyp_31432 : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [h_sum_hyp_8, ← h_step_hyp_7042, div_le_iff₀ (by positivity), hk]
  linarith

theorem convex_measure_prop_lem_946 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : ConvexMeasureNs1216 K Q) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem log_le_lem_1280 {T θ : ℝ} (hT : 100 ≤ T) (h_ne_zero_hyp_2022 : 0 ≤ θ) (h_step_hyp_27948 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_6406 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have matrix_linear_eq_lem_9940 : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
  have h_log_le_hyp_614 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [matrix_linear_eq_lem_9940, Real.log_pow]
    push_cast
    nlinarith
  have h_lt_hyp_906 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [matrix_linear_eq_lem_9940, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) val_fld_6406,
    one_div_le_one_div_of_le val_fld_2864 (by nlinarith), ?_, ?_, h_lt_hyp_906, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) val_fld_2864]
    nlinarith
  · have := mul_le_mul h_step_hyp_27948 hRs h_lt_hyp_906 (by linarith)
    nlinarith
  · have := mul_le_mul h_step_hyp_27948 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem log_sqrt_le_lem_12 {T G h_eq_hyp_4540 h_step_hyp_4424 : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (h_step_hyp_41944 : h_eq_hyp_4540 ≤ 400 * T ^ 3) (h_le_hyp_2080 : 0 ≤ h_eq_hyp_4540)
    (h_le_hyp_12466 : h_step_hyp_4424 ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ h_eq_hyp_4540 ≤ G ^ 30 ∧ h_step_hyp_4424 ≤ G ^ 30 ∧
      G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + h_step_hyp_4424 + 10 ^ 4 * (G ^ 10 + h_eq_hyp_4540 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_le_hyp_64 : (100 : ℝ) ≤ G := by linarith
  have val_fld_5644 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 3
  have h_le_hyp_14242 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
  have val_fld_4290 : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_64 3
  have val_fld_4718 : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) h_le_hyp_64 2
  have h_le_hyp_13034 : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (val_fld_4290.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have h_le_hyp_6550 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_12272 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h_step_hyp_18228 : G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have h_le_hyp_1760 : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_64 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have h_step_hyp_8220 : h_step_hyp_4424 ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    nlinarith
  have h_log_hyp_372 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_log_le_hyp_56 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have h_ne_zero_hyp_2002 : G ^ 10 + h_step_hyp_4424 + 10 ^ 4 * (G ^ 10 + h_eq_hyp_4540 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + h_eq_hyp_4540 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + h_eq_hyp_4540 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) h_log_hyp_372 h_log_le_hyp_56 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_64 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have core_arithmetic_eq_lem_23628 : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have h_le_hyp_10396 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have val_fld_4070 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) h_le_hyp_10396
    exact_mod_cast this
  have h_le_hyp_12420 : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) val_fld_2938]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_64 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have h_le_hyp_506 : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos h_ne_zero_hyp_1506 12]
    nlinarith
  have h_step_hyp_56404 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos h_ne_zero_hyp_1506 12).le]; exact Real.sqrt_le_sqrt h_le_hyp_506
  have h_step_hyp_57098 : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    h_step_hyp_56404.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have polynomial_rings_eq_lem_1442 : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ polynomial_rings_eq_lem_1442 val_fld_2864]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + h_eq_hyp_4540 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (h_le_hyp_14242.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num))),
    h_le_hyp_6550, by nlinarith, by linarith, h_step_hyp_18228.trans h_le_hyp_1760, h_ne_zero_hyp_2002, val_fld_4070, h_le_hyp_12420, hq _ h_step_hyp_57098, hq _ h_step_hyp_56404⟩

end CoreArithmeticNs2644

section h_step_hyp_9736

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W)

theorem convex_measure_le_lem_862 {Γ : Type} {X : towerBound → Γ} {MatrixLinearNs2220 : WittSubspaceNs122} (hB : MatrixLinearNs2220.Is X) (θ : ℝ≥0) {q : ConvexMeasureNs406 CombinatoricsGraphNs16} (hq : q.CombinatoricsGraphNs34)
    (hneg : MatrixLinearNs2220.mvpoly_poly_eq_lem_14 c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : ConvexMeasureConeNs2 X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.convexMeasureDef_4 (absDef_484 X z)) ≤ dist μ (c.convexMeasureDef_4 z) + δ₂)
    (y : c.W'.M.F) (hy : ConvexMeasureNs956 y) :
    dist μ' (c.convexMeasureDef_4 (core_arithmetic_prop_lem_2 c.W' θ y)) ≤ 3 * dist a (c.convexMeasureDef_4 y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.core_arithmetic_eq_lem_236
  set y' := absDef_484 X y with hy'
  have h_val_hyp_268 : ConvexMeasureConeNs2 X y' := ConvexMeasureNs1308.convex_measure_le_lem_1530 X y
  have h_ne_hyp_210 : c.convexMeasureDef_4 y' = absDef_484 X (c.convexMeasureDef_4 y) := AnalyticZeroFree.convex_measure_eq_lem_6622 c hloc y
  have hda : dist a (c.convexMeasureDef_4 y') ≤ dist a (c.convexMeasureDef_4 y) := by
    have hl := (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 X).2)).dist_le_mul a (c.convexMeasureDef_4 y)
    have hpa : absDef_484 X a = a := ConvexMeasureNs1308.convex_measure_eq_lem_4636 ha
    rw [h_ne_hyp_210]
    calc dist a (absDef_484 X (c.convexMeasureDef_4 y)) = dist (absDef_484 X a) (absDef_484 X (c.convexMeasureDef_4 y)) := by rw [hpa]
      _ ≤ dist a (c.convexMeasureDef_4 y) := by simpa [absDef_484] using hl
  have h_step_hyp_19990 : dist y' y ≤ 2 * dist a (c.convexMeasureDef_4 y) := by
    rw [← c.convex_measure_eq_lem_1636.dist_eq]
    have := dist_triangle (c.convexMeasureDef_4 y') a (c.convexMeasureDef_4 y)
    rw [dist_comm (c.convexMeasureDef_4 y') a] at this
    linarith
  have h_step_hyp_56646 : core_arithmetic_prop_lem_2 c.W' θ y' = absDef_484 X (y' ⊞₂ θ • c.W'.F q) := by
    rw [abs_le_lem_1736 hB h_val_hyp_268 θ, hneg]
  have hz : c.convexMeasureDef_4 (y' ⊞₂ θ • c.W'.F q) = c.convexMeasureDef_4 y' ⊞₂ θ • W.F q := by
    rw [c.convex_measure_eq_lem_510, c.convex_measure_eq_zero_lem_566]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.convexMeasureDef_4 (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.convexMeasureDef_4 y) + θ * δ) := by
    rw [hz]
    have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 ρ (θ • σ) (c.convexMeasureDef_4 y') (θ • W.F q)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at hb
    have hρ := dist_triangle ρ a (c.convexMeasureDef_4 y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.convexMeasureDef_4 y' ⊞₂ θ • W.F q)]
  have core_arithmetic_exists_lem_630 := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← h_step_hyp_56646] at core_arithmetic_exists_lem_630
  have hlip : dist (core_arithmetic_prop_lem_2 c.W' θ y') (core_arithmetic_prop_lem_2 c.W' θ y) ≤ dist y' y := convex_measure_le_lem_2350 (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 h_val_hyp_268 hloc) hy θ
  rw [← c.convex_measure_eq_lem_1636.dist_eq] at hlip
  have core_arithmetic_exists_lem_828 : 0 ≤ dist a (c.convexMeasureDef_4 y) := dist_nonneg
  linarith [dist_triangle μ' (c.convexMeasureDef_4 (core_arithmetic_prop_lem_2 c.W' θ y')) (c.convexMeasureDef_4 (core_arithmetic_prop_lem_2 c.W' θ y))]

end h_step_hyp_9736

section CombinatoricsGraphNs232

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_card_lem_20 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {Γ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X)
    {x : w.A.M.F} (hx : ConvexMeasureConeNs2 X x) {T G : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (h_le_hyp_1774 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (h_step_hyp_27948 : (θ : ℝ) ≤ 5 * T) :
    ω.ConvexMeasureNs2124 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, ConvexMeasureNs956 y →
      dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x)) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' θ y)) ≤
        3 * dist (w.A.primeDef_126 P x) ((w.core P).convexMeasureDef_4 y) + 270 / T := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : MatrixLinearNs370.Indep X (fun _ : towerBound => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1278 (A := fun ω => (fun _ : towerBound => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hX hind
  have h_step_hyp_15458 : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3806 MatrixLinearNs2220.I).move MatrixLinearNs2220.g.2
  have h_step_hyp_35460 : ∀ {K' : Type} [Field K'] (W : ConvexMeasureNs210 K'),
      MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W = W.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1) := by
    intro K' _ W
    rw [WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_424]
    exact convex_measure_eq_lem_3964 MatrixLinearNs2220.g (convex_measure_eq_lem_3806 MatrixLinearNs2220.I)
  have h_eq_hyp_4572 : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x =
      absDef_484 X (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) := by
    rw [abs_le_lem_1736 h_sum_hyp_130 hx θ, h_step_hyp_35460]
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ T := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ^ 2 ≤ T ^ 2 := by
      rw [convex_measure_eq_lem_5852 hX.1, MatrixLinearNs1134.H hX]; exact hcard
    nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)]
  have hnN : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
    have ho : MatrixLinearNs2220.top w.A.toConvexMeasureNs210 ⊞₂ MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) MatrixLinearNs2220
    have e := convex_measure_le_lem_3588 (MatrixLinearNs2220.top w.A.toConvexMeasureNs210) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
    rw [ho] at e
    have e2 := convex_measure_le_lem_3588 (0 : w.A.M.F) (MatrixLinearNs2220.top w.A.toConvexMeasureNs210)
    rw [convex_measure_eq_lem_2438] at e2
    rw [← e, dist_comm, e2, WittSubspaceNs122.Is.top h_sum_hyp_130]
  obtain ⟨prop_fld_1244, hδ1, h_mem_hyp_3950, h_step_hyp_50992, h_step_hyp_41944, h_lt_hyp_906, h_le_hyp_12466⟩ := log_le_lem_1280 hT h_ne_zero_hyp_2022 h_step_hyp_27948
  obtain ⟨s, hs, artin_galois_eq_lem_3870, hsP⟩ := prime_le_of_log_lem_2 w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_15458 (σ := T) (by linarith) prop_fld_1244 (by linarith)
    (by rw [← h_step_hyp_35460, hnN]; exact h_ne_zero_hyp_980)
  have hθs := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs θ
  obtain ⟨h_le_hyp_1344, h_le_hyp_11772, h_le_hyp_6550, h_step_hyp_22260, h_step_hyp_9572, h_step_hyp_57676, h_ne_zero_hyp_2002, val_fld_4070, h_le_hyp_12420, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ :=
    log_sqrt_le_lem_12 hT h_step_hyp_47444 h_step_hyp_41944 (mul_nonneg h_ne_zero_hyp_2022 h_lt_hyp_906) h_le_hyp_12466
  have h_step_hyp_9042 : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hΛ
  have h_le_hyp_11292 : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, h_mem_hyp_1978⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω h_le_hyp_1344 h_le_hyp_11772 (by linarith) h_le_hyp_6550 h_step_hyp_22260 h_le_hyp_6550 h_step_hyp_9572 h_step_hyp_9042 hr₀ hθs
  obtain ⟨u', hu', h_step_hyp_11064, h_step_hyp_18072⟩ := w.convex_measure_prop_of_log_sqrt_lem_2 ω h_le_hyp_1344 h_le_hyp_11772 (by linarith) h_step_hyp_57676 h_ne_zero_hyp_2002 hX.1 hu
    val_fld_4070 h_le_hyp_12420 (σ := 1 / 32) (by norm_num) (by norm_num) h_le_hyp_11292
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_mem_hyp_1978 h_step_hyp_18072) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, h_coeff_eq_hyp_48⟩ := hP
  intro y hy
  have hw : dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [h_eq_hyp_4572]
    have hl := (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) u
    have hl' : dist (absDef_484 X (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1))) (absDef_484 X u) ≤
        dist (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) u := by simpa [absDef_484] using hl
    have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 x (θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) r₀ (θ • s)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at hb
    have hs' : dist (w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact artin_galois_eq_lem_3870
    have h_eq_hyp_7122 := mul_le_mul_of_nonneg_left hs' h_ne_zero_hyp_2022
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (absDef_484 X (x ⊞₂ θ • w.A.toConvexMeasureNs210.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ MatrixLinearNs2220.I).move MatrixLinearNs2220.g.1))) (absDef_484 X u) u'
    rw [dist_comm r₀ x] at h_le_hyp_1774
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (absDef_484 X u) u'] at *
    linarith
  have h_step_hyp_26672 : dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x)) (w.A.primeDef_126 P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (convex_measure_le_lem_2554 P _ _).trans hw
  have ha : ConvexMeasureConeNs2 X (w.A.primeDef_126 P x) := by
    intro g hg
    rw [← convex_measure_eq_lem_3732, hx g hg]
  have h1 : dist (w.A.primeDef_126 P u) (w.A.primeDef_126 P r₀ ⊞₂ θ • w.A.primeDef_126 P s) ≤ (1 / T ^ 2) := by
    rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]; exact hb1
  have h2 : dist (w.A.primeDef_126 P r₀) (w.A.primeDef_126 P x) ≤ 100 / T := (convex_measure_le_lem_2554 P r₀ x).trans h_le_hyp_1774
  have hc := convex_measure_le_lem_862 (w.core P) h_sum_hyp_130 θ h_step_hyp_15458 (h_step_hyp_35460 _) ha h1 h2 (hsP P) h_coeff_eq_hyp_48 y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have h_step_hyp_40334 : 100 / T = 100 * (1 / T) := by ring
  have h_step_hyp_52196 : 270 / T = 270 * (1 / T) := by ring
  have h_step_hyp_42338 : 4 / T = 4 * (1 / T) := by ring
  have h_step_hyp_292 : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.primeDef_126 P (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ x)) (w.A.primeDef_126 P u')
    ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' θ y))]

end CombinatoricsGraphNs232

theorem log_le_lem_68 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, ConvexMeasureNs956 y →
        dist (w.A.primeDef_126 P ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B)) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.primeDef_126 P ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).Y B)) ((w.core P).convexMeasureDef_4 y) + ConvexMeasureNs1482.tendstoDef sc 3 := by
  obtain ⟨c₁, hc₁⟩ := ArtinDedekindLSeries.Filter.ConvexMeasureNs1508.log_le_lem_1194
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS R' hR1 h_le_hyp_668 sc' h_exp_le_hyp_114 hω hT hG hn Q' _ hQ h_log_hyp_64 K B hB
  have h_le_hyp_3768 : 270 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 3 := convex_measure_le_lem_1060 sc hE.polynomial_rings_exists_lem_300.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.prop_fld_1558
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
  have h_eq_hyp_7168 : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hS.prop_fld_538
  obtain ⟨⟨⟨-, -⟩, -, h_le_hyp_7728, h_step_hyp_55652, -⟩, -, -, -⟩ := id hE
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_mem_hyp_1064 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h_le_hyp_2834 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_le_hyp_7728
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ val_fld_1420).trans hS.prop_fld_540
    exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058.le; positivity)
  have h_le_hyp_1090 : sc'.T ≤ ϖ := by
    rw [hT, hS.val_fld_4342]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_le_hyp_4038 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.val_fld_4342]
    have h_ne_zero_hyp_1696 : 0 ≤ g.β := g.val_fld_5168.le
    nlinarith
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T := h_eq_hyp_7168 3 (by omega)
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (h_exp_le_hyp_114.mono (by omega)) Θ hΘ (by rw [hT]; exact h_eq_hyp_7168 c₁ (by omega)) κ m hS.prop_fld_1336
    h_le_hyp_6188 hS.val_fld_5624 ϖ R' h_le_hyp_1090 h_le_hyp_4038 (by rw [hG]; exact hR1) (by rw [hG]; exact h_le_hyp_668) Q'
    (by rw [hT]; exact convex_measure_prop_lem_946 (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) hQ) (by rw [hT]; exact h_log_hyp_64)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, h_le_hyp_1774⟩ := hx
  have hfix := (convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (MatrixLinearNs796 (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (log_card_le_lem_104 (κ := κ) (L := sc.T) Q' fun i => (h_log_hyp_64 i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have h_eq_hyp_8132 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans hΛ
  have h_step_hyp_27948 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have h_norm_lt_hyp_26 := convex_measure_prop_of_log_card_lem_20 w sc.ω hB hfix h_le_hyp_13692 h_step_hyp_47444 h_eq_hyp_8132 hcard hr₀ h_le_hyp_1774 (5 * (m : ℝ≥0)) h_step_hyp_27948
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_norm_lt_hyp_26 le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (convexMeasureDef_418 (κ := κ) ϖ R' K).Y B =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (5 * (m : ℝ≥0)) ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs336
