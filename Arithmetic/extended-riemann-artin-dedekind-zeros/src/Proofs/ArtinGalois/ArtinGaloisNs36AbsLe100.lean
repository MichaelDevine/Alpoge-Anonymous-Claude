module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
import Proofs.ArtinGalois.ArtinGaloisNs1408ArtinGaloisLe
import Proofs.ArtinGalois.QuantitativeSmul

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

private theorem abs_le_lem_100 {a a' b b' D MatrixLinearRingNs4 Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h_le_hyp_14330 : 0 ≤ MatrixLinearRingNs4) (h_step_hyp_3686 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : MatrixLinearRingNs4 ≤ D) (h2 : D ≤ MatrixLinearRingNs4 + γ) (h3 : |MatrixLinearRingNs4 - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (h_le_hyp_5952 : MatrixLinearRingNs4 ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨h_lt_hyp_1894, h_eq_hyp_3872⟩ := abs_le.mp hab
  obtain ⟨h_step_hyp_48502, h_step_hyp_37538⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have prop_fld_1538 : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have matrix_linear_eq_lem_9940 : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h_eq_hyp_3380, h_eq_hyp_8098⟩ := abs_le.mp e1
  obtain ⟨artin_galois_ne_zero_lem_184, h_step_hyp_51572⟩ := abs_le.mp e2
  obtain ⟨h_step_hyp_36586, h_eq_hyp_8534⟩ := abs_le.mp matrix_linear_eq_lem_9940
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα prop_fld_1538, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ prop_fld_1538,
    mul_nonneg hγ hγ]

private theorem artin_galois_eq_zero_lem_742 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sd : CoreArithmeticNs3364) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 ∧
      w.ConvexMeasureNs14 (s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (10 * (sd.T / sd.e)) (w.artinGaloisDef_1328 * (sd.T + 1)) (sd.e * sd.T) ∧
      norm_integral_eq_of_measurable_lem (s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sd.T := by
  have he := sd.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sd.T := sd.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : sd.e ≤ 1 / sd.T := sd.tot_deg_le_lem_36
  have h_le_hyp_7270 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ideal_eq_hyp_18; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) h_le_hyp_7270 hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have val_fld_2864 : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) w.finrank_card_le_lem_22
  have hsA := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.smul w hA s
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sd.T := by
    have h2 := convex_measure_eq_lem_5852 (W := w.W) IsConvexMeasureExistsPred82
    have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.W Z)
    nlinarith
  refine ⟨by rw [FilteredRingGrading.integral_le_lem_12, hF0, mul_zero], ?_, ?_⟩
  · refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg prop_fld_2202 (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [convex_measure_eq_lem_6884]
    calc (s : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (convex_measure_eq_zero_lem_728 _) (by norm_num)
      _ = sd.T := one_mul _

private theorem artin_galois_le_lem_198 {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (h_le_hyp_7270 : e * T ≤ 1) (val_fld_4070 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have h_le_hyp_14606 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have h_le_hyp_10528 : N ≤ T * N := by nlinarith
  have h_le_hyp_1242 : 0 ≤ T * N := mul_nonneg (by linarith) val_fld_4070
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem artin_galois_le_lem_320 {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem artin_galois_prop_lem_2174 {sd : CoreArithmeticNs3364} (hc : w.artinGaloisDef_1328 ≤ sd.T) (core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} {x x' : w.W.M.F} (hx : w.ArtinGaloisNs2986 sd a V x)
    (hx' : w.ArtinGaloisNs2986 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : towerBound → Δ} {Z' : towerBound → Δ'}
    (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_lt_hyp_1960 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n), w.IsPrimeZmodPropPred2 P sd.n sd.τ E V →
        dist (w.zmodZmodDef P x) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n), w.IsPrimeZmodPropPred2 P sd.n sd.τ E' V' →
        dist (w.zmodZmodDef P x') (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P x ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) (w.zmodZmodDef P x' ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤
        dist (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, h_step_hyp_48178⟩ := hx
  obtain ⟨-, h_mem_hyp_3418, h_step_hyp_26320⟩ := hx'
  obtain ⟨core_arithmetic_eq_zero_lem_46, hfA, -⟩ := artin_galois_eq_zero_lem_742 w sd IsConvexMeasureExistsPred82 hH hs
  obtain ⟨h_ne_zero_hyp_494, h_step_hyp_39486, -⟩ := artin_galois_eq_zero_lem_742 w sd hZ' h_lt_hyp_1960 hs'
  have he := sd.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sd.T := sd.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sd.T ≤ sd.G := sd.polynomial_rings_le_lem_1844
  have h_ideal_eq_hyp_18 : sd.e ≤ 1 / sd.T := sd.tot_deg_le_lem_36
  have h_le_hyp_7270 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ideal_eq_hyp_18; linarith
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) w.finrank_card_le_lem_22
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have h_poly_hyp_88 : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 h_step_hyp_47444
    linarith
  have h_le_hyp_3164 : 0 ≤ w.artinGaloisDef_1328 * (sd.T + 1) := mul_nonneg prop_fld_2202 (by linarith)
  have hBf : w.artinGaloisDef_1328 * (sd.T + 1) ≤ 3000 * w.artinGaloisDef_1328 * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) prop_fld_2202]
  have hB := ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1408.artin_galois_eq_lem_7672 w sd core_arithmetic_prop_lem_2620 hc hxA h_mem_hyp_3418 core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hfA h_step_hyp_39486 hR1 h_poly_hyp_88 h_le_hyp_3164 hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    ConvexMeasureNs10.ConvexMeasureNs2124.exists sd.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sd.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sd.ω h_step_hyp_48178 h_step_hyp_26320) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.matrix_linear_eq_lem_886 P s (IsMvpolyPolyIdealEqZeroPred12 w.W Z)]
    exact h3
  · rw [← w.matrix_linear_eq_lem_886 P s' (IsMvpolyPolyIdealEqZeroPred12 w.W Z')]
    exact h4

theorem artin_galois_prop_lem_1084 {sd : CoreArithmeticNs3364} (hc : w.artinGaloisDef_1328 ≤ sd.T) (core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} {x x' : w.W.M.F} (hx : w.ArtinGaloisNs2986 sd a V x)
    (hx' : w.ArtinGaloisNs2986 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : towerBound → Δ} {Z' : towerBound → Δ'}
    (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_lt_hyp_1960 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n)), w.IsPrimeZmodPropPred2 P sd.n sd.τ E V ∧
        w.IsPrimeZmodPropPred2 P sd.n sd.τ E' V' ∧
        dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
          ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤ η) :
    dist (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := artin_galois_prop_lem_2174 hc core_arithmetic_prop_lem_2620 hx hx' IsConvexMeasureExistsPred82 hZ' hH h_lt_hyp_1960 hs hs'
  obtain ⟨E, E', hE, h_exp_le_hyp_114, hη⟩ := h P hP
  have mvpoly_poly_eq_lem_1986 : dist (w.zmodZmodDef P x ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ sd.e := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have polynomial_rings_eq_lem_4406 : dist (w.zmodZmodDef P x' ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤ sd.e := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' h_exp_le_hyp_114
  rw [dist_comm] at polynomial_rings_eq_lem_4406 h4
  have t := artin_galois_le_lem_320 (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P x ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
    ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))
    (w.zmodZmodDef P x' ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z'))
  have he := sd.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sd.T := sd.artin_galois_le_lem_1846
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 mvpoly_poly_eq_lem_1986) hη) polynomial_rings_eq_lem_4406) h4)
  linarith

theorem artin_galois_prop_lem_582 {sd : CoreArithmeticNs3364} (hc : w.artinGaloisDef_1328 ≤ sd.T) (core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} {x x' : w.W.M.F} (hx : w.ArtinGaloisNs2986 sd a V x)
    (hx' : w.ArtinGaloisNs2986 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : towerBound → Δ} {Z' : towerBound → Δ'}
    (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_lt_hyp_1960 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : norm_integral_eq_of_measurable_lem x ≤ N) (hN' : norm_integral_eq_of_measurable_lem x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n)), w.IsPrimeZmodPropPred2 P sd.n sd.τ E V ∧
        w.IsPrimeZmodPropPred2 P sd.n sd.τ E' V' ∧
        η₁ ≤ tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
          ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ∧
        tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
          ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ tensorLiouvilleDef_126 (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') ∧
      tensorLiouvilleDef_126 (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := artin_galois_prop_lem_2174 hc core_arithmetic_prop_lem_2620 hx hx' IsConvexMeasureExistsPred82 hZ' hH h_lt_hyp_1960 hs hs'
  obtain ⟨E, E', hE, h_exp_le_hyp_114, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
  have he := sd.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sd.T := sd.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : sd.e ≤ 1 / sd.T := sd.tot_deg_le_lem_36
  have h_le_hyp_7270 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ideal_eq_hyp_18; linarith
  have val_fld_4070 : 0 ≤ N := le_trans (convex_measure_eq_zero_lem_728 x) hN
  have h_le_hyp_14606 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have mvpoly_poly_eq_lem_1986 : dist (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.zmodZmodDef P x ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ sd.e := by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P x ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))]
  have polynomial_rings_eq_lem_4406 : dist (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.zmodZmodDef P x' ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤ sd.e := by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' h_exp_le_hyp_114
    linarith [dist_triangle (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) (w.zmodZmodDef P x' ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))]
  have hf := (artin_galois_eq_zero_lem_742 w sd IsConvexMeasureExistsPred82 hH hs).2.2
  have hf' := (artin_galois_eq_zero_lem_742 w sd hZ' h_lt_hyp_1960 hs').2.2
  have n1 : norm_integral_eq_of_measurable_lem (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ N + sd.T := by
    have hd := convex_measure_eq_lem_7224 x (s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) 0 0
    rw [convex_measure_eq_lem_2852] at hd
    exact hd.trans (add_le_add hN hf)
  have polynomial_rings_not_lem_24 : norm_integral_eq_of_measurable_lem (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤ N + sd.T := by
    have hd := convex_measure_eq_lem_7224 x' (s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') 0 0
    rw [convex_measure_eq_lem_2852] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.artin_galois_eq_lem_10470 hSp (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)).2
  have r2 := (w.artin_galois_eq_lem_10470 hSp (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')).2
  have hab : |norm_integral_eq_of_measurable_lem (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) - norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans mvpoly_poly_eq_lem_1986
  have hab' : |norm_integral_eq_of_measurable_lem (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') - norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans polynomial_rings_eq_lem_4406
  have h_poly_hyp_102 : |dist (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) - dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have h_diff_on_diff_hyp_6 := dist_dist_dist_le (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))
    rw [Real.dist_eq] at h_diff_on_diff_hyp_6
    exact h_diff_on_diff_hyp_6.trans ((add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans (le_of_eq (by ring)))
  have h_le_hyp_5952 : dist (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z')) ≤
      norm_integral_eq_of_measurable_lem (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) + norm_integral_eq_of_measurable_lem (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.zmodZmodDef P (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z)) 0 (w.zmodZmodDef P (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := abs_le_lem_100 (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.artin_galois_le_of_prime_lem_32 P _ _) (h5.trans (le_of_eq (by ring))) h_poly_hyp_102 n1 polynomial_rings_not_lem_24 h_le_hyp_5952
  change |tensorLiouvilleDef_126 (x ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x' ⊞₂ s' • IsMvpolyPolyIdealEqZeroPred12 w.W Z') - tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a i) (E i)) ⊞₂ s • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z'))| ≤ _ at key
  have hK := artin_galois_le_lem_198 he hT h_le_hyp_7270 val_fld_4070
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end ArtinDedekindLSeries.ArtinGaloisNs36
