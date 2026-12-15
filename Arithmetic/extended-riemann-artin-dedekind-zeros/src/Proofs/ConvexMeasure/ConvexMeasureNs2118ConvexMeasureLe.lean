module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs2118

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem convex_measure_le_lem_1204 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    coreArithmeticDef_620 x T ≤ 3 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_1524 : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := abs_le_lem_310 h0 (hx.trans val_fld_1524)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have h_step_hyp_16180 : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx val_fld_2864.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos val_fld_2864 2]
  unfold coreArithmeticDef_620
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem convex_measure_le_lem_4242 {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : artinGaloisDef_72 τ S ≤ 3 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have h_step_hyp_23186 : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at h_step_hyp_23186
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h_step_hyp_23186
  have h_mem_hyp_1942 : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold artinGaloisDef_72
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have witt_subspace_eq_lem_2668 : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have core_arithmetic_eq_lem_2660 : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem sum_le_lem_506 (hT : IsTendstoEqPred20 sc) {M : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * artinGaloisDef_72 τ S ≤ tendstoDef sc 1 * √M := by
  set T := sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : 100 ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / T := sc.tot_deg_le_lem_36
  have h_eq_hyp_118 := sc.core_arithmetic_lt_lem_244
  have h_mem_hyp_4058 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.prop_fld_2020
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have h_ne_zero_hyp_2010 : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have val_fld_1424 : coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    convex_measure_le_lem_1204 h_le_hyp_13692 (by positivity) (by linarith)
  have val_fld_2760 : coreArithmeticDef_620 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    convex_measure_le_lem_1204 h_le_hyp_13692 (by positivity) (by linarith)
  have h_step_hyp_62370 : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have h_step_hyp_29554 : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T)
  have h_step_hyp_23186 : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : artinGaloisDef_72 τ S ≤ 3 / T := convex_measure_le_lem_4242 h_le_hyp_13692 h_le_hyp_8702 h_step_hyp_23186 hS0 hS
  set r := √T with h_step_hyp_22344
  have hr0 : 0 < r := Real.sqrt_pos.2 val_fld_2864
  have h_eq_hyp_2206 : r * r = T := Real.mul_self_sqrt val_fld_2864.le
  have hr1 : 1 ≤ r := by
    rw [h_step_hyp_22344, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt val_fld_5822
  have hsum : M * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * artinGaloisDef_72 τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ prop_fld_1538
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * coreArithmeticDef_620 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have mvpoly_poly_eq_lem_1986 : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have polynomial_rings_eq_lem_4406 : 4 * coreArithmeticDef_620 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this prop_fld_1538
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left h_step_hyp_62370 prop_fld_1538
    have polynomial_rings_le_lem_1128 : 100 * M * r * artinGaloisDef_72 τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := h_eq_hyp_2206.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have matrix_linear_eq_lem_12938 : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have combinatoricsGraphDef_634 : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_14596 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have h_eq_hyp_6070 : (615 : ℝ) ^ 7 ≤ T := by
      have h_le_hyp_11598 : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have h_le_hyp_10664 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h_le_hyp_11598.trans (h_le_hyp_10664.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h_eq_hyp_6070 (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_eq_hyp_322 : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have h_norm_lt_hyp_22 : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]; norm_num
    rw [h_norm_lt_hyp_22]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have h_sum_hyp_8 : tendstoDef sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold tendstoDef; rw [pow_one]
  rw [h_sum_hyp_8]
  have h_step_hyp_27176 : M = √M * √M := (Real.mul_self_sqrt prop_fld_1538).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← h_step_hyp_27176]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem convex_measure_le_lem_666 {A : MatrixLinearNs110} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_lem_736 {A : MatrixLinearNs110} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact convex_measure_le_lem_666 _ _ _

private theorem convex_measure_ne_of_zmod_lem_14 {m : ℕ} (X X' : towerBound → ZMod m) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 X' ω) ≤ card_abs_prod_le_lem (fun ω => X ω ≠ X' ω) :=
  PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h heq => h (by unfold core_arithmetic_iff_lem_206; rw [heq])

private theorem convex_measure_le_lem_4382 (hT : IsTendstoEqPred20 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * artinGaloisDef_72 τ S := by
  have h_step_hyp_58010 : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_hyp_2010 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with h_step_hyp_27284
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [h_step_hyp_27284, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg val_fld_2864.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg val_fld_2864.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hs0 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have artin_galois_eq_lem_7136 : sc.τ ≤ sc.e ^ 4 := by
    refine sc.prop_fld_2020.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have h_sum_hyp_338 : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.prop_fld_2020
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have h_le_hyp_5262 : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases h_mem_hyp_4058 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have h_le_hyp_14442 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := AnalyticZeroFree.abs_le_lem_310             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h_step_hyp_16180 : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_4058 val_fld_2864.le]
    have hf : coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold coreArithmeticDef_620
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * artinGaloisDef_72 τ S := by unfold artinGaloisDef_72; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace h_mem_hyp_4058 := not_le.1 h_mem_hyp_4058
    have h_step_hyp_34902 : 0 < τ := lt_trans hs0 h_mem_hyp_4058
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have h_le_hyp_7894 : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := AnalyticZeroFree.abs_le_lem_1040 hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 h_le_hyp_7894 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge h_step_hyp_34902 (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * artinGaloisDef_72 τ S := by
      unfold coreArithmeticDef_620 artinGaloisDef_72
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr val_fld_2864.le, mul_nonneg h0 hS, mul_nonneg val_fld_2864.le (mul_nonneg h0 hS)]
    have h_step_hyp_34004 : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem card_eq_of_log_lem_4 (hT : IsTendstoEqPred20 sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_55370 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_sum_hyp_338 : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt val_fld_5822
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ S := Real.sqrt_nonneg _
  have h_prime_mem_hyp_6 : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have prod_prop_lem : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    sum_le_lem_736 _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨h_det_hyp_82, -⟩ := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
    obtain ⟨h_step_hyp_15522, -⟩ := (convex_measure_iff_lem_316 (E := fun α ω => X' ω α)).1 hX'
    have convex_measure_exists_lem_240 : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T := fun α =>
      CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (J₀ α) (J₀ α) (h_det_hyp_82 α) (h_step_hyp_15522 α) hτ
        ((convex_measure_ne_of_zmod_lem_14 _ _).trans ((PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := prod_prop_lem
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => convex_measure_exists_lem_240 α
      _ = Fintype.card σ * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * artinGaloisDef_72 τ S) :=
        mul_le_mul_of_nonneg_left (convex_measure_le_lem_4382 hT h_le_hyp_8702 hτ hS0) prop_fld_1538
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine prod_prop_lem.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have absDef_164 := card_eq_of_log_lem_6 hT hσ h_step_hyp_55370 J₀ hS X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ artinGaloisDef_72 τ S := by
        unfold artinGaloisDef_72
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h_le_hyp_8702 hS0])
      have he1 : tendstoDef sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
      have he0 : 0 ≤ tendstoDef sc 1 := Real.rpow_nonneg (by linarith) _
      have h_step_hyp_40234 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left prop_fld_1538]; nlinarith
      have h_sqrt_card_eq_hyp_2 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine absDef_164.trans ?_
      have h1 : tendstoDef sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left h_sqrt_card_eq_hyp_2 he1).trans h_step_hyp_40234
      nlinarith [mul_le_mul_of_nonneg_left h_sum_hyp_338 (mul_nonneg prop_fld_1538 core_arithmetic_exists_lem_758), mul_nonneg prop_fld_1538 h_prime_mem_hyp_6]


end ArtinDedekindLSeries.ConvexMeasureNs2118
