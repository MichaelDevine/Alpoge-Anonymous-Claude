module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def MatrixLinearNs708 (c : ℕ) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  ConvexMeasureNs326 c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ ConvexMeasureNs1910 m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.CoreArithmeticNs2604 a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem MatrixLinearNs708.mono {c c' : ℕ} (h : c' ≤ c) {s : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : MatrixLinearNs708 c s g q₀ l L m a q) : MatrixLinearNs708 c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, hq, diff_on_diff_exists_lem_8⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.artin_galois_le_lem_1846]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨ConvexMeasureNs326.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, le_trans ?_ hq, diff_on_diff_exists_lem_8⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def polyDef_24 (sc : CoreArithmeticNs3364) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (by linarith [sc.artin_galois_le_lem_1846])
  artin_galois_le_lem_1846 := by linarith [sc.artin_galois_le_lem_1846]
  polynomial_rings_le_lem_1844 := le_max_left _ _
  polynomial_rings_lt_lem_40 := by have := sc.artin_galois_le_lem_1846; positivity
  tot_deg_le_lem_36 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.artin_galois_le_lem_1846]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := by
    have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    refine sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  prop_fld_1558 := by
    have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have val_fld_2938 : 1 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846]
    have he0 := sc.polynomial_rings_lt_lem_40
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_2938 (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.prop_fld_1558
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem convex_measure_le_lem_3116 {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem zmod_eq_lem_654 {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def mvpolyPolyPrimeDef_12 (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def convex_measure_exists_lem_262 {s : CoreArithmeticNs3364} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (q : ℕ) [NeZero q] :
    ConvexMeasureNs1988 w (ZMod Q₀ × ZMod q) :=
  ConvexMeasureNs1988.convexMeasureDef_800
    (ConvexMeasureNs1988.tensorLiouvilleDef_10 J₀.toArtinGaloisNs814.toConvexMeasureNs1988 (mvpolyPolyPrimeDef_12 Q₀ q) fun Z IsConvexMeasureExistsPred82 =>
      (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Z o).1) fun o => (Z o).2) from IsConvexMeasureExistsPred82).matrix_linear_eq_lem_2346 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.computable_eq_lem_10)
    (ConvexMeasureNs1988.tensorLiouvilleDef_10 (ConvexMeasureNs1988.coreArithmeticDef_2316 1) Prod.fst fun Z IsConvexMeasureExistsPred82 =>
      (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Z o).1) fun o => (Z o).2) from IsConvexMeasureExistsPred82).computable_eq_lem_10)

theorem convex_measure_eq_of_zmod_lem_110 {s : CoreArithmeticNs3364} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : towerBound → ZMod Q₀) (X : towerBound → ZMod q) :
    (convex_measure_exists_lem_262 J₀ q).Y (mvpoly_poly_eq_lem_28 B₀ X) = J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ := by
  simp only [convex_measure_exists_lem_262, ConvexMeasureNs1988.convexMeasureDef_800, ConvexMeasureNs1988.tensorLiouvilleDef_10, ConvexMeasureNs1988.coreArithmeticDef_2316, one_smul]
  rfl

end ArtinDedekindLSeries.ConvexMeasureNs1388
