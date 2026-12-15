module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ArtinGalois.QuantitativeArtinGaloisNs718

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree

structure ConvexMeasureNs30 (c : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h : ℝ) : Prop where
  artin_galois_le_lem_1846 : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  tot_deg_le_lem_36 : sc.e ≤ (sc.T ^ c)⁻¹
  prop_fld_1580 : h⁻¹ ≤ sc.τ
  prop_fld_1028 : 100 * sc.T * h⁻¹ ≤ sc.τ
  prop_fld_1688 : sc.T ^ c ≤ h
  convex_measure_le_lem_1784 : (h * sc.T) ^ c ≤ sc.lo
  prop_fld_1558 : (h * sc.T) ^ c ≤ sc.ω.Λ
  prop_fld_1294 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  artin_galois_le_lem_1012 : sc.Y ≤ 2 * sc.lo
  log_le_fld_68 : Real.log sc.Y ≤ B * Real.log x
  prop_fld_2206 : (h * sc.T) ^ c ≤ sc.G
  prop_fld_1084 : sc.G ^ c ≤ sc.ω.Λ

structure GaloisStruct6 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L)
    (c : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h : ℝ) : Prop extends ConvexMeasureNs30 c B x sc h where
  val_fld_2066 : w.ArtinGaloisNs718 sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ^ 10 ≤ Real.log x


structure CoreArithmeticNs1066 (c : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h : ℝ) : Prop where
  artin_galois_le_lem_1846 : x ^ c ≤ sc.T
  inj_le_lem_42 : sc.n ≤ ⌈x⌉₊
  tot_deg_le_lem_36 : sc.e ≤ (sc.T ^ c)⁻¹
  prop_fld_1580 : h⁻¹ ≤ sc.τ
  prop_fld_1688 : sc.T ^ c ≤ h
  convex_measure_le_lem_1784 : (h * sc.T) ^ c ≤ sc.lo
  prop_fld_1558 : (h * sc.T) ^ c ≤ sc.ω.Λ
  prop_fld_1294 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  artin_galois_le_lem_1012 : sc.Y ≤ 2 * sc.lo
  log_le_fld_68 : Real.log sc.Y ≤ B * Real.log x
  prop_fld_2206 : (h * sc.T) ^ c ≤ sc.G
  prop_fld_1084 : sc.G ^ c ≤ sc.ω.Λ

theorem ConvexMeasureNs30.toD {c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs30 c B x sc h) : CoreArithmeticNs1066 c B x sc h :=
  ⟨hs.artin_galois_le_lem_1846, hs.n_eq.le, hs.tot_deg_le_lem_36, hs.prop_fld_1580, hs.prop_fld_1688, hs.convex_measure_le_lem_1784, hs.prop_fld_1558, hs.prop_fld_1294, hs.thin, hs.artin_galois_le_lem_1012,
    hs.log_le_fld_68, hs.prop_fld_2206, hs.prop_fld_1084⟩

theorem _root_.AnalyticZeroFree.CoreArithmeticNs3364.log_abs_le_lem_146 (sc : CoreArithmeticNs3364) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.log_le_fld_60
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.artin_galois_le_lem_1846]

def _root_.AnalyticZeroFree.CoreArithmeticNs3364.artinGaloisDef_744 (sc : CoreArithmeticNs3364) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : CoreArithmeticNs3364 :=
  { sc with n := m, core_arithmetic_le_lem_838 := h1, log_le_fld_60 := sc.log_abs_le_lem_146 m hm }

theorem _root_.AnalyticZeroFree.CoreArithmeticNs3364.artin_galois_le_lem_3086 (sc : CoreArithmeticNs3364) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.AnalyticZeroFree.CoreArithmeticNs3364.artin_galois_le_lem_714 (sc : CoreArithmeticNs3364) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.polynomial_rings_lt_lem_40
  have val_fld_5822 : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le val_fld_5822 h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.artin_galois_le_lem_1846])
  exact sc.prop_fld_2020.trans (pow_le_pow_left₀ h0 h 4)

def _root_.AnalyticZeroFree.CoreArithmeticNs3364.IsCoreArithmeticEqPred1516 (sc : CoreArithmeticNs3364) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := h1
  artin_galois_le_lem_1846 := h2
  polynomial_rings_le_lem_1844 := h3.trans sc.polynomial_rings_le_lem_1844
  polynomial_rings_lt_lem_40 := sc.polynomial_rings_lt_lem_40
  tot_deg_le_lem_36 := AnalyticZeroFree.CoreArithmeticNs3364.artin_galois_le_lem_3086 sc T₁ h2 h3
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := AnalyticZeroFree.CoreArithmeticNs3364.artin_galois_le_lem_714 sc T₁ h2 h3
  prop_fld_1558 := sc.prop_fld_1558

end ArtinDedekindLSeries
