module
public import Proofs.Measure.MeasureGaloisNumberField120
public import Proofs.Metric.PrimeDistNnrealLe4
public import Proofs.Measure.MeasureIntegralGalois13
public import Proofs.Measure.MeasureGaloisNumberFieldLe236
public import Proofs.Measure.MeasureGaloisNumberFieldLe260
public import Proofs.Measure.MeasureGaloisNumberFieldLe83
public import Proofs.Measure.MeasureGaloisNumberFieldEq88
public import Proofs.Measure.MeasureGaloisNumberFieldLe176
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberFieldEq97

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem MeasureGaloisNs206.le_of_nnreal_lem_174 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {Λ : AuxNs1460 K} {ζ ζ' : AuxNs4528 Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (aux_sym_3375 : ∀ s z, AuxNs4528.aux_sym_281 s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * AuxNs4528.aux_sym_281 (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ AuxNs4528.aux_sym_281 s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ AuxNs4528.aux_sym_281 s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, aux_sym_3375, hs]
  have aux_sym_1930 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem MeasureGaloisNs206.log_le_lem_355 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_34886 : 1 ≤ T ^ 62 := one_le_pow₀ aux_sym_9572
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem MeasureGaloisNs206.aux_le_lem_2730 {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (aux_sym_5944 : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem MeasureGaloisNs206.aux_lem_324 {x aux_sym_924 aux_sym_3759 aux_sym_7338 h_step_24184 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (aux_sym_1266 : 1 ≤ aux_sym_924) (aux_sym_6804 : 0 ≤ aux_sym_3759)
    (h_step_23455 : 0 ≤ aux_sym_7338) (hN : aux_sym_3759 ≤ aux_sym_924) (hU : aux_sym_7338 ≤ aux_sym_924) (h_step_45916 : 0 < β) (h_step_29591 : β ≤ h_step_24184) (hθ : 0 ≤ θ) :
    x ^ 2 * (aux_sym_3759 + aux_sym_7338) / 2 + 12 * (h_step_24184 * (aux_sym_924 + 1) * x ^ 8 + 20 * aux_sym_924 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_24184) +
        2 * ((aux_sym_924 + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * aux_sym_924 ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < h_step_24184 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have h_step_52626 : aux_sym_924 ≤ aux_sym_924 ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have t1 : x ^ 2 * (aux_sym_3759 + aux_sym_7338) / 2 ≤ aux_sym_924 ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show aux_sym_3759 + aux_sym_7338 ≤ 2 * aux_sym_924 by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (h_step_24184 * (aux_sym_924 + 1) * x ^ 8 + 20 * aux_sym_924 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_24184) ≤
      12 * (aux_sym_924 + 1) * x ^ 4 + 240 * aux_sym_924 ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * aux_sym_924 ^ 3 * β * x ^ 20 ≤ 20 * aux_sym_924 ^ 3 * h_step_24184 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left h_step_29591 (by positivity : (0 : ℝ) ≤ 20 * aux_sym_924 ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (aux_sym_924 + 1) * x ^ 4 + 240 * aux_sym_924 ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * h_step_24184) =
        12 * (h_step_24184 * (aux_sym_924 + 1) * x ^ 8) + 12 * (20 * aux_sym_924 ^ 3 * h_step_24184 * x ^ 20) := by ring
    rw [e1]
    linarith
  have aux_sym_9222 : 2 * ((aux_sym_924 + 1) * x ^ 8) / x ^ 2 = 2 * (aux_sym_924 + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have aux_sym_8407 : 12 * (aux_sym_924 + 1) * x ^ 4 ≤ 24 * aux_sym_924 ^ 3 * x := by
    have := mul_le_mul (show aux_sym_924 + 1 ≤ 2 * aux_sym_924 ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have aux_sym_6691 : 240 * aux_sym_924 ^ 3 * x ^ 16 ≤ 240 * aux_sym_924 ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * aux_sym_924 ^ 3)
    linarith
  have aux_sym_5404 : 2 * (aux_sym_924 + 1) * x ^ 6 ≤ 4 * aux_sym_924 ^ 3 * x := by
    have := mul_le_mul (show aux_sym_924 + 1 ≤ 2 * aux_sym_924 ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (aux_sym_3759 + aux_sym_7338) / 2 + 12 * (h_step_24184 * (aux_sym_924 + 1) * x ^ 8 + 20 * aux_sym_924 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_24184) +
      2 * ((aux_sym_924 + 1) * x ^ 8) / x ^ 2 ≤ 269 * aux_sym_924 ^ 3 * x := by
    rw [aux_sym_9222]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have aux_sym_10146 : aux_sym_924 ^ 3 ≤ aux_sym_924 ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_1266 (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have aux_sym_6327 : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have aux_sym_4544 : 0 ≤ aux_sym_924 ^ 3 := by positivity
  have aux_sym_6317 : 269 * aux_sym_924 ^ 3 ≤ 10 ^ 6 * aux_sym_924 ^ (10 ^ 6 : ℝ) := by linarith
  have aux_sym_4986 : 269 * aux_sym_924 ^ 3 * x ≤ 269 * aux_sym_924 ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have aux_sym_9575 := mul_le_mul_of_nonneg_right aux_sym_6317 aux_sym_6327
  linarith

end aux_sym_10207.AuxNs316
