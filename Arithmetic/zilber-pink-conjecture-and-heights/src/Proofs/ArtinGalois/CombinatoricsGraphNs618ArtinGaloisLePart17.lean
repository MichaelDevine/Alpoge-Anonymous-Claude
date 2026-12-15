module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2854SumLePrime
public import Proofs.WittSubspace.TensorLiouvilleNs6WittSubspaceEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

theorem artin_galois_le_lem_2282 {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, matrix_linear_eq_zero_lem_508, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at matrix_linear_eq_zero_lem_508
    linarith
  · rw [pow_succ]
    linarith

theorem log_le_lem_1334 {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem artin_galois_le_lem_3682 {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have h_le_hyp_7904 : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          h_le_hyp_7904, mul_one]

theorem sum_le_lem_506 {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := artin_galois_le_lem_3682 (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := artin_galois_le_lem_3682 (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have matrix_linear_eq_lem_9940 := artin_galois_le_lem_3682 (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_2158 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
    (CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 ∅) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (hc : 1000 ≤ c) (val_fld_3224 : ℝ) (hT : sc.T = val_fld_3224 ^ 30)
    (h_le_hyp_8404 : 100 ≤ val_fld_3224) (hβ : val_fld_3224 ^ 39 ≤ g.β) (h_log_le_hyp_372 : Real.log g.β ≤ sc.T) (p : CoreArithmeticNs226 L) (hP : (artinGaloisDef_310 p : ℝ) ≤ val_fld_3224) (h_measurable_hyp_14 : MatrixLinearNs2022.MatrixLinearNs298 = g.β)
    (z : w.W.M.F) (hz : CoreArithmeticNs3832 w.toConvexMeasureReductionNs z) (h_mem_hyp_3560 : norm_integral_eq_of_measurable_lem z ≤ g.β * val_fld_3224 ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 →
      dist (((CurveReduction.k : ℝ≥0))⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, norm_integral_eq_of_measurable_lem (xs u) ≤ val_fld_3224 ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % artinGaloisDef_310 p = 0 ∧ u₁ % artinGaloisDef_310 p = 1 ∧ (u₀ : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 ∧
      (w.norm_iff_lem p).b (xs u₀) ((w.norm_iff_lem p).nu_2 z) ≤ (w.norm_iff_lem p).b (xs u₁) ((w.norm_iff_lem p).nu_2 z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max MatrixLinearNs2022.D₁ 0 / g.β + g.β * val_fld_3224 ^ (-50 : ℤ) / 2 := by
  classical
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := (w.norm_iff_lem p).convex_measure_eq_lem_1214
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_step_hyp_20182 : val_fld_3224 ≤ sc.T := by rw [hT]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_26376 : (1 : ℝ) ≤ sc.T := val_fld_5822.trans h_step_hyp_20182
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hβ
  have polynomial_rings_lt_lem_106 : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (one_le_pow₀ h_step_hyp_26376)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, core_arithmetic_le_lem_1142, hnb, hnd⟩ := ArtinGaloisHostNs.artin_galois_eq_zero_lem_652 w.toConvexMeasureReductionNs p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * norm_integral_eq_of_measurable_lem z ^ 2 / (g.β * sc.T ^ 2) with h_step_hyp_8568
  have h_le_hyp_10720 : 0 ≤ norm_integral_eq_of_measurable_lem z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have h_step_hyp_61836 : sc.T ^ 2 = val_fld_3224 ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * val_fld_3224 ^ 6 / val_fld_3224 ^ 60 := by
    have hz2 : norm_integral_eq_of_measurable_lem z ^ 2 ≤ (g.β * val_fld_3224 ^ 3) ^ 2 := pow_le_pow_left₀ h_le_hyp_10720 h_mem_hyp_3560 2
    rw [h_step_hyp_8568, ← h_step_hyp_61836, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * norm_integral_eq_of_measurable_lem z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * val_fld_3224 ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * val_fld_3224 ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * val_fld_3224 ^ 6 * (g.β * sc.T ^ 2) by ring]
  have h_coeff_ne_zero_hyp_14 : D ≤ g.β * val_fld_3224 ^ 6 := by
    have h_le_hyp_4054 : (4 : ℝ) ≤ val_fld_3224 ^ 60 := by
      have := le_self_pow₀ val_fld_5822 (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * val_fld_3224 ^ 6 / val_fld_3224 ^ 60 ≤ g.β * val_fld_3224 ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * val_fld_3224 ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n Chain2.o ≤ D + g.β * val_fld_3224 ^ 3 := by
    have h1 := dist_triangle n ((w.norm_iff_lem p).nu_2 z) Chain2.o
    rw [(w.norm_iff_lem p).abs_eq_zero_lem_38 z] at h1
    have h2 := FilteredRingGrading.matrix_linear_le_lem_668 hm z
    linarith
  obtain ⟨K, hK1, hK2, h_mvpoly_poly_eq_hyp_2⟩ := artin_galois_le_lem_2282 polynomial_rings_lt_lem_106
  obtain ⟨ib, hib⟩ := AnalyticZeroFree.Field.CoreArithmeticNs2854.matrix_linear_eq_of_ideal_prime_lem_6 (w.core_arithmetic_eq_lem_17920 p)
  have hPp : (artinGaloisDef_310 p).Prime := p.1.P.2
  have h_le_hyp_8720 : (w.norm_iff_lem p).T.MatrixLinearNs (artinGaloisDef_310 p) := (w.core_arithmetic_eq_lem_17920 p).witt_subspace_eq_zero_of_prime_lem_2
  obtain ⟨j₀, prop_fld_236, j₁, hj₁, h_card_eq_hyp_52⟩ := AnalyticZeroFree.Field.CoreArithmeticNs2854.convex_measure_le_of_prime_lem_36 (w.norm_iff_lem p) ib (fun S => hib Unit S) hPp h_le_hyp_8720
    hK1 n core_arithmetic_le_lem_1142 hnb (by linarith) CurveReduction.D.matrixLinearDef_38 0 1
  have h_step_hyp_26934 : ∀ u : ℕ, CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 ((((u : ℤ)) : L), 1) = CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (artinGaloisDef_310 p : ℤ) * (j₀ : ℤ)) = ((artinGaloisDef_310 p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (artinGaloisDef_310 p : ℤ) * (j₁ : ℤ)) = ((1 + artinGaloisDef_310 p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, h_step_hyp_26934, h_step_hyp_26934] at h_card_eq_hyp_52
  have h_prod_le_hyp_18 : (2 : ℝ) ≤ artinGaloisDef_310 p := by exact_mod_cast hPp.two_le
  have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (artinGaloisDef_310 p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have h_le_hyp_5938 : 2 ≤ (artinGaloisDef_310 p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((artinGaloisDef_310 p * j₀ : ℕ) : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp prop_fld_236
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ artinGaloisDef_310 p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + artinGaloisDef_310 p * j₁ : ℕ) : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ artinGaloisDef_310 p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ CurveReduction.k := by rw [CurveReduction.hk]; exact Nat.le_ceil _
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < CurveReduction.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.norm_iff_lem p).T.toConvexMeasureNs1682.X),
      (w.norm_iff_lem p).b (ξ • y) m = ξ * (w.norm_iff_lem p).b y m := by
    intro ξ y m
    simpa using (w.norm_iff_lem p).convex_measure_eq_lem_1024 ξ 0 y m
  have h_mem_hyp_3636 : ∀ (y : w.W.M.F) (m : (w.norm_iff_lem p).T.toConvexMeasureNs1682.X), (w.norm_iff_lem p).b y.matrix_linear_eq_lem_3254 m = (w.norm_iff_lem p).b y m := by
    intro y m
    have h' := (w.norm_iff_lem p).convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((CurveReduction.k : ℝ≥0))⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [h_measurable_hyp_14] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using h_ne_zero_hyp_1696
    have coeff_ne_zero_of_val_lem := h_ne_zero_hyp_1696.ne'
    rw [← inv_smul_smul₀ hb' (xs u), PlacedTensorLiouville.CoreArithmeticNs3666.tensor_liouville_eq_lem_858, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ h_ne_zero_hyp_1696.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have h_eq_hyp_922 : ∀ u : ℕ,
      (w.norm_iff_lem p).b ((g.β.toNNReal)⁻¹ • (((CurveReduction.k : ℝ≥0))⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) n =
        g.β⁻¹ * ((CurveReduction.k : ℝ)⁻¹ * (w.norm_iff_lem p).b (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, h_mem_hyp_3636, NNReal.coe_inv, Real.coe_toNNReal _ h_ne_zero_hyp_1696.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.norm_iff_lem p).b (xs u) n - (w.norm_iff_lem p).b (xs u) ((w.norm_iff_lem p).nu_2 z)| ≤
      2 * val_fld_3224 ^ 3 * D := by
    intro u
    refine ((w.norm_iff_lem p).abs_le_lem_950 (xs u) core_arithmetic_le_lem_1142 (ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 →
      |(w.norm_iff_lem p).b (xs u) n -
        (w.norm_iff_lem p).b ((g.β.toNNReal)⁻¹ • (((CurveReduction.k : ℝ≥0))⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * val_fld_3224 ^ 3) := by
    intro u hu
    refine ((w.norm_iff_lem p).abs_le_lem_2274 _ _ core_arithmetic_le_lem_1142).trans ?_
    have h3 := hY u hu
    gcongr
  have h_le_hyp_3794 : CurveReduction.D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ (CurveReduction.k : ℝ) * max MatrixLinearNs2022.D₁ 0 + CurveReduction.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left MatrixLinearNs2022.D₁ 0) core_arithmetic_exists_lem_758.le
    linarith [CurveReduction.matrix_linear_le_lem_882]
  have h_step_hyp_11456 : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := log_le_lem_1334 h_mvpoly_poly_eq_hyp_2
    rwa [← mul_assoc] at this
  have h_log_height_hyp_12 : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have h_dvd_hyp_98 : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul h_dvd_hyp_98.ne' (by positivity), Real.log_mul (by norm_num) h_ne_zero_hyp_1696.ne', Real.log_pow]
    have h_dvd_hyp_108 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have h_le_hyp_13528 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have h_step_hyp_10140 : g.β⁻¹ * ((CurveReduction.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * CurveReduction.D.matrixLinearDef_38.matrix_linear_le_lem_12)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max MatrixLinearNs2022.D₁ 0 / g.β + 24 * g.β * val_fld_3224 ^ 0 / val_fld_3224 ^ 870 := by
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have coeff_ne_zero_of_val_lem := h_ne_zero_hyp_1696.ne'
    have h_ne_hyp_406 := core_arithmetic_exists_lem_758.ne'
    have core_arithmetic_prop_lem_2390 : g.β⁻¹ * ((CurveReduction.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * CurveReduction.D.matrixLinearDef_38.matrix_linear_le_lem_12)) ≤
        g.β⁻¹ * ((CurveReduction.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((CurveReduction.k : ℝ) * max MatrixLinearNs2022.D₁ 0 + CurveReduction.err))) := by
      gcongr
    have core_arithmetic_prop_lem_2588 : g.β⁻¹ * ((CurveReduction.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((CurveReduction.k : ℝ) * max MatrixLinearNs2022.D₁ 0 + CurveReduction.err))) =
        4 * ((K : ℝ) + 1) * max MatrixLinearNs2022.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * CurveReduction.err / (g.β * CurveReduction.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max MatrixLinearNs2022.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max MatrixLinearNs2022.D₁ 0 / g.β := by
      have := le_max_right MatrixLinearNs2022.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * CurveReduction.err / (g.β * CurveReduction.k) ≤ 24 * g.β * val_fld_3224 ^ 0 / val_fld_3224 ^ 870 := by
      have h_step_hyp_12646 : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * CurveReduction.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul h_step_hyp_12646 CurveReduction.core_arithmetic_le_lem_4212 CurveReduction.convex_measure_le_lem_1566 (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * CurveReduction.k := mul_le_mul_of_nonneg_left hk h_ne_zero_hyp_1696.le
      calc 4 * ((K : ℝ) + 1) * CurveReduction.err / (g.β * CurveReduction.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * val_fld_3224 ^ 0 / val_fld_3224 ^ 870 := by
            have h_log_le_hyp_390 := val_fld_2864.ne'
            have h_step_hyp_15774 : sc.T ^ 30 = val_fld_3224 ^ 900 := by rw [hT]; ring
            have h_eq_hyp_4608 : sc.T ^ 60 = val_fld_3224 ^ 1800 := by rw [hT]; ring
            rw [h_step_hyp_15774, h_eq_hyp_4608, hT]
            field_simp
    linarith
  have val_fld_2826 : 4 * val_fld_3224 ^ 3 * D ≤ 16 * g.β * val_fld_3224 ^ 9 / val_fld_3224 ^ 60 := by
    calc 4 * val_fld_3224 ^ 3 * D ≤ 4 * val_fld_3224 ^ 3 * (4 * g.β * val_fld_3224 ^ 6 / val_fld_3224 ^ 60) := by gcongr
      _ = 16 * g.β * val_fld_3224 ^ 9 / val_fld_3224 ^ 60 := by ring
  have val_fld_1674 : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * val_fld_3224 ^ 3) ≤ 8 * g.β * val_fld_3224 ^ 6 / val_fld_3224 ^ 270 := by
    have h_eq_hyp_8478 : g.β * val_fld_3224 ^ 3 ≤ g.β * val_fld_3224 ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_ne_zero_hyp_1696.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * val_fld_3224 ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * val_fld_3224 ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * val_fld_3224 ^ 6 / val_fld_3224 ^ 270 := by
          have h_eq_hyp_32 : sc.T ^ 9 = val_fld_3224 ^ 270 := by rw [hT]; ring
          rw [h_eq_hyp_32]; ring
  have h_eq_hyp_4688 := sum_le_lem_506 h_le_hyp_8404 h_ne_zero_hyp_1696.le
  refine ⟨artinGaloisDef_310 p * j₀, 1 + artinGaloisDef_310 p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have abelianHeightsDef_526 := abs_le.mp (hR (artinGaloisDef_310 p * j₀))
    have r1 := abs_le.mp (hR (1 + artinGaloisDef_310 p * j₁))
    have convexMeasureDef_642 := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have sumDef_200 := h_eq_hyp_922 (artinGaloisDef_310 p * j₀)
    have core_arithmetic_le_lem_1694 := h_eq_hyp_922 (1 + artinGaloisDef_310 p * j₁)
    have h_step_hyp_13420 : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (CurveReduction.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_card_eq_hyp_52 hki) h_step_hyp_13420
    linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs696
