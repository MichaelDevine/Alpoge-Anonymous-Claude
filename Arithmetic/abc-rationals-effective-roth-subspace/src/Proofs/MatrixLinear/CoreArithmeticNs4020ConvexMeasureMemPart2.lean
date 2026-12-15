import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq
import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

namespace MatrixLinearNs916

private theorem convex_measure_mem_lem_478 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (g : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul g x 0, convex_measure_eq_zero_lem_972]

private theorem matrix_linear_prop_lem_770 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {R : ℝ} (hR : 0 ≤ R)
    (h : IsConvexMeasureEqPred84 y 1 R) : ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def convexMeasureDef_14 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (core_arithmetic_eq_lem_15176 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ConvexMeasureNs2026.ConvexMeasureNs836 (z a) (R a)) : ConvexMeasureNs2026.Data2 M k where
  g a := matrixMatrixDef_262 K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [matrixMatrixDef_262, Matrix.det_fin_two]
  IsMatrixLePred24 a b h e := h (core_arithmetic_eq_lem_15176 (by simpa [matrixMatrixDef_262] using e.symm))
  z := z
  R := R
  int := hz

private theorem inj_eq_lem_62 {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a => ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem matrix_linear_prop_of_inj_lem_32 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (core_arithmetic_eq_lem_15176 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ConvexMeasureNs2026.ConvexMeasureNs836 (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (convexMeasureDef_14 v core_arithmetic_eq_lem_15176 z R hz).MatrixLinearNs2764 ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [convexMeasureDef_14, ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_262, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n k : ℕ} {lam η : ℝ}

private theorem zmod_eq_of_inj_lem_26 (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) {v : Fin k → ℕ}
    (core_arithmetic_eq_lem_15176 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → CoreArithmeticNs632.M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ConvexMeasureNs2026.ConvexMeasureNs836 (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) (y : Fin k → S.W.M.F) :
    dist ((convexMeasureDef_14 v core_arithmetic_eq_lem_15176 z R hz).convex_measure_eq_lem_120 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.convexMeasureDef_4 (y a)) := by
  set D := convexMeasureDef_14 v core_arithmetic_eq_lem_15176 z R hz
  have hQ : D.MatrixLinearNs2764 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    matrix_linear_prop_of_inj_lem_32 v core_arithmetic_eq_lem_15176 z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = ConvexMeasureNs2026.matrixDef_26 ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, convexMeasureDef_14, ConvexMeasureNs2026.matrixDef_26, matrixMatrixDef_262]
  have e : D.convex_measure_eq_lem_120 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) D.z 0 := by
    rw [convex_measure_eq_lem_7674 p core_arithmetic_eq_lem_15176 CoreArithmeticNs632.mass D hg, ← D.convex_measure_ne_zero_lem_170 hQ, Int.cast_one]
  rw [e, ConvexMeasureIncNs.convexMeasureDef_4, ← convex_measure_prop_lem_618 p core_arithmetic_eq_lem_15176]
  exact sum_le_lem_792 p core_arithmetic_eq_lem_15176 _ _ 0

private def injDef_66 {A : MatrixLinearNs110} {k : ℕ} (E : ConvexMeasureNs2026.Data2 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = matrixMatrixDef_262 ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.ConvexMeasureReductionNs2 (E.z a)) (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : MatrixLinearNs110.WittSubspaceNs624 A k where
  toData2 := E
  submoduleZmodDef_2 a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem matrix_linear_eq_of_log_abs_lem {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) {k R₀ : ℕ} (hk : 0 < k)
    (E : MatrixLinearNs110.WittSubspaceNs624 A k) (zmodZmodDef_144 : E.MatrixLinearNs2764 (primeDef (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).integrable_integral_eq_of_tendsto_lem = μ) (h_le_hyp_15306 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))).matrix_linear_eq_lem_3254 (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))).integrable_integral_eq_of_tendsto_lem = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : primeDef (0, 1) ≠ 0 := zmodZmodDef_144.1
  have PolynomialRingsNs1248 : (E.PolynomialRingsNs1248 : ℝ) = k * R₀ := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have fib := E.convex_measure_ne_zero_lem_170 zmodZmodDef_144
  have mean : ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))).integrable_integral_eq_of_tendsto_lem = μ := by
    rw [FilteredRingGrading.integral_le_lem_12, ← fib, ConvexMeasureNs2026.Data2.sum_eq_lem_2154 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : ConvexMeasureExactNs ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))) R₀ := by
    have := (ConvexMeasureNs1308.matrix_linear_le_lem_470 (E.convex_measure_eq_lem_882 ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [PolynomialRingsNs1248]
    push_cast
    field_simp
  have fin := (MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 E.fin (primeDef (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.matrix_linear_eq_lem_3254 hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have matrix_linear_exists_lem_1318 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.val_fld_4722 E (0, 1) (isCoprime_zero_left.2 isUnit_one) zmodZmodDef_144
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))) = (k : ℝ)⁻¹ * d.D (E.convex_measure_eq_lem_120 (primeDef (0, 1))) := by
    simpa using d.convex_measure_eq_lem_1554 (k : ℝ≥0)⁻¹ 0 (E.convex_measure_eq_lem_120 (primeDef (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [matrix_linear_exists_lem_1318, PolynomialRingsNs1248] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem matrix_linear_ne_of_log_inj_lem {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (core_arithmetic_eq_lem_15176 : Function.Injective v)
    (abs_sum_le_lem_246 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (diff_on_diff_exists_lem_8 : 2 * Real.log V ≤ ε * IsPrimeCardLePred C₀ J) (hε : 0 ≤ ε) :
    ConvexMeasureNs2124 ((k * k + k) * ε) fun p : PolynomialRingsNs922 C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have h_step_hyp_44792 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * IsPrimeCardLePred C₀ J := fun m hm h =>
    le_trans (by gcongr) diff_on_diff_exists_lem_8
  have pair : ∀ a b : Fin k, ConvexMeasureNs2124 ε fun p : PolynomialRingsNs922 C₀ J => a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact ConvexMeasureNs2124.core_arithmetic_eq_lem_180 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (core_arithmetic_eq_lem_15176 (by exact_mod_cast e))
    refine (ConvexMeasureNs2124.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 hm (h_step_hyp_44792 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast abs_sum_le_lem_246 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast abs_sum_le_lem_246 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, ConvexMeasureNs2124 ε fun p : PolynomialRingsNs922 C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := abs_sum_le_lem_246 a; omega
    refine ConvexMeasureNs2124.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 hm (h_step_hyp_44792 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((ConvexMeasureNs2124.convex_measure_eq_lem_962 fun a => ConvexMeasureNs2124.convex_measure_eq_lem_962 (pair a)).core_arithmetic_eq_lem_264 (ConvexMeasureNs2124.convex_measure_eq_lem_962 one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem matrix_linear_prop_lem_26 {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_lem_1436 {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (matrix_eq_zero_lem_168 : 1 ≤ J) (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg matrix_eq_zero_lem_168).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem log_le_lem_748 {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t) (IsMatrixLinearExistsPred212 : t ^ 6 ≤ l)
    (linear_recurrence_eq_lem_476 : 0 ≤ k) (hk : k ≤ 2 * l) (MatrixLinearNs1918 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have convexMeasureDef_642 : 0 ≤ l := le_trans (by positivity) IsMatrixLinearExistsPred212
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) linear_recurrence_eq_lem_476
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ MatrixLinearNs1918 hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem matrix_linear_le_lem_582 {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (IsMatrixLinearExistsPred212 : t ^ 6 ≤ l) (core_arithmetic_le_lem_4034 : 10 ^ 6 ≤ l) (h_log_hyp_242 : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (linear_recurrence_eq_lem_476 : 0 ≤ k) (hk : k ≤ 2 * l) (MatrixLinearNs1918 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have convexMeasureDef_642 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) IsMatrixLinearExistsPred212
  have h_le_hyp_14672 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR MatrixLinearNs1918 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have core_arithmetic_le_lem_2090 : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := h_log_hyp_242
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem log_le_lem_1156 {t l J N : ℝ} (IsMatrixLinearExistsPred212 : t ≤ l) (core_arithmetic_le_lem_4034 : 10 ^ 6 ≤ l) (h_log_hyp_242 : l ^ 20 ≤ J) (h_log_le_hyp_532 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have convexMeasureDef_642 : 0 < l := by linarith
  have ConvexMeasureNs1344 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans h_log_hyp_242
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have diff_on_diff_exists_lem_8 : Real.log J ≤ l := h_log_le_hyp_532.trans IsMatrixLinearExistsPred212
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (pow_nonneg convexMeasureDef_642.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := h_log_hyp_242
    _ ≤ J ^ 9 := le_self_pow₀ ConvexMeasureNs1344 (by norm_num)
    _ ≤ N := hN

private theorem matrix_linear_le_lem_380 {l k : ℝ} (core_arithmetic_le_lem_4034 : 10 ^ 6 ≤ l) (linear_recurrence_eq_lem_476 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have convexMeasureDef_642 : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 convexMeasureDef_642
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ convexMeasureDef_642 (by norm_num)]; linarith
  have card_le_lem_444 : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ convexMeasureDef_642]; linarith
  have h_le_hyp_5264 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 = l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem matrix_linear_le_lem_1730 {nu r Y coreArithmeticDef_1412 Ψ l t k : ℝ} (core_arithmetic_prop_of_norm_lem_18 : 0 ≤ nu) (abelianHeightsDef_526 : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (core_arithmetic_le_lem_4034 : 10 ^ 6 ≤ l) (matrix_linear_lt_lem_352 : 4 ≤ t) (matrix_linear_eq_lem_5150 : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : coreArithmeticDef_1412 ≤ Y) : coreArithmeticDef_1412 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have convexMeasureDef_642 : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) convexMeasureDef_642 hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ convexMeasureDef_642]
    nlinarith [pow_le_pow_left₀ abelianHeightsDef_526 r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end MatrixLinearNs916

theorem matrix_linear_prop_lem_690 (h_step_hyp_5450 : MatrixLinearNs1420) (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70)
    (h_step_hyp_50684 : CombinatoricsGraphNs634) : MatrixLinearNs916 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, log_height_finrank_log_le_lem_8, -⟩ := h_step_hyp_35164 hs
  have matrix_linear_prop_lem_1706 : (10 : ℝ) ^ 6 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans ok.1
  have matrix_linear_ne_zero_lem_686 : 57 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have IsMatrixLinearExistsPred212 : coeff_abs_eq_zero_lem s ^ 57 ≤ s.lam := ok.convex_measure_le_lem_1586 matrix_linear_ne_zero_lem_686
  have h_log_hyp_242 : s.lam ^ 530 ≤ s.J := ok.convex_measure_eventually_lem_4 Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.prop_fld_234
  have h_log_le_hyp_532 : Real.log s.J ≤ coeff_abs_eq_zero_lem s := ok.2.2.2
  have hC : 198 * C ≤ coeff_abs_eq_zero_lem s :=
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2968 (by linarith only [(inferInstance : Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 C).le, (Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ coeff_abs_eq_zero_lem s := le_trans (by norm_num) matrix_linear_prop_lem_1706
  have h_le_hyp_14810 : coeff_abs_eq_zero_lem s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans IsMatrixLinearExistsPred212
  have h_le_hyp_8854 : coeff_abs_eq_zero_lem s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans IsMatrixLinearExistsPred212
  have h_le_hyp_12352 : coeff_abs_eq_zero_lem s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h_le_hyp_14810
  have t11 : 11 * coeff_abs_eq_zero_lem s ≤ s.lam := by nlinarith only [h_le_hyp_12352, matrix_linear_prop_lem_1706, t1]
  have core_arithmetic_le_lem_4034 : (10 : ℝ) ^ 6 ≤ s.lam := matrix_linear_prop_lem_1706.trans h_le_hyp_8854
  have convexMeasureDef_642 : 0 < s.lam := by linarith only [core_arithmetic_le_lem_4034]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [core_arithmetic_le_lem_4034]
  have h_le_hyp_2328 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans h_log_hyp_242
  have ConvexMeasureNs1344 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans h_le_hyp_2328
  have h_le_hyp_6668 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans h_le_hyp_2328
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [core_arithmetic_le_lem_4034]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans h_le_hyp_2328
  have h_le_hyp_3646 : s.J ≤ s.J ^ 10 := le_self_pow₀ ConvexMeasureNs1344 (by norm_num)
  have MatrixLinearNs1918 : 0 ≤ R := CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 st.rat
  obtain ⟨w, artin_galois_eq_lem_7922, h_step_hyp_54070, wittSubspaceDef_192, h_step_hyp_38176, h_step_hyp_22440⟩ := st.rat.convex_measure_prop_lem hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have h_step_hyp_26886 : ConvexMeasureNs2026.ConvexMeasureNs836 w R₀ := hR₀ ▸ MatrixLinearNs916.matrix_linear_prop_lem_770 (by linarith only [MatrixLinearNs1918]) h_step_hyp_54070
  have h_le_hyp_4890 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [MatrixLinearNs1918])
  set g := (c.box i).g
  have convexMeasureDef_462 : ∀ t, ConvexMeasureNs2026.ConvexMeasureNs836 (g t • w) R₀ := fun t =>
    convex_measure_iff_lem_166.1 ((convex_measure_prop_lem_1528 (g t) (δ := 1)).2 (convex_measure_iff_lem_166.2 h_step_hyp_26886))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have artin_galois_exists_lem_838 : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one convexMeasureDef_642.le).le.trans (by linarith only [l1])
  have linear_recurrence_eq_lem_476 : 0 < k := by exact_mod_cast convexMeasureDef_642.trans_le artin_galois_exists_lem_838
  have artin_galois_eq_lem_8704 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h_le_hyp_7206 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans h_le_hyp_3646)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at artin_galois_eq_lem_8704
      push_cast at artin_galois_eq_lem_8704
      linarith only [artin_galois_eq_lem_8704, pow_pos (by linarith only [ConvexMeasureNs1344] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, core_arithmetic_eq_lem_15176, h_le_hyp_1616, h_eq_hyp_752, h_le_hyp_1800, matrix_linear_eq_lem_5150⟩ := h_step_hyp_5450 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := norm_integral_eq_of_measurable_lem w) linear_recurrence_eq_lem_476 m0 convexMeasureDef_462 (fun t => MatrixLinearNs916.convex_measure_mem_lem_478 _ _)
  have artin_galois_mem_lem_416 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.IsMatrixLePred24 hab (by simp [h_le_hyp_1616, matrixMatrixDef_262, h])
  have h_le_hyp_2410 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero linear_recurrence_eq_lem_476.ne' m0.ne')
  set Z := MatrixLinearNs916.injDef_66 E v (k * m') h_le_hyp_1616 (fun a => by rw [h_eq_hyp_752]; exact artin_galois_eq_lem_7922.matrix_linear_eq_lem_120 _) (fun a => (core_arithmetic_eq_lem_15176 a).2) h_le_hyp_2410 with h_step_hyp_32496
  have zmodZmodDef_144 : Z.MatrixLinearNs2764 (primeDef (0, 1)) := ⟨by simp [primeDef], fun a => by
    have := (core_arithmetic_eq_lem_15176 a).1
    simp [Z, MatrixLinearNs916.injDef_66, ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_le_hyp_1616, matrixMatrixDef_262, primeDef]
    omega⟩
  have h_le_hyp_10762 : 2 ≤ s.lam * coeff_abs_eq_zero_lem s ^ 2 :=
    le_trans (by linarith only [core_arithmetic_le_lem_4034]) (le_mul_of_one_le_right convexMeasureDef_642.le (one_le_pow₀ t1))
  have h_le_hyp_13582 : (R₀ : ℝ) ≤ 3 * s.lam * coeff_abs_eq_zero_lem s ^ 2 := by linarith only [h_le_hyp_4890, hR, h_le_hyp_10762]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact h_le_hyp_7206
  have hX := MatrixLinearNs916.matrix_linear_le_lem_582 t1 h_le_hyp_14810 core_arithmetic_le_lem_4034 h_le_hyp_2328 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_le_hyp_13582
  have h_diff_on_diff_hyp_36 := MatrixLinearNs916.log_le_lem_1436 (by positivity) hX ConvexMeasureNs1344 h_log_le_hyp_532
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    MatrixLinearNs916.log_le_lem_748 C0 hC t1 h_le_hyp_14810 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_le_hyp_13582 h_diff_on_diff_hyp_36
  have h_eq_hyp_4672 : (Z.PolynomialRingsNs1248 : ℝ) = k * R₀ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, Z, MatrixLinearNs916.injDef_66, h_le_hyp_1800]
  obtain ⟨linear_recurrence_eq_lem_644, mean'⟩ := MatrixLinearNs916.matrix_linear_eq_of_log_abs_lem hA linear_recurrence_eq_lem_476 Z zmodZmodDef_144 (fun a => h_le_hyp_1800 a) (B := B) (L := s.lam ^ 4) (μ := w.integrable_integral_eq_of_tendsto_lem)
    (fun a => by show d.D (E.z a) ≤ B; rw [h_eq_hyp_752]; exact (d.convex_measure_eq_lem_2552 _ artin_galois_eq_lem_7922).trans_le wittSubspaceDef_192)
    (fun a => by show (E.z a).integrable_integral_eq_of_tendsto_lem = w.integrable_integral_eq_of_tendsto_lem; rw [h_eq_hyp_752]; exact (convex_measure_eq_lem_924 _ _).2) (by linarith only [h_step_hyp_22440]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.convex_measure_eq_lem_120 (primeDef (0, 1)) with hy
  have h_eq_hyp_1778 : (Z.PolynomialRingsNs1248 : ℝ) ≤ s.lam ^ 5 := by
    rw [h_eq_hyp_4672]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * coeff_abs_eq_zero_lem s ^ 2) :=
          mul_le_mul hku h_le_hyp_13582 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * coeff_abs_eq_zero_lem s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [core_arithmetic_le_lem_4034]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have h_log_hyp_368 : Real.log (2 * Z.H * Z.PolynomialRingsNs1248) ≤ s.lam ^ 5 := by
    rw [h_eq_hyp_4672]
    exact h_diff_on_diff_hyp_36.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have h_sum_hyp_326 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [h_eq_hyp_752]; exact (d.convex_measure_eq_lem_2552 _ artin_galois_eq_lem_7922).trans_le wittSubspaceDef_192
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ ConvexMeasureNs1344 (by norm_num)
  have h_step_hyp_26934 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_sum_lem (C₀ := 10) hA le_rfl 5
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s ok Z h_eq_hyp_1778 h_log_hyp_368 h_sum_hyp_326
  have h_le_hyp_10786 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_436 (C₀ := 10) le_rfl) s ok
  have h_step_hyp_5540 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (core_arithmetic_eq_lem_15176 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans h_le_hyp_7206
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, core_arithmetic_le_lem_4034]
      _ = s.J ^ 11 := by ring
  have h_log_hyp_364 : 2 * Real.log (s.J ^ 11) ≤ s.convexMeasureDef_126 7 * IsPrimeCardLePred 10 s.J :=
    MatrixLinearNs916.log_le_lem_1156 h_le_hyp_8854 core_arithmetic_le_lem_4034 h_le_hyp_2328 h_log_le_hyp_532 h_le_hyp_10786
  have h_eq_hyp_5920 := MatrixLinearNs916.matrix_linear_ne_of_log_inj_lem (C₀ := 10) (J := s.J) artin_galois_mem_lem_416 (fun a => (core_arithmetic_eq_lem_15176 a).1) h_step_hyp_5540 h_log_hyp_364
    (by unfold Sc.convexMeasureDef_126; exact pow_nonneg (inv_nonneg.2 convexMeasureDef_642.le) _)
  have good := (st.good.core_arithmetic_eq_lem_264 h_step_hyp_26934).core_arithmetic_eq_lem_264 h_eq_hyp_5920
  have hε : ς + s.convexMeasureDef_126 5 + (k * k + k) * s.convexMeasureDef_126 7 ≤ ς + 2 * s.convexMeasureDef_126 3 := by
    have := MatrixLinearNs916.matrix_linear_le_lem_380 core_arithmetic_le_lem_4034 (Nat.cast_nonneg k) hku
    unfold Sc.convexMeasureDef_126
    linarith only [this]
  set Q : PolynomialRingsNs922 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ WittSubspaceWeightNs2 (T.low p) c I δ (uo p) with hQ
  set h_step_hyp_7286 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with h_step_hyp_27210

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have h_le_hyp_1510 : Ψ ≤ norm_integral_eq_of_measurable_lem w ^ 2 - norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 + 4 * norm_integral_eq_of_measurable_lem w ^ 2 / k := by
    rw [hΨ]; exact matrix_linear_eq_lem_5150
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have h_le_hyp_14924 : s.convexMeasureDef_126 5 ≤ 1 / 2 := by
    unfold Sc.convexMeasureDef_126
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), core_arithmetic_le_lem_4034]
  have h_le_hyp_12972 : 0 ≤ s.convexMeasureDef_126 5 := by unfold Sc.convexMeasureDef_126; exact pow_nonneg (inv_nonneg.2 convexMeasureDef_642.le) _
  have matrix_mem_of_det_lem : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast linear_recurrence_eq_lem_476)
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := by exact_mod_cast linear_recurrence_eq_lem_476
  have primeZmodDef_38 : ∀ p : PolynomialRingsNs922 10 s.J, ((dist (A.primeDef_126 p.1 u) ((𝒮 p).convexMeasureDef_4 (uo p)) ≤ e ∧ WittSubspaceWeightNs2 (T.low p) c I δ (uo p)) ∧
      (∀ E' : ConvexMeasureNs2026.Data2 (A.res p.1).M k, Z.ArtinGaloisNs1788 p.1 E' → ∀ x : ℤ × ℤ, E'.MatrixLinearNs2764 (x.1, x.2) →
        dist (A.primeDef_126 p.1 (Z.convex_measure_eq_lem_120 (primeDef x))) (E'.convex_measure_eq_lem_120 (x.1, x.2)) ≤ s.convexMeasureDef_126 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.primeDef_126 p.1 y.matrix_linear_eq_lem_3254) ((𝒮 p).convexMeasureDef_4 (h_step_hyp_7286 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      MatrixLinearNs916.inj_eq_lem_62 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := MatrixLinearNs916.convexMeasureDef_14 (M := (A.res P).M) v hc (fun a => A.primeDef_126 P (E.z a)) E.R
      (fun a => MatrixLinearNs110.convex_measure_eq_lem_2164 _ (E.int a)) with h_exp_le_hyp_114
    have h_step_hyp_26672 : Z.ArtinGaloisNs1788 P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have abs_lt_lem_228 : dist (A.primeDef_126 P w) ((𝒮 p).convexMeasureDef_4 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.primeDef_126 P u) _).trans (add_le_add ((convex_measure_le_lem_2554 P w u).trans (by linarith only [h_step_hyp_38176])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y) ≤ 2 := by
        refine (convex_measure_le_lem_2554 P _ _).trans ?_
        rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_2252 A), abs_neg, mean']
        linarith only [h_step_hyp_22440]
      have h_step_hyp_21498 : E'.MatrixLinearNs2764 (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        MatrixLinearNs916.matrix_linear_prop_of_inj_lem_32 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' h_step_hyp_26672 (0, 1) h_step_hyp_21498
      have f2 := MatrixLinearNs916.zmod_eq_of_inj_lem_26 (𝒮 p) hc (fun a => A.primeDef_126 P (E.z a)) E.R
        (fun a => MatrixLinearNs110.convex_measure_eq_lem_2164 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have linear_recurrence_eq_lem_228 : ∑ a, dist (A.primeDef_126 P (E.z a)) ((𝒮 p).convexMeasureDef_4 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.primeDef_126 P (E.z a)) ((𝒮 p).convexMeasureDef_4 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [h_eq_hyp_752, convex_measure_eq_lem_3732, ConvexMeasureIncNs.convex_measure_eq_lem_6066, _root_.dist_smul]
          exact abs_lt_lem_228
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.primeDef_126 P y) ((𝒮 p).convexMeasureDef_4 (h_step_hyp_7286 p)) ≤ s.convexMeasureDef_126 5 + (2 + e) := by
        simp only [h_step_hyp_27210, hq, ↓reduceIte]
        rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, hy, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans linear_recurrence_eq_lem_228))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [linear_recurrence_eq_lem_486])]
        linarith only [this, mul_nonneg (sub_nonneg.2 linear_recurrence_eq_lem_486) h_le_hyp_12972]
      linarith only [dist_triangle (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y) ((𝒮 p).convexMeasureDef_4 (h_step_hyp_7286 p)), e1, e2, h_le_hyp_14924]
    · have h_dvd_hyp_98 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, core_arithmetic_le_lem_4034]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ ConvexMeasureNs1344 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, artin_galois_eq_lem_8704]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : PrimeZmodPrimeStruct P) ≠ ((v a : ℕ) : PrimeZmodPrimeStruct P)) →
          dist (A.primeDef_126 P ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.matrixLinearDef_38.convex_measure_eq_lem_120 ((x : PrimeZmodPrimeStruct P), 1)) ≤
            s.convexMeasureDef_126 5 := fun x hx => by
        have h_step_hyp_5548 : E.MatrixLinearNs2764 ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_le_hyp_1616] at h
          simp [matrixMatrixDef_262] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have h_step_hyp_29470 : E'.MatrixLinearNs2764 ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          MatrixLinearNs916.matrix_linear_prop_of_inj_lem_32 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' h_step_hyp_26672 ((x : ℤ), 1) h_step_hyp_29470
        have h_eq_hyp_8826 := h_step_hyp_29470
        rw [Int.cast_natCast, Int.cast_one] at h_eq_hyp_8826
        simp only [primeDef, Int.cast_natCast, Int.cast_one] at f
        rw [E.convex_measure_ne_zero_lem_170 h_step_hyp_5548, E'.convex_measure_ne_zero_lem_170 h_eq_hyp_8826, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact (mul_le_of_le_one_left dist_nonneg matrix_mem_of_det_lem).trans f
      have mv := CoreArithmeticNs24.core_arithmetic_le_of_prime_lem_26 P (m := k * m' - 1) h_dvd_hyp_98 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.matrixLinearDef_38.convex_measure_eq_lem_120 (x, 1))
        (fun a => ((v a : ℕ) : PrimeZmodPrimeStruct P)) hξ
      have h_eq_hyp_3796 := MatrixLinearNs916.matrix_linear_prop_lem_26 hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have h_step_hyp_63414 : dist (g P • A.primeDef_126 P w) (A.primeDef_126 P w) ≤ 3 * √Ψ + 2 * s.convexMeasureDef_126 5 := by
        rw [hΨ, ← h_eq_hyp_3796]
        exact mv
      rw [← ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p), ConvexMeasureIncNs.convex_measure_eq_lem_6066]
      have t1 : dist (g P • (𝒮 p).convexMeasureDef_4 (uo p)) (g P • A.primeDef_126 P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact abs_lt_lem_228
      linarith only [dist_triangle4 (g P • (𝒮 p).convexMeasureDef_4 (uo p)) (g P • A.primeDef_126 P w) (A.primeDef_126 P w) ((𝒮 p).convexMeasureDef_4 (uo p)),
        dist_comm (A.primeDef_126 P w) ((𝒮 p).convexMeasureDef_4 (uo p)), t1, h_step_hyp_63414, abs_lt_lem_228, h_le_hyp_14924]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.matrix_linear_le_lem_4]⟩
  have h_lt_hyp_952 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := log_height_finrank_log_le_lem_8 (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have norm_le_lem_540 : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.matrix_linear_le_lem_4]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [artin_galois_exists_lem_838, core_arithmetic_le_lem_4034])
  have hlk : (s.idealNormIdealDiscrDef_2 : ℝ) ≤ k := by rw [Sc.idealNormIdealDiscrDef_2, Real.coe_toNNReal _ convexMeasureDef_642.le]; exact artin_galois_exists_lem_838
  have h_step_hyp_16084 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (h_step_hyp_5540 a).trans (pow_le_pow_right₀ ConvexMeasureNs1344 (by norm_num))
  have h_log_hyp_526 : ∀ p, Q p → ConvexMeasureConeNs2 (IsPrimeLePred116 I') (h_step_hyp_7286 p) ∧ WittSubspaceWeightNs2 (T.low p) c I' (δ + 2) (h_step_hyp_7286 p) := fun p hq => by
    simp only [h_step_hyp_27210, hq, ↓reduceIte]
    have num := h_step_hyp_22446 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      MatrixLinearNs916.inj_eq_lem_62 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact h_step_hyp_50684 (T.low p) c i v num.1 num.2.1 h_lt_hyp_952 norm_le_lem_540 le_rfl hmem
      ((st.fix p).mono (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 sub))) h3 hlk h_step_hyp_16084 hinj
  have hnorm : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 - Ψ + 23 * s.lam * coeff_abs_eq_zero_lem s ^ 2 := by
    have hy0 : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 := by
      rw [FilteredRingGrading.convex_measure_eq_lem_4926 (convex_measure_eq_lem_2252 A)]
      linarith only [sq_nonneg y.integrable_integral_eq_of_tendsto_lem]
    have h_step_hyp_35230 : primeDef (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [primeDef]
    have h_submodule_mem_hyp_62 : y = (k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1) := by
      rw [hy, h_step_hyp_35230, E.convex_measure_ne_zero_lem_170 (h_step_hyp_35230 ▸ zmodZmodDef_144)]
      rfl
    have hr : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem u + 2 := by
      unfold norm_integral_eq_of_measurable_lem
      linarith only [dist_triangle w u 0, h_step_hyp_38176]
    rw [← h_submodule_mem_hyp_62] at h_le_hyp_1510
    exact MatrixLinearNs916.matrix_linear_le_lem_1730 (convex_measure_eq_zero_lem_728 u) (convex_measure_eq_zero_lem_728 w) hr hu artin_galois_exists_lem_838 core_arithmetic_le_lem_4034 (by linarith only [matrix_linear_prop_lem_1706]) h_le_hyp_1510 hy0
  refine ⟨Ψ, y.matrix_linear_eq_lem_3254, h_step_hyp_7286, ⟨linear_recurrence_eq_lem_644.mono (by linarith only [h_le_hyp_4890]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(primeZmodDef_38 p hp).2.1, (h_log_hyp_526 p (primeZmodDef_38 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (primeZmodDef_38 p hp).2.2⟩
  by_cases hq : Q p
  · exact (h_log_hyp_526 p hq).1
  · simp only [h_step_hyp_27210, hq, ↓reduceIte]
    exact fun h _ => convex_measure_eq_zero_lem_972 h

end Arithmetic2.E.CoreArithmeticNs4020
