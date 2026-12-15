module
public import Proofs.PolynomialRings.BinaryValuesPolynomialRingsNs436
public import Proofs.CoreArithmetic.BinaryValuesCoreArithmeticLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs1962

theorem matrix_linear_eq_of_mvpoly_poly_lem_434 (G : BinaryPolynomial) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem poly_deriv_abs_le_lem (G : BinaryPolynomial) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, matrix_linear_eq_of_mvpoly_poly_lem_434]
  simp

theorem abs_le_of_poly_deriv_lem (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem deriv_abs_le_lem_4 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem polynomial_rings_le_of_mvpoly_poly_lem_188 (f H : BinaryPolynomial) (k : ℕ) (hk : 1 ≤ k) (a b AlgClosureLoc6 h_ne_zero_hyp_520 c0 e0 CoreArithmeticNs966 : ℝ) (ha : 0 < a)
    (h_le_hyp_5262 : 0 < h_ne_zero_hyp_520) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (h_compact_hyp_6 : 1 ≤ CoreArithmeticNs966)
    (h_le_hyp_9416 : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ AlgClosureLoc6 * v ^ k)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u v : ℝ, |u - a * v| ≤ h_ne_zero_hyp_520 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (CoreArithmeticNs966 * matrix_linear_le_lem_4 z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 1 a (h_ne_zero_hyp_520 / 2) (c0 + 2 * |b| / h_ne_zero_hyp_520))
    (h_step_hyp_24646 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_ne_zero_hyp_520 / 2 * z.2 ∧ matrix_linear_le_lem_4 z ≤ (2 + a + h_ne_zero_hyp_520) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_hyp_520) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |AlgClosureLoc6| * (z.2 : ℝ) ^ k := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / h_ne_zero_hyp_520 := by positivity
  simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := hz
  rw [poly_deriv_abs_le_lem]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have log_height_finrank_log_le_lem_8 : matrix_linear_le_lem_4 z = 1 + |U| + |V| := by rw [matrix_linear_le_lem_4, hU, hV]
  simp only [hU, hV] at matrix_linear_eq_lem_13028 hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have h_lt_hyp_1560 : c0 < V := by linarith
  have h_step_hyp_40382 : |b| ≤ h_ne_zero_hyp_520 / 2 * V := by
    have h1 : 2 * |b| / h_ne_zero_hyp_520 < V := by linarith
    rw [div_lt_iff₀ h_le_hyp_5262] at h1
    linarith
  have h_le_hyp_7562 : matrix_linear_le_lem_4 z ≤ (2 + a + h_ne_zero_hyp_520) * V := by
    rw [log_height_finrank_log_le_lem_8, abs_of_pos hV0]
    have h_subset_hyp_164 : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + h_ne_zero_hyp_520 / 2 * V := by
      have := abs_le.1 matrix_linear_eq_lem_13028
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have h_eq_zero_hyp_76 : 1 ≤ matrix_linear_le_lem_4 z := by rw [log_height_finrank_log_le_lem_8]; linarith [abs_nonneg U, abs_nonneg V]
  have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      CoreArithmeticNs966 ^ i * (2 * V) ^ i * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z h_step_hyp_24646 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, poly_deriv_abs_le_lem, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (matrix_linear_le_lem_4 z ^ _), ← Real.rpow_mul h_step_hyp_51544, abs_of_pos hV0]
    have h1 : matrix_linear_le_lem_4 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le h_eq_zero_hyp_76 ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ matrix_linear_le_lem_4 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg h_step_hyp_51544 _
    have h4 : 0 ≤ CoreArithmeticNs966 ^ i := by positivity
    calc CoreArithmeticNs966 ^ i * matrix_linear_le_lem_4 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ CoreArithmeticNs966 ^ i * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have h_eq_hyp_6540 := polynomial_rings_le_of_mvpoly_poly_lem_152 U V (matrix_linear_eq_lem_13028.trans (by nlinarith)) h_lt_hyp_1560
  refine ⟨hV1, matrix_linear_eq_lem_13028, h_le_hyp_7562, ?_, ?_⟩
  · have h1 := h_eq_hyp_6540.trans (hchain k le_rfl)
    have h_le_hyp_12146 : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ CoreArithmeticNs966 ^ k * 2 ^ k * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ h_le_hyp_12146
      linarith
    have h_eq_hyp_96 : (matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ)) ^ 4 = matrix_linear_le_lem_4 z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_hyp_51544]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * matrix_linear_le_lem_4 z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (CoreArithmeticNs966 ^ k * 2 ^ k * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * (matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        h_eq_hyp_96] at this
    have h4 : (e0 * V) ^ 4 ≤ (CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * ((2 + a + h_ne_zero_hyp_520) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have h_cont_hyp_126 := abs_le_of_poly_deriv_lem (polyDef_10 V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624 => by
        rw [poly_deriv_eq_lem_124, hgk, poly_coeff_lt_lem_2]
        refine polynomial_rings_le_of_mvpoly_poly_lem_152 t V ?_ h_lt_hyp_1560
        have l1 : a * V - h_ne_zero_hyp_520 / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 matrix_linear_eq_lem_13028).1]) (by linarith [(abs_le.1 h_step_hyp_40382).1])) core_arithmetic_eq_lem_1284
        have sqrtNormIntegralDef : t ≤ a * V + h_ne_zero_hyp_520 / 2 * V :=
          le_trans polynomial_rings_eq_lem_2624 (max_le (by linarith [(abs_le.1 matrix_linear_eq_lem_13028).2]) (by linarith [(abs_le.1 h_step_hyp_40382).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [poly_coeff_lt_lem_2, poly_coeff_lt_lem_2] at h_cont_hyp_126
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := h_le_hyp_9416 V hV1
    have h_abs_le_hyp_134 : AlgClosureLoc6 * V ^ k ≤ |AlgClosureLoc6| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine h_cont_hyp_126.trans ((deriv_abs_le_lem_4 _ _).trans ?_)
    linarith

theorem polynomial_rings_le_lem_1570 {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have h_step_hyp_19976 : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (h_step_hyp_19976.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem polynomial_rings_prop_of_abs_lem_28 (f H : BinaryPolynomial) (k : ℕ) (S : Set (ℚ × ℚ)) (a b AlgClosureLoc6 h_ne_zero_hyp_520 e0 CoreArithmeticNs966 ArtinGaloisNs842 LinearRecurrenceNs138 ConvexMeasureGenNs K1 K2 PolynomialRingsNs1298 A1 : ℝ)
    (e : ℕ) (h_le_hyp_5262 : 0 < h_ne_zero_hyp_520) (he0 : 0 < e0) (h_compact_hyp_6 : 1 ≤ CoreArithmeticNs966) (h_lt_hyp_1914 : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (matrix_linear_eq_lem_6442 : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = CoreArithmeticNs966 ^ (k - 1) * 2 ^ (k - 1) / e0) (h_mvpoly_poly_eq_hyp_2 : PolynomialRingsNs1298 = |AlgClosureLoc6| / e0)
    (matrix_linear_exists_lem_288 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_ne_zero_hyp_520 / 2 * z.2 ∧ matrix_linear_le_lem_4 z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |AlgClosureLoc6| * (z.2 : ℝ) ^ k)
    (h_mem_hyp_258 : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ ArtinGaloisNs842 * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (h_ne_zero_hyp_520 / 2) * B + (2 * (h_ne_zero_hyp_520 / 2) * B) ^ (1 / e : ℝ)) ≤ LinearRecurrenceNs138 * N ^ (3 / 4 : ℝ))
    (h_step_hyp_9172 : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) + (K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) ^ (1 / e : ℝ)) ≤
        ConvexMeasureGenNs * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max ArtinGaloisNs842 0 * max LinearRecurrenceNs138 ConvexMeasureGenNs) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have h_le_hyp_4386 : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, h_step_hyp_21172⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) h_le_hyp_4386
  have val_fld_5392 : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, h_eq_hyp_7876, h_prod_eq_hyp_14, -⟩ := hT z0 h_step_hyp_21172
    obtain ⟨-, -, -, hV3, -⟩ := matrix_linear_exists_lem_288 z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le h_prod_eq_hyp_14 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_eq_hyp_7876 4) h_lt_hyp_1914
  have h_step_hyp_62646 : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max ArtinGaloisNs842 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (h_mem_hyp_258 s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, h_prod_eq_hyp_14, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with polynomial_rings_eq_of_mvpoly_poly_lem_560 | hlg
  · have h := h_step_hyp_62646 0 (2 * (h_ne_zero_hyp_520 / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, matrix_linear_eq_lem_13028, -⟩ := matrix_linear_exists_lem_288 z hs hHs
      rw [sub_zero]
      exact matrix_linear_eq_lem_13028.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max ArtinGaloisNs842 0 * (1 + B * (2 * (h_ne_zero_hyp_520 / 2) * B + (2 * (h_ne_zero_hyp_520 / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max ArtinGaloisNs842 0 * (LinearRecurrenceNs138 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN polynomial_rings_eq_of_mvpoly_poly_lem_560 he1 matrix_linear_eq_lem_6442) (le_max_right _ _)
      _ ≤ max ArtinGaloisNs842 0 * (max LinearRecurrenceNs138 ConvexMeasureGenNs * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_hyp_4386)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max ArtinGaloisNs842 0 * max LinearRecurrenceNs138 ConvexMeasureGenNs) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_hyp_4386
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have h_step_hyp_14068 : 0 ≤ R := Real.rpow_nonneg hAB _
    have h_step_hyp_53540 : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have h_le_hyp_6426 : 0 ≤ K2 := by rw [hK2]; positivity
    have h_le_hyp_5552 : 0 ≤ PolynomialRingsNs1298 := by rw [h_mvpoly_poly_eq_hyp_2]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := h_step_hyp_62646 b (K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, h_eq_hyp_7876, h_prod_eq_hyp_14, hV2⟩ := hT z hz
      obtain ⟨hV1, -, h_le_hyp_7562, -, h_cont_hyp_126⟩ := matrix_linear_exists_lem_288 z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by rw [matrix_linear_le_lem_4]; positivity
      have h_le_hyp_13792 : matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow h_step_hyp_51544 (h_le_hyp_7562.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (h_cont_hyp_126.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) =
          CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |AlgClosureLoc6| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, h_mvpoly_poly_eq_hyp_2, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have h_le_hyp_9008 : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le h_prod_eq_hyp_14 2
      have h_step_hyp_14024 : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact h_prod_eq_hyp_14
      have t1 : CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * matrix_linear_le_lem_4 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          CoreArithmeticNs966 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_13792 hA) h_eq_hyp_7876 (abs_nonneg _) (mul_nonneg hA h_step_hyp_14068)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA h_step_hyp_14068) (by linarith)) h_le_hyp_9008)
      have t2 : |AlgClosureLoc6| * (z.2 : ℝ) ^ k ≤ |AlgClosureLoc6| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) h_step_hyp_14024
      linarith
    calc (T.card : ℝ) ≤ max ArtinGaloisNs842 0 * (1 + B * ((K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) +
          (K2 * R * N / B ^ 2 + PolynomialRingsNs1298 / B) ^ (1 / e : ℝ))) := h
      _ ≤ max ArtinGaloisNs842 0 * (ConvexMeasureGenNs * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_step_hyp_9172 B N R e hB hN hlg.le val_fld_5392 h_step_hyp_14068 h_step_hyp_53540 he1 matrix_linear_eq_lem_6442) (le_max_right _ _)
      _ ≤ max ArtinGaloisNs842 0 * (max LinearRecurrenceNs138 ConvexMeasureGenNs * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_hyp_4386)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max ArtinGaloisNs842 0 * max LinearRecurrenceNs138 ConvexMeasureGenNs) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_hyp_4386

end PolynomialRingsNs1962

open PolynomialRingsNs1962 in
theorem polynomial_rings_eq_lem_4536 : IsPolynomialRingsEqPred1250 := by
  intro h_step_hyp_44430 h_step_hyp_57010 val_fld_256 h_step_hyp_9648 f k a hTop ha hirr IsPolyCoeffNatDegLePred6 hk h_step_hyp_6248
  have h_step_hyp_31798 : PolynomialRingsNs436 (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have h_step_hyp_6826 : core_arithmetic_eq_lem_258 f 1 (2 * k + 1) = polySuppCoeffDef_4 (2 * k + 1) f := by
    unfold core_arithmetic_eq_lem_258 polySuppCoeffDef_4
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((polySuppCoeffDef_4 (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← h_step_hyp_6826]; exact h_step_hyp_6248
  obtain ⟨b, AlgClosureLoc6, h_le_hyp_9416⟩ := deriv_abs_le_lem_2 f k a hk h_step_hyp_31798 hm'
  obtain ⟨h_ne_zero_hyp_520, c0, e0, h_le_hyp_5262, -, hc0, he0, hT⟩ := val_fld_256 f 1 (2 * k + 1) a hTop one_pos ha
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u v : ℝ, |u - a * v| ≤ h_ne_zero_hyp_520 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [h_step_hyp_6248] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, CoreArithmeticNs966, hH, h_compact_hyp_6, hch⟩ := h_step_hyp_44430 f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, matrix_linear_eq_lem_6442⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases IsPolyCoeffNatDegLePred6 with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨ArtinGaloisNs842, h_mem_hyp_258⟩ := h_step_hyp_9648 a e hirr he
  have hA1 : 0 < 2 + a + h_ne_zero_hyp_520 := by positivity
  obtain ⟨LinearRecurrenceNs138, hCs⟩ := core_arithmetic_le_lem_3504 (h_ne_zero_hyp_520 / 2) (by positivity)
  obtain ⟨ConvexMeasureGenNs, h_step_hyp_9172⟩ := core_arithmetic_le_lem_5072 ((CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_hyp_520) / e0 ^ 4) (2 * (2 + a + h_ne_zero_hyp_520))
    (CoreArithmeticNs966 ^ (k - 1) * 2 ^ (k - 1) / e0) (|AlgClosureLoc6| / e0) (by positivity) (by positivity) (by positivity)
  have matrix_linear_exists_lem_288 := polynomial_rings_le_of_mvpoly_poly_lem_188 f H k hk a b AlgClosureLoc6 h_ne_zero_hyp_520 c0 e0 CoreArithmeticNs966 ha h_le_hyp_5262 hc0 he0 h_compact_hyp_6 h_le_hyp_9416 polynomial_rings_le_of_mvpoly_poly_lem_152 hch
  have hcb : 0 ≤ 2 * |b| / h_ne_zero_hyp_520 := by positivity
  refine ⟨h_ne_zero_hyp_520 / 2, c0 + 2 * |b| / h_ne_zero_hyp_520, by positivity, by linarith, ?_⟩
  refine h_step_hyp_57010 f H _ (1 / 4) (max (max 1 ((CoreArithmeticNs966 ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_hyp_520) / e0 ^ 4))
    (max ArtinGaloisNs842 0 * max LinearRecurrenceNs138 ConvexMeasureGenNs)) 2 hH (by norm_num) ?_ ?_
    (polynomial_rings_prop_of_abs_lem_28 f H k _ a b AlgClosureLoc6 h_ne_zero_hyp_520 e0 CoreArithmeticNs966 ArtinGaloisNs842 LinearRecurrenceNs138 ConvexMeasureGenNs _ _ _ _ e h_le_hyp_5262 he0 h_compact_hyp_6 (by positivity) hA1 he1 matrix_linear_eq_lem_6442
      hk rfl rfl matrix_linear_exists_lem_288 h_mem_hyp_258 hCs h_step_hyp_9172)
  · intro z hz
    simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz h_step_hyp_24646
    obtain ⟨-, -, -, hV3, -⟩ := matrix_linear_exists_lem_288 z hz h_step_hyp_24646
    rw [Real.rpow_two]
    exact (polynomial_rings_le_lem_1570 (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Arithmetic2.Deduction.BinaryValues
