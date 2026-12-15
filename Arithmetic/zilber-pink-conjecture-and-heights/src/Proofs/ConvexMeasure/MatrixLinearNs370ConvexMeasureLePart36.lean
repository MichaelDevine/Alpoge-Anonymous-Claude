module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsLogLePred30 IsRat convex_measure_le_lem_436 convex_measure_le_lem_2242 convex_measure_le_of_log_sum_lem convex_measure_le_lem_2554)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124 (convex_measure_eq_lem_962 polynomial_rings_eq_zero_of_mvpoly_poly_lem_48)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (convexMeasureDef_126)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem convex_measure_le_lem_2344 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : logDef_2 C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold logDef_2
  linarith

theorem convex_measure_prop_lem_1652 {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.MatrixLinearNs2764 (primeDef (Q, 1)) := by
  have h := matrix_linear_prop_lem_318 E.toData2 (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [primeDef] using h

theorem log_sum_le_lem_76 (hA : IsLogLePred30 d C) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 *
        (∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) + (k + 1) * logDef_2 C k R E.H := by
  have h_eq_hyp_7622 : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [h_eq_hyp_7622, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [MatrixLinearNs110.WittSubspaceNs624.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.val_fld_4950 E R ((Q : ℤ), 1) (MatrixLinearNs110.ConvexMeasureNs.triv A) hR isCoprime_one_right
    (convex_measure_prop_lem_1652 E hg hQ) (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.convex_measure_eq_zero_lem_158] at h₁
  rw [h_eq_hyp_7622] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem log_sum_eventually_lem_4 (hA : IsLogLePred30 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 *
        (∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [convex_measure_eventually_lem_46 (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk h_step_hyp_27298
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := log_sum_le_lem_76 hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (convex_measure_le_lem_2344 hC hlc hk h_step_hyp_27298) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def convexMeasureDef_222 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.ConvexMeasureReductionNs2 (z v))
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) : MatrixLinearNs110.WittSubspaceNs624 A k where
  toData2 := injDef_72 (fun v w h => by simpa [coreArithmeticDef_22, Fin.ext_iff] using h) z R hz
  submoduleZmodDef_2 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem convex_measure_dvd_of_log_lem (C₁ : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [convex_measure_le_lem_436 h₀, convex_measure_le_lem_2518, convex_measure_eventually_lem_42 (2 * (|C₁| + 1))]
    with s hn ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ matrix_eq_zero_lem_168 k Q hQ hk diff_on_diff_exists_lem_8
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ IsPrimeCardLePred C₀ s.J := by
    have h_lt_hyp_1466 : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul matrix_eq_zero_lem_168 (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) h_lt_hyp_1466
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le h_le_hyp_4776 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (ConvexMeasureNs2124.convex_measure_eq_lem_962 fun v : Fin k => ConvexMeasureNs2124.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 (ε := s.convexMeasureDef_126 2) (by omega) ?_).mono ?_
    fun _ => id
  · have core_arithmetic_eq_lem_15176 : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.convexMeasureDef_126, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.convexMeasureDef_126, Sc.convexMeasureDef_126, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem ideal_mem_lem_230 : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs2026.ConvexMeasureNs836 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧ d.D z ≤ lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => ∀ a b, dist (A.primeDef_126 p.1 z) (zmodDef_76 s.IsConvexMeasureLePred s.lam • (a ⊞₂ b)) ≤
        lo s.IsConvexMeasureLePred s.lam * (dist (A.primeDef_126 p.1 y₁) a + dist (A.primeDef_126 p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := convex_measure_le_lem_2242 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, convex_measure_le_lem_3912, convex_measure_le_lem_3816 8 1, convex_measure_eventually_lem_10 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ h_le_hyp_11480 h_le_hyp_440
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.IsConvexMeasureLePred s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have h_eq_hyp_3760 : ((zmodDef_76 s.IsConvexMeasureLePred s.lam : ℝ≥0) : ℝ) = lo s.IsConvexMeasureLePred s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, h_step_hyp_28538, -, convexMeasureDef_102⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) h_le_hyp_11480 h_le_hyp_440
  have hs := h_step_hyp_28538.smul hA (zmodDef_76 s.IsConvexMeasureLePred s.lam)
  rw [h_eq_hyp_3760] at hs
  set ρ := ⌈lo s.IsConvexMeasureLePred s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have h_le_hyp_2296 : 0 ≤ lo s.IsConvexMeasureLePred s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, IsConvexMeasureLePred64, hD, sum_ne_zero_of_abs_lem, mean⟩ := hs.convex_measure_prop_lem hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.IsConvexMeasureLePred s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, convex_measure_iff_lem_166.1 IsConvexMeasureLePred64, ?_, by linarith, hD,
    convexMeasureDef_102.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one h_le_hyp_2296
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.primeDef_126 p.1 (zmodDef_76 s.IsConvexMeasureLePred s.lam • w)) (zmodDef_76 s.IsConvexMeasureLePred s.lam • (a ⊞₂ b)) ≤
        lo s.IsConvexMeasureLePred s.lam * (s.convexMeasureDef_126 1 + (dist (A.primeDef_126 p.1 y₁) a + dist (A.primeDef_126 p.1 y₂) b)) := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_3760]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (convex_measure_eq_lem_7224 _ _ _ _))) hlo
    have e₃ : lo s.IsConvexMeasureLePred s.lam * s.convexMeasureDef_126 1 ≤ 1 := by
      rw [Sc.convexMeasureDef_126, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [convex_measure_le_lem_2554 p.1 z (zmodDef_76 s.IsConvexMeasureLePred s.lam • w),
      dist_triangle (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 (zmodDef_76 s.IsConvexMeasureLePred s.lam • w)) (zmodDef_76 s.IsConvexMeasureLePred s.lam • (a ⊞₂ b))]

theorem log_sum_le_lem_74 (C₁ : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 1) fun p => ∀ x, dist (A.primeDef_126 p.1 ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))))
      ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) x Q)) ≤ ∑ v, dist (A.primeDef_126 p.1 (z v)) ((𝒮 p).convexMeasureDef_4 (x v)) + 1 := by
  filter_upwards [convex_measure_le_of_log_sum_lem hA h₀ 5, convex_measure_dvd_of_log_lem h₀ C₁, convex_measure_le_lem_2518, convex_measure_lt_lem_288] with
    s fib nd ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ ⟨_, _, h_step_hyp_53266, h_step_hyp_37042⟩ 𝒮 k z R Q hf hz hQ hk hR diff_on_diff_exists_lem_8 hD
  set E := convexMeasureDef_222 z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by simp [E, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, convexMeasureDef_222, injDef_72]
  have hH : E.H = k := rfl
  have h_le_hyp_14672 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have h_mem_hyp_1610 : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have h_log_hyp_218 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.lam ^ 5 := by
    rw [h_eq_hyp_1778, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.convexMeasureDef_126 1 ≤ 1 := by rw [Sc.convexMeasureDef_126, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have matrix_linear_eq_lem_12402 := h_step_hyp_37042 (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [h_eq_hyp_1778]; nlinarith) h_log_hyp_218 hD).core_arithmetic_eq_lem_264 (nd k Q hQ hk diff_on_diff_exists_lem_8)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (h_le_hyp_4776.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : ConvexMeasureNs2026.Data2 (A.res p.1).M k :=
    injDef_72 (inj_eq_lem_146 _ p.1.1 hkp) (fun v => A.primeDef_126 p.1 (z v)) R
      fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 _ (hz v)
  have off : E'.MatrixLinearNs2764 (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    matrix_linear_prop_lem_318 E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.convex_measure_eq_lem_120 ((Q : ℤ), (1 : ℤ))) ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) x Q)) ≤
      ∑ v, dist (A.primeDef_126 p.1 (z v)) ((𝒮 p).convexMeasureDef_4 (x v)) :=
    core_arithmetic_le_lem_2512 (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1)))) (E'.convex_measure_eq_lem_120 ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) x Q))]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
