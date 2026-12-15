import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLe
import Proofs.ConvexMeasure.Chain2ConvexMeasureCone

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

section Order
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem core_arithmetic_eq_lem_15782 {δ : ℝ} {x y : (towerBound → Γ) → W.M.F} (h : IsConvexMeasureLePred118 δ x y) (c : ℝ≥0) :
    IsConvexMeasureLePred118 (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem core_arithmetic_eq_lem_23140 {δ δ' : ℝ} {x y : (towerBound → Γ) → W.M.F} (h : IsConvexMeasureLePred118 δ x y) (hδ : δ ≤ δ') :
    IsConvexMeasureLePred118 δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem core_arithmetic_eq_lem_2996 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun E => c • x E :=
  ⟨ConvexMeasureNs1908.convex_measure_eq_lem_2526 hx.eqv c, fun E hE => (hx.coreArithmeticDef_824 E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem core_arithmetic_prop_lem_3908 (hT : IsPrimeEqPred96) {b : ℝ} {x y z : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    (hy : ConvexMeasureStruct116 y)
    (hz : Eqv z) (h : Le x y) (h' : IsConvexMeasureLePred118 b y z) : IsConvexMeasureLePred118 (2 * b) x z :=
  convex_measure_iff_lem_148.2 fun E' h_exp_le_hyp_114 => by
    simpa using hT hx hy (hz.polynomial_rings_exists_lem h_exp_le_hyp_114) (val_iff_lem.1 h) (convex_measure_iff_lem_148.1 h' E' h_exp_le_hyp_114)

private theorem core_arithmetic_prop_lem_1900 (hT : IsPrimeEqPred96) {b : ℝ} {x y z : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    (hy : ConvexMeasureStruct116 y)
    (hz : Eqv z) (h : IsConvexMeasureLePred118 b x y) (h' : Le y z) : IsConvexMeasureLePred118 (2 * b) x z :=
  convex_measure_iff_lem_148.2 fun E' h_exp_le_hyp_114 => by
    simpa using hT hx hy (hz.polynomial_rings_exists_lem h_exp_le_hyp_114) h (convex_measure_iff_lem_148.1 (val_iff_lem.1 h') E' h_exp_le_hyp_114)

omit [NeZero p] in
private theorem log_card_le_lem_284 {x : (towerBound → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : ConvexMeasureStruct116 x)
    (h : Le x fun E => R • IsMvpolyPolyIdealEqZeroPred12 W E) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (IsMvpolyPolyIdealEqZeroPred12 W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := ConvexMeasureNs1908.log_card_le_lem_262 (core_arithmetic_eq_lem_2996 hx R⁻¹) h' hE
  rw [convex_measure_eq_lem_6884] at key
  have hR' : (0 : ℝ) < R := hR
  calc norm_integral_eq_of_measurable_lem (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section CoreArithmeticNs3364
variable [ConvexMeasureSitesNs] {n a : ℕ} {s : Sc}

private theorem matrix_linear_eq_lem_6056 (h : MatrixLinearNs106 n a s) :
    (10 : ℝ) ^ 6 ≤ coeff_abs_eq_zero_lem s ∧ (2 : ℝ) ^ n ≤ s.J ∧ coeff_abs_eq_zero_lem s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, matrix_linear_ne_zero_lem_686, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans hT
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := le_trans (by norm_num) ht
  have hE : coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 h.exponent).trans matrix_linear_ne_zero_lem_686
  have val_fld_1682 : 1 ≤ s.lam := (one_le_pow₀ core_arithmetic_eq_lem_1284).trans hE
  have h_le_hyp_4776 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ val_fld_1682 ConvexMeasureSitesNs.prop_fld_234).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ val_fld_1682 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by nlinarith)).trans hE, val_fld_1682, h_le_hyp_4776, hE⟩
  calc (2 : ℝ) ^ n ≤ coeff_abs_eq_zero_lem s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans h_le_hyp_4776)

private theorem core_arithmetic_prop_of_zmod_lem_50 (h : MatrixLinearNs106 n a s) {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X)
    (hq : s.matrix_linear_le_lem_4 n 10 1 ≤ q) : ArtinGaloisNs1154 s n 10 (core_arithmetic_iff_lem_206 X) := by
  obtain ⟨-, h_le_hyp_10318, -, val_fld_1682, h_le_hyp_4776, -⟩ := matrix_linear_eq_lem_6056 h
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := val_fld_1682.trans ((le_self_pow₀ val_fld_1682 (by norm_num)).trans h_le_hyp_4776)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.matrix_linear_le_lem_4 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.matrix_linear_le_lem_4, Sc.ArtinGaloisStruct12, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ matrix_eq_zero_lem_168)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := ConvexMeasureNs72.abs_le_lem_580 hm hX (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : matrixLinearDef_666 ((p.1 : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [matrixLinearDef_666, core_arithmetic_iff_lem_206]
  rw [hrs]
  refine hτ.trans ?_
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h_step_hyp_44514 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ h_step_hyp_44514]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 h_step_hyp_44514]
  linarith
end CoreArithmeticNs3364

section CoreArithmeticNs2644

private theorem sqrt_le_lem_74 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem core_arithmetic_le_lem_6112 {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ)
    (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (core_arithmetic_eq_lem_23628 : t ^ 6 ≤ ε ^ 3 * l) (h_le_hyp_11494 : 0 ≤ σ) (hσ1 : σ ≤ 1) (h_step_hyp_2780 : σ ^ 2 = t * ε)
    (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (matrix_eq_zero_lem_168 : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) +
        (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := le_trans (by norm_num) ht
  have polynomial_rings_eq_lem_2624 : 1 ≤ t ^ 2 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hP0 : 0 ≤ P := by linarith
  have h_lt_hyp_894 : 0 ≤ ρ := by linarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_eq_hyp_2690 : t * ε ≤ 1 := by rw [← h_step_hyp_2780]; nlinarith
  have prop_fld_734 : ε ≤ 1 := by nlinarith
  have h_le_hyp_14060 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le h_le_hyp_11494 two_ne_zero).1 (by rw [h_step_hyp_2780]; nlinarith)
  have h_step_hyp_29500 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have h_step_hyp_1722 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) polynomial_rings_eq_lem_2624
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have val_fld_1682 : 1 ≤ l := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ l := by linarith
  have h_le_hyp_3184 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h_le_hyp_90 : t ^ 6 ≤ ε * l := core_arithmetic_eq_lem_23628.trans (mul_le_mul_of_nonneg_right h_le_hyp_3184 h_ne_zero_hyp_608)
  have h_le_hyp_700 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have h_le_hyp_9548 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have h_le_hyp_7418 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have h_le_hyp_14396 : 30 ≤ P * σ * l := h_le_hyp_7418.trans hed
  have h_step_hyp_62048 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have h_eq_hyp_7050 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [h_step_hyp_2780]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h_eq_hyp_7050 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_7418 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_lem_74 (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have det_eq_lem_132 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_lem_74 (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left h_step_hyp_62048 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt h_lt_hyp_894
    have linear_recurrence_eq_lem_228 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have h_step_hyp_29196 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have h_step_hyp_12360 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed h_lt_hyp_894
  have h_le_hyp_5354 : 30 ≤ ρ * (P * ε * l) := h_le_hyp_7418.trans (le_mul_of_one_le_left (by positivity) hρ)
  have h_le_hyp_2786 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have h_step_hyp_17510 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have h_eq_hyp_8912 := mul_le_mul_of_nonneg_left hs1 h_lt_hyp_894
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have h_le_hyp_8102 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have h_eq_hyp_4868 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le val_fld_1682 polynomial_rings_eq_lem_2624
  have h_le_hyp_11454 : 1 ≤ l ^ 255 := one_le_pow₀ val_fld_1682
  have h_le_hyp_6844 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ val_fld_1682 (by norm_num)
  have h_le_hyp_7172 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ val_fld_1682 (by norm_num)
      _ ≤ J := matrix_eq_zero_lem_168
  have h_le_hyp_8844 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have h_le_hyp_7798 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 polynomial_rings_eq_lem_2624
  have h_step_hyp_41014 : 18 * P * t ^ 2 ≤ l := by linarith
  have h_le_hyp_11598 : 20 * (ρ * P) ≤ l := by linarith
  have h_eq_hyp_32 : 9 * P ≤ l := by linarith
  have h_eq_hyp_2400 := mul_le_mul_of_nonneg_right h_step_hyp_41014 h_ne_zero_hyp_608
  have h_eq_hyp_5498 := mul_le_mul_of_nonneg_right hl h_ne_zero_hyp_608
  have h_le_hyp_8204 := mul_le_mul_of_nonneg_right h_le_hyp_11598 (by positivity : 0 ≤ l ^ 255)
  have h_le_hyp_4248 := mul_le_mul_of_nonneg_right h_eq_hyp_32 (by positivity : 0 ≤ l ^ 255)
  have h_log_hyp_334 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have h_le_hyp_12510 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have h_le_hyp_11020 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have h_le_hyp_2370 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have h_eq_hyp_6172 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨h_le_hyp_7418, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by
      linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end CoreArithmeticNs2644

private theorem abs_zmod_le_lem_6 {q : ℕ} [NeZero q] (X : towerBound → ZMod q)
    (ω : towerBound) : |(core_arithmetic_iff_lem_206 X ω : ℝ)| ≤ q := by
  simp only [core_arithmetic_iff_lem_206]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem core_arithmetic_prop_lem_1134 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70)
    (h_step_hyp_4670 : CoreArithmeticWordNs)
    (h_step_hyp_38186 : CoreArithmeticNs3830) (h_step_hyp_33292 : CoreArithmeticNs1102) (h_step_hyp_51408 : CoreArithmeticNs2464)
    (h_step_hyp_48808 : CombinatoricsGraphNs88)
    (h_step_hyp_6332 : CoreArithmeticNs2458) (h_step_hyp_28716 : IsPrimeEqPred96) (h_step_hyp_31876 : IsPrimeZmodNePred2)
    (h_step_hyp_36158 : CoreArithmeticNs1570) (h_step_hyp_41140 : IsPrimeZmodLePred4) (h_step_hyp_6600 : IsPrimeZmodLePred14) :
        IsCoreArithmeticLePred458 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, h_submodule_mem_hyp_62, h_step_hyp_10622, hyL⟩ := h1
  obtain ⟨y', h_step_hyp_14614, h_step_hyp_32648, h_step_hyp_53756⟩ := h0
  have CoreArithmeticStruct18 := h_step_hyp_22446 hadm
  obtain ⟨h_le_hyp_10326, h_step_hyp_62840, core_arithmetic_eq_lem_23628, hsq, -, -, h_step_hyp_28836, diff_on_diff_exists_lem_8⟩ := h_step_hyp_35164 hadm
  obtain ⟨ht, -, h_step_hyp_20126, val_fld_1682, h_le_hyp_4776, matrix_linear_eq_lem_5150⟩ := matrix_linear_eq_lem_6056 hadm
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := le_trans (by norm_num) ht
  have matrix_linear_exists_lem_1318 : 0 ≤ coeff_abs_eq_zero_lem s := by linarith
  have h_le_hyp_2562 : (1 : ℝ) ≤ card_le_lem_296 n a s := by exact_mod_cast h_le_hyp_10326
  have hε : 0 < expDef_4 n a s := pow_pos (inv_pos.2 (by linarith)) _
  have h_le_hyp_10286 : 1 ≤ wittSubspaceDef_534 a s := by linarith
  have h_le_hyp_11494 := Real.sqrt_nonneg (coeff_abs_eq_zero_lem s * expDef_4 n a s)
  have hσ1 : √(coeff_abs_eq_zero_lem s * expDef_4 n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) h_le_hyp_10286]
  have h_step_hyp_2780 : √(coeff_abs_eq_zero_lem s * expDef_4 n a s) ^ 2 = coeff_abs_eq_zero_lem s * expDef_4 n a s := Real.sq_sqrt (by positivity)
  have h_log_ne_zero_hyp : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)).trans hadm.ok.1
  have h_eq_hyp_6070 : 40 * (card_le_lem_296 n a s : ℝ) * wittSubspaceDef_534 a s ^ k * coeff_abs_eq_zero_lem s ^ 2 ≤ s.lam := by
    have h_eq_hyp_736 : (card_le_lem_296 n a s : ℝ) = 8 * n * coeff_abs_eq_zero_lem s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : wittSubspaceDef_534 a s ^ k ≤ coeff_abs_eq_zero_lem s ^ ((2 * a + 2) * n) := by
      rw [wittSubspaceDef_534, ← pow_mul]
      exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (Nat.mul_le_mul_left _ (by omega))
    have h_le_hyp_6466 : (320 : ℝ) ≤ coeff_abs_eq_zero_lem s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [h_eq_hyp_736]
    calc 40 * (8 * n * coeff_abs_eq_zero_lem s ^ (2 * a)) * wittSubspaceDef_534 a s ^ k * coeff_abs_eq_zero_lem s ^ 2
        ≤ 40 * (8 * coeff_abs_eq_zero_lem s * coeff_abs_eq_zero_lem s ^ (2 * a)) * coeff_abs_eq_zero_lem s ^ ((2 * a + 2) * n) * coeff_abs_eq_zero_lem s ^ 2 := by gcongr
      _ = 320 * coeff_abs_eq_zero_lem s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ coeff_abs_eq_zero_lem s ^ 3 * coeff_abs_eq_zero_lem s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = coeff_abs_eq_zero_lem s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by nlinarith)
      _ ≤ s.lam := matrix_linear_eq_lem_5150
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070, h_ne_zero_hyp_1104, h_le_hyp_3226, h_le_hyp_20, h_step_hyp_17970, h_ne_zero_hyp_1738, h_ne_hyp_386⟩ :=
    core_arithmetic_le_lem_6112 (e := wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam)
        (d := wittSubspaceDef_534 a s ^ k * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam) ht h_le_hyp_2562
      h_step_hyp_62840 hε core_arithmetic_eq_lem_23628 h_le_hyp_11494 hσ1 h_step_hyp_2780 (one_le_pow₀ h_le_hyp_10286) h_eq_hyp_6070 h_le_hyp_4776 rfl rfl
  rw [← show s.convexMeasureDef_126 1 = s.lam⁻¹ ^ 1 from rfl] at h_ne_zero_hyp_1104 h_le_hyp_3226
  set θ := convexMeasureDef_858 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2 with h_step_hyp_38700
  have h7 : ∀ p : PolynomialRingsNs922 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (CoreArithmeticStruct18 p).1.computable_eq_lem_80
  choose y₄ h_step_hyp_61204 using fun p => h_step_hyp_33292 (W := (𝒮 p).W) θ (h7 p) (h_submodule_mem_hyp_62 p) (h_step_hyp_14614 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ coreArithmeticDef_1002 n a s := add_nonneg (by unfold IsConvexMeasureLePred; positivity) (by positivity)
    rw [h_step_hyp_38700, convexMeasureDef_858, Real.coe_toNNReal', h_log_ne_zero_hyp]
    exact max_le (by nlinarith) (by linarith)
  have h_step_hyp_28602 : ∀ {i i' : ℕ}, i ≤ i' → s.matrix_linear_le_lem_4 n 10 i ≤ s.matrix_linear_le_lem_4 n 10 i' := fun h => by
    have hb : 1 ≤ s.ArtinGaloisStruct12 n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := val_fld_1682.trans ((le_self_pow₀ val_fld_1682 (by norm_num)).trans h_le_hyp_4776)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have h_eq_hyp_4508 := s.convex_measure_le_lem_1610 n 10 1
  have h_eq_hyp_9150 := s.convex_measure_le_lem_1610 n 10 (2 * n + 50 - k)
  have : NeZero (s.matrix_linear_le_lem_4 n 10 1) := ⟨by omega⟩
  have : NeZero (s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := polynomial_rings_exists_lem_66 h_eq_hyp_9150 h_eq_hyp_4508 (val_fld_4726 := 0) (val_fld_2586 := 1) fun h =>
      Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : MatrixLinearNs1134 B.X := Chain2.convex_measure_eq_lem_2088 h_eq_hyp_9150 B.val_fld_4726
  have hY : MatrixLinearNs1134 B.Y := Chain2.convex_measure_eq_lem_2088 h_eq_hyp_4508 B.val_fld_2586
  have h_step_hyp_45552 : MatrixLinearNs1134 B.MatrixLinearNs2568 := hX.convex_measure_eq_lem_1760 _
  have h1K : s.matrix_linear_le_lem_4 n 10 1 ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) := h_step_hyp_28602 (by omega)
  obtain ⟨u1, h_step_hyp_15950, h_step_hyp_44892⟩ := hyL (core_arithmetic_iff_lem_206 B.X) (core_arithmetic_prop_of_zmod_lem_50 hadm hX h1K) (abs_zmod_le_lem_6 B.X)
  obtain ⟨u0, h_mem_hyp_2770, h_step_hyp_8918⟩ := h_step_hyp_53756 (core_arithmetic_iff_lem_206 B.Y) (core_arithmetic_prop_of_zmod_lem_50 hadm hY le_rfl)
    fun ω => (abs_zmod_le_lem_6 B.Y ω).trans (by exact_mod_cast h_step_hyp_28602 (by omega))
  obtain ⟨u, b, hu, h_step_hyp_35122, h_step_hyp_49306⟩ := h_step_hyp_4670 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ)
      (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ h_step_hyp_15950 h_mem_hyp_2770 polynomial_rings_not_lem_24 convexMeasureDef_106 n1
        (fun p => ⟨h_submodule_mem_hyp_62 p, h_step_hyp_14614 p⟩) h_step_hyp_61204 h_step_hyp_44892 h_step_hyp_8918
  have hJ1 : (1 : ℝ) ≤ s.J := val_fld_1682.trans ((le_self_pow₀ val_fld_1682 (by norm_num)).trans h_le_hyp_4776)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : PolynomialRingsNs922 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (CoreArithmeticStruct18 p).2.2.2.trans (by
      have : (s.matrix_linear_le_lem_4 n 10 1 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) := by exact_mod_cast h_step_hyp_28602 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 1)])
  have hsize : ∀ p : PolynomialRingsNs922 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤
      2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (CoreArithmeticStruct18 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.matrix_linear_le_lem_4 n 10 1 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) := by
        exact_mod_cast h_step_hyp_28602 (by omega)
      linarith only [this, h2, h3]
    · have := h_step_hyp_28836 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤
            2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by
        exact_mod_cast h_step_hyp_28602 (by omega)
      have hpos : (0 : ℝ) < s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) := by
        exact_mod_cast (by omega : 0 < s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k))
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.convex_measure_le_lem_1610 n 10 (3 * n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have h_le_hyp_8448 : s.lam ≤ s.J := (le_self_pow₀ val_fld_1682 (by norm_num)).trans h_le_hyp_4776
      calc Real.log (s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) :=
            Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) :=
            le_mul_of_one_le_left h_ne_zero_hyp_608 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [diff_on_diff_exists_lem_8, h_step_hyp_20126, h_le_hyp_8448]
  have h_step_hyp_45496 : ∀ p, SchemesCurvesNs10 B.MatrixLinearNs2568 id (b p) (j + 1) (2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ)) s.J :=
      fun p =>
    ⟨h_step_hyp_45552.1, h_step_hyp_45552, h_step_hyp_35122 p, hsize p⟩
  have h_step_hyp_6920 : ∀ p, SchemesCurvesNs10 B.MatrixLinearNs2568 id (card_le_lem_296 n a s • b p) (j + 1)
      (2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨h_step_hyp_45552.1, h_step_hyp_45552, ConvexMeasureNs1908.convex_measure_eq_lem_7566 (h_step_hyp_35122 p) _, hsize p⟩
  have h_zmod_eq_hyp_44 := fun p (hp : ∀ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E →
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam)) =>
    h_step_hyp_31876 (card_le_lem_296 n a s) (CoreArithmeticStruct18 p).1 hj1 (h_step_hyp_45496 p) (h_step_hyp_61204 p).1 (hpn p) hp
  choose Y h_log_le_hyp_598 using fun p => h_step_hyp_36158 (W := (𝒮 p).W) s.idealNormIdealDiscrDef_2 (h_step_hyp_6920 p)
  have h_step_hyp_56812 : ConvexMeasureNs2124 (2 * (9 * wittSubspaceDef_534 a s ^ k * expDef_4 n a s) + s.convexMeasureDef_126 1) fun p =>
      dist (A.primeDef_126 p.1 (card_le_lem_296 n a s • u)) ((𝒮 p).convexMeasureDef_4 (card_le_lem_296 n a s • b p)) ≤
        card_le_lem_296 n a s * (7 * (wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam)) ∧
      ConvexMeasureNs2114 B.MatrixLinearNs2568 id (card_le_lem_296 n a s • b p) (j + 1) (2 * (s.matrix_linear_le_lem_4 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * card_le_lem_296 n a s * (12 * (wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam))) :=
    h_step_hyp_49306.mono le_rfl fun p hp => ⟨by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left hp.1 (card_le_lem_296 n a s).2, (h_zmod_eq_hyp_44 p hp.2.2).1⟩
  obtain ⟨h_step_hyp_61192, h_step_hyp_44384⟩ := h_step_hyp_38186 (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1)
      (Q := s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k))
    (Z := B.MatrixLinearNs2568) (x := id) (v := card_le_lem_296 n a s • u) (b := fun p => card_le_lem_296 n a s • b p) (Y := Y) hA hadm
        (by omega) (by omega)
    hj1 (h_step_hyp_28602 (by omega)) (hu.smul hA _) polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756 h_step_hyp_6920 h_log_le_hyp_598 h_step_hyp_56812
  refine ⟨Y, fun p => (h_log_le_hyp_598 p).1, ?_, fun V hV h_step_hyp_15584 => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at h_step_hyp_15584
    obtain ⟨w, hw, h_finrank_le_hyp_36⟩ := h_step_hyp_44384 V hV h_step_hyp_15584
    rw [pow_succ (wittSubspaceDef_534 a s) k]
    exact ⟨w, hw.mono polynomial_rings_le_lem_1080 val_fld_6070, h_finrank_le_hyp_36.mono h_le_hyp_3226 h_ne_hyp_386⟩
  rw [pow_succ (wittSubspaceDef_534 a s) k, Nat.add_sub_add_right]
  refine (((h_step_hyp_10622.core_arithmetic_eq_lem_264 h_step_hyp_32648).core_arithmetic_eq_lem_264 h_step_hyp_49306).core_arithmetic_eq_lem_264 h_step_hyp_61192).mono h_ne_zero_hyp_1104 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ =>
      ⟨?_, ?_, fun E hE => (Hp E hE).trans h_ne_zero_hyp_1738⟩
  ·
    obtain ⟨matrixLinearDef_828, h_ne_zero_hyp_30, h_step_hyp_22312⟩ := h_step_hyp_48808 (L := T.low p) (CoreArithmeticStruct18 p).1 (CoreArithmeticStruct18 p).2.2.1
        (CoreArithmeticStruct18 p).2.1 h_le_hyp_10326 rfl hjn
    have h_eq_hyp_6310 := (h_step_hyp_51408 (h7 p) h_ne_zero_hyp_30 (h_submodule_mem_hyp_62 p) (h_step_hyp_14614 p) (h_step_hyp_61204 p) matrix_linear_exists_lem_1318 Hc.2.1).1 H1.1 H0.1
    have r := core_arithmetic_eq_lem_2996 h_ne_zero_hyp_30.convex_measure_eq_lem_1910.1 s.idealNormIdealDiscrDef_2
    have matrix_linear_eq_zero_lem_228 := core_arithmetic_prop_lem_3908 h_step_hyp_28716 r.eqv (core_arithmetic_eq_lem_2996 h_ne_zero_hyp_30.convex_measure_eq_lem_1910.2.2 _)
      (ConvexMeasureNs1908.convex_measure_eq_lem_2526 (h_step_hyp_61204 p).1 _) h_step_hyp_22312 (core_arithmetic_eq_lem_15782 h_eq_hyp_6310 (card_le_lem_296 n a s))
    have lm := h_step_hyp_41140 (CoreArithmeticStruct18 p).1 hj1 (h_step_hyp_6920 p) (h_log_le_hyp_598 p) r (h_ne_zero_hyp_30.le.1.smul s.idealNormIdealDiscrDef_2)
      ((h_zmod_eq_hyp_44 p Hc.2.2).2.1 _ _ r.eqv (h_ne_zero_hyp_30.le.1.smul s.idealNormIdealDiscrDef_2) matrix_linear_eq_zero_lem_228)
    exact core_arithmetic_eq_lem_23140 lm (by rw [h_log_ne_zero_hyp]; exact h_le_hyp_20)
  ·
    obtain ⟨val_fld_1148, h_mem_hyp_3974, h_step_hyp_14162, h_step_hyp_24824⟩ := h_step_hyp_6332 (L := T.high p) (i := j - k) (j := j) (CoreArithmeticStruct18 p).1
        (CoreArithmeticStruct18 p).2.2.1 h_le_hyp_10326
      (Nat.sub_le j k) hjn
    have h_eq_hyp_2666 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at h_eq_hyp_2666
    have matrix_linear_eq_lem_346 := (h_step_hyp_51408 (h7 p) h_mem_hyp_3974 (h_submodule_mem_hyp_62 p) (h_step_hyp_14614 p) (h_step_hyp_61204 p) matrix_linear_exists_lem_1318 Hc.2.1).2 h_eq_hyp_2666 H0.2.1
    have hR : (0 : ℝ≥0) < convexMeasureDef_912 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2 :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, h_log_ne_zero_hyp]; linarith) (CoreArithmeticStruct18 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ coeff_abs_eq_zero_lem s := by
      refine sqrt_le_lem_74 matrix_linear_exists_lem_1318 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have h_step_hyp_61772 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right h_step_hyp_61772 hp0).trans (CoreArithmeticStruct18 p).1.artinGaloisDef_934.1
    have h_step_hyp_16176 : ∀ E : towerBound → ZMod ((p.1 : ℕ) ^ (j + 1)), MatrixLinearNs1134 E →
        norm_integral_eq_of_measurable_lem (card_le_lem_296 n a s • val_fld_1148 E) ≤ 2 * card_le_lem_296 n a s * s.idealNormIdealDiscrDef_2 * coeff_abs_eq_zero_lem s := fun E hE => by
      rw [convex_measure_eq_lem_6884, h_log_ne_zero_hyp]
      have h1 := log_card_le_lem_284 hR h_mem_hyp_3974.convex_measure_eq_lem_1910.2.2 h_mem_hyp_3974.le.2.2 hE
      have h2 : (convexMeasureDef_912 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2 : ℝ) ≤ 2 * s.lam := by
        rw [← h_log_ne_zero_hyp]; exact_mod_cast (CoreArithmeticStruct18 p).1.le.2.2
      have h3 : norm_integral_eq_of_measurable_lem (val_fld_1148 E) ≤ 2 * s.lam * coeff_abs_eq_zero_lem s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (card_le_lem_296 n a s : ℝ) * norm_integral_eq_of_measurable_lem (val_fld_1148 E) ≤ card_le_lem_296 n a s * (2 * s.lam * coeff_abs_eq_zero_lem s) :=
            mul_le_mul_of_nonneg_left h3 (card_le_lem_296 n a s).2
        _ = _ := by ring
    have h_eq_hyp_7750 := h_step_hyp_6600 (CoreArithmeticStruct18 p).1 hj1 (h_step_hyp_6920 p) (h_log_le_hyp_598 p) (core_arithmetic_eq_lem_2996 h_mem_hyp_3974.convex_measure_eq_lem_1910.2.2 _) h_le_hyp_10326 h_step_hyp_16176 h_step_hyp_14162
      ((h_zmod_eq_hyp_44 p Hc.2.2).2.2 val_fld_1148 _ matrix_linear_eq_lem_346) Hp
    have hz : ConvexMeasureStruct116 (IsAbsPropPred (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).convex_measure_eq_lem_1910
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (h_step_hyp_6332 (L := T.high p) (i := i) (j := j) (CoreArithmeticStruct18 p).1 (CoreArithmeticStruct18 p).2.2.1 h_le_hyp_10326
            (by omega) hjn).choose_spec.1.convex_measure_eq_lem_1910.1
    have val_sum_le_lem_4 := core_arithmetic_prop_lem_1900 h_step_hyp_28716 (h_log_le_hyp_598 p).1 h_step_hyp_14162 (ConvexMeasureNs1908.convex_measure_eq_lem_2526 hz.eqv _) h_eq_hyp_7750 h_step_hyp_24824
    exact core_arithmetic_eq_lem_23140 val_sum_le_lem_4 (by rw [h_log_ne_zero_hyp]; exact h_step_hyp_17970)

end Arithmetic2.E.CoreArithmeticNs4020
