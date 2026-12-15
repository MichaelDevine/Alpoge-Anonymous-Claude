module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs1284ContSumZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1190
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def IsMeasurableExistsPred2 (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem convex_measure_le_lem_1178 (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def log_height_sum_le_lem_24 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ConvexMeasureNs188.rho r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem sum_integral_eq_of_prime_zmod_lem [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 =
      ∫ μ in matrix_linear_eq_lem_80 p, ∑ i, log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2 ∂zmodDef_38 p := by
  simp only [bound, log_height_sum_le_lem_24, AnalyticZeroFree.Cone.zmodZmodDef_270, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Nat.zero_lt_one, ite_true]

theorem abs_sum_le_of_zmod_lem_6 (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * zmodZmodDef_106 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := abs_sum_eq_zero_lem_14 N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem abs_le_lem_1672 (i : Fin (r + 1)) : |ConvexMeasureNs188.rho r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [ConvexMeasureNs188.rho]
  rw [abs_le]
  constructor <;> linarith

theorem abs_prop_of_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {h_step_hyp_22434 MatrixLinearNs2072 : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ h_step_hyp_22434 v)
    (hc : ∀ v μ, c v μ ≤ MatrixLinearNs2072 v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    |log_height_sum_le_lem_24 (r := r) N ω c i μ| ≤
      ((p : ℝ) * zmodZmodDef_106 N (fun _ => 0) + ∑ v ∈ N, (h_step_hyp_22434 v : ℝ)) * r + ∑ v ∈ N, ((MatrixLinearNs2072 v : ℝ) + r * h_step_hyp_22434 v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := abs_sum_le_of_zmod_lem_6 N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * zmodZmodDef_106 N (fun _ => 0) + ∑ v ∈ N, (h_step_hyp_22434 v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (zmodZmodDef_106 N (fun _ => 0) : ℝ) ≤ p * zmodZmodDef_106 N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (h_step_hyp_22434 v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((MatrixLinearNs2072 v : ℝ) + r * h_step_hyp_22434 v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ MatrixLinearNs2072 v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ h_step_hyp_22434 v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have h_step_hyp_45502 := abs_le_lem_1672 i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold log_height_sum_le_lem_24
  calc _ ≤ |((μ.toNNReal * zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ConvexMeasureNs188.rho r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (h_step_hyp_45502.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem measurable_prop_of_prime_lem [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (log_height_sum_le_lem_24 (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (AnalyticZeroFree.Cone.ConvexMeasureNs1284.zmod_eq_of_cont_lem_4 N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold log_height_sum_le_lem_24
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem integrable_prop_of_measurable_abs_lem_16 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ matrix_linear_eq_lem_80 p, |f μ| ≤ C) : IntegrableOn f (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := by
  have : IsFiniteMeasure (zmodDef_38 p) := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem integrable_eq_lem_208 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {X Y : ℝ → ℝ≥0} (hX : IsMeasurableExistsPred2 X) (hY : IsMeasurableExistsPred2 Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := by
  obtain ⟨hXm, IsFinrankSubmoduleExistsPred4, hBX⟩ := hX
  obtain ⟨h_log_le_hyp_598, matrixDef_280, val_fld_1154⟩ := hY
  refine integrable_prop_of_measurable_abs_lem_16 hW ((hXm.coe_nnreal_real.sub h_log_le_hyp_598.coe_nnreal_real).pow_const 2)
    (C := ((IsFinrankSubmoduleExistsPred4 : ℝ) + matrixDef_280) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ IsFinrankSubmoduleExistsPred4 := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ matrixDef_280 := by exact_mod_cast val_fld_1154 μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem integrable_sum_eq_of_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, IsMeasurableExistsPred2 (ω v)) (hc : ∀ v, IsMeasurableExistsPred2 (c v)) :
    IntegrableOn (fun μ => ∑ i, log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := by
  choose h_step_hyp_22434 h_le_hyp_7700 using fun v => (hω v).2
  choose MatrixLinearNs2072 hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := fun i =>
    integrable_prop_of_measurable_abs_lem_16 hW ((measurable_prop_of_prime_lem N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := abs_prop_of_zmod_lem hW N h_le_hyp_7700 hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)))

omit [Fact p.Prime] in
theorem integral_eq_of_prime_lem_6 [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (X Y : ℝ → ℝ≥0) :
    ∫ μ in matrix_linear_eq_lem_80 p, ((X μ : ℝ) - Y μ) ^ 2 ∂zmodDef_38 p =
      AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 X) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 Y) := by
  have hs : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [AnalyticZeroFree.Cone.finrankSubmoduleLogDef, Finset.sum_range_one, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Nat.zero_lt_one, ite_true, primeIntegralPrimeDef_4]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs <;> simp

theorem convex_measure_prop_of_zmod_lem_114 (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := abs_sum_le_of_zmod_lem_6 N ω' ω hμ
  have h_step_hyp_45502 := abs_le_lem_1672 i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have h_ne_zero_hyp_1368 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have val_fld_5594 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * zmodZmodDef_106 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * zmodZmodDef_106 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold log_height_sum_le_lem_24
    rw [show ∀ a b x y : ℝ, (a * ConvexMeasureNs188.rho r i + x) - (b * ConvexMeasureNs188.rho r i + y) = (a - b) * ConvexMeasureNs188.rho r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA h_step_hyp_45502 (abs_nonneg _) h_ne_zero_hyp_1368
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have val_fld_5152 : (log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := val_fld_5152
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem convex_measure_prop_of_zmod_lem_50 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, IsMeasurableExistsPred2 (ω v)) (hc : ∀ v, IsMeasurableExistsPred2 (c v))
    (h_step_hyp_25444 : ∀ v, IsMeasurableExistsPred2 (ω' v)) (hc' : ∀ v, IsMeasurableExistsPred2 (c' v)) {δ : ℝ}
    (hdω : ∀ v, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω' v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [sum_integral_eq_of_prime_zmod_lem, sum_integral_eq_of_prime_zmod_lem]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have prop_fld_1538 : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := fun v _ => (integrable_eq_lem_208 hW (hω v) (h_step_hyp_25444 v)).add (integrable_eq_lem_208 hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := (integrable_finsetSum _ hQi : Integrable _ ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)))
  have hH := integrable_sum_eq_of_zmod_lem (r := r) hW N hω hc
  have matrix_linear_exists_lem_288 : ∀ μ ∈ matrix_linear_eq_lem_80 p, ∑ i, log_height_sum_le_lem_24 (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have h_step_hyp_32868 : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, log_height_sum_le_lem_24 (r := r) N ω' c' i μ ^ 2
        = ∑ i, (log_height_sum_le_lem_24 (r := r) N ω c i μ + (log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => convex_measure_le_lem_1178 _ _ hε
      _ = (1 + ε) * ∑ i, log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (log_height_sum_le_lem_24 (r := r) N ω' c' i μ - log_height_sum_le_lem_24 (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h_step_hyp_32868)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => convex_measure_prop_of_zmod_lem_114 N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have h_lt_hyp_1960 := integrable_sum_eq_of_zmod_lem (r := r) hW N h_step_hyp_25444 hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, log_height_sum_le_lem_24 (r := r) N ω c i μ ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on h_lt_hyp_1960 (Integrable.add hA hB) hs matrix_linear_exists_lem_288
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in matrix_linear_eq_lem_80 p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂zmodDef_38 p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (integrable_eq_lem_208 hW (hω v) (h_step_hyp_25444 v)) (integrable_eq_lem_208 hW (hc v) (hc' v)),
            integral_eq_of_prime_lem_6 hW, integral_eq_of_prime_lem_6 hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_hyp_32868 : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ prop_fld_1538) h_step_hyp_32868)).trans (le_of_eq ?_))
  rw [hM]
  ring

end ArtinDedekindLSeries.ConvexMeasureNs1190
