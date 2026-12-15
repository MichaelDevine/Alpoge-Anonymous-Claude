module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville

section ConvexMeasureNs1162
variable {μ μ' : Measure ℝ}

private theorem integrable_exp_abs_le_lem (s : ℝ) : max s 0 ≤ Real.exp (2 * s) :=
  max_le (by linarith [Real.add_one_le_exp (2 * s), Real.exp_pos (2 * s)]) (Real.exp_pos _).le

private theorem integral_le_lem_122 [IsFiniteMeasure μ] (h₁ : Integrable (fun t => t) μ)
    (h₂ : Integrable (fun t => Real.exp (2 * t)) μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') (c : ℝ) :
    μ.real {t | c + 1 ≤ t} ≤ Real.exp (-2 * c) * ∫ t, Real.exp (2 * t) ∂μ' := by
  have IsMvpolyPolyCardExistsPred10 : ∀ t, max (t - c) 0 ≤ Real.exp (-2 * c) * Real.exp (2 * t) := fun t => by
    rw [← Real.exp_add]; exact (integrable_exp_abs_le_lem _).trans_eq (by ring_nf)
  have i' : Integrable (fun t => max (t - c) 0) μ' :=
    (h₂.const_mul _).mono'
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (le_max_right _ _)]; exact IsMvpolyPolyCardExistsPred10 t)
  have core_arithmetic_le_lem_1036 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun t => le_max_right (t - c) 0)
    (h₁.sub (integrable_const c)).pos_part 1
  calc μ.real {t | c + 1 ≤ t} ≤ μ.real {t | 1 ≤ max (t - c) 0} :=
        measureReal_mono fun t (ht : c + 1 ≤ t) =>
          show 1 ≤ max (t - c) 0 from le_max_of_le_left (by linarith)
    _ ≤ ∫ t, max (t - c) 0 ∂μ := by simpa using core_arithmetic_le_lem_1036
    _ ≤ ∫ t, max (t - c) 0 ∂μ' := h c
    _ ≤ ∫ t, Real.exp (-2 * c) * Real.exp (2 * t) ∂μ' := integral_mono i' (h₂.const_mul _) IsMvpolyPolyCardExistsPred10
    _ = _ := integral_const_mul _ _

theorem integrable_exp_prop_lem [IsFiniteMeasure μ] (h₁ : Integrable (fun t => t) μ)
    (h₂ : Integrable (fun t => Real.exp (2 * t)) μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') : Integrable Real.exp μ := by
  set K := ∫ t, Real.exp (2 * t) ∂μ'
  have matrix_linear_exists_lem_288 : ∀ t, ENNReal.ofReal (Real.exp t) ≤
      1 + ∑' k : ℕ,
        {t : ℝ | (k : ℝ) ≤ t}.indicator (fun _ => ENNReal.ofReal (Real.exp (k + 1))) t := by
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · exact le_add_right (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ht.le))
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum ⌊t⌋₊))
      rw [Set.indicator_of_mem (s := {s : ℝ | (⌊t⌋₊ : ℝ) ≤ s}) (Nat.floor_le ht)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Nat.lt_floor_add_one t).le)
  have htail : ∀ k : ℕ,
      μ {t | (k : ℝ) ≤ t} ≤ ENNReal.ofReal (Real.exp (-2 * ((k : ℝ) - 1)) * K) := by
    intro k
    have := integral_le_lem_122 h₁ h₂ h ((k : ℝ) - 1)
    rw [sub_add_cancel] at this
    exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal this)
  have hms : ∀ k : ℕ, MeasurableSet {t : ℝ | (k : ℝ) ≤ t} := fun k => measurableSet_Ici
  refine ⟨Real.continuous_exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => (Real.exp_pos t).le)]
  calc ∫⁻ t, ENNReal.ofReal (Real.exp t) ∂μ
      ≤ ∫⁻ t, (1 + ∑' k : ℕ,
          {t : ℝ | (k : ℝ) ≤ t}.indicator (fun _ => ENNReal.ofReal (Real.exp (k + 1))) t) ∂μ :=
        lintegral_mono matrix_linear_exists_lem_288
    _ = μ univ + ∑' k : ℕ, ENNReal.ofReal (Real.exp (k + 1)) * μ {t | (k : ℝ) ≤ t} := by
        rw [lintegral_add_left measurable_const, lintegral_one,
          lintegral_tsum fun k => (measurable_const.indicator (hms k)).aemeasurable]
        simp_rw [lintegral_indicator_const (hms _)]
    _ ≤ μ univ +
        ∑' k : ℕ, ENNReal.ofReal (K * Real.exp 3) * ENNReal.ofReal (Real.exp (-1)) ^ k := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
        refine (mul_le_mul' le_rfl (htail k)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul]
        congr 1
        rw [← mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        ring_nf
    _ = μ univ + ENNReal.ofReal (K * Real.exp 3) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt (by simp)))⟩

private theorem integral_eq_of_integrable_lem {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (coreArithmeticDef_2274 : Integrable (fun t => t) κ) (c : ℝ) :
    ∫ t, max (-t - c) 0 ∂κ = ∫ t, max (t - -c) 0 ∂κ - (∫ t, t ∂κ + c) := by
  have e : ∀ t : ℝ, max (-t - c) 0 = max (t - -c) 0 - (t + c) := fun t => by
    rw [show -t - c = -(t + c) by ring, sub_neg_eq_add]
    linarith [max_zero_sub_max_neg_zero_eq_self (t + c)]
  simp_rw [e]
  rw [integral_sub (f := fun t => max (t - -c) 0) (g := fun t => t + c)
    (coreArithmeticDef_2274.sub (integrable_const _)).pos_part (coreArithmeticDef_2274.add (integrable_const c)),
    integral_add coreArithmeticDef_2274 (integrable_const c)]
  simp

theorem integrable_abs_eq_of_exp_lem [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h₁ : Integrable (fun t => t) μ) (h₂ : ∀ s, Integrable (fun t => Real.exp (s * t)) μ')
    (mean : ∫ t, t ∂μ = ∫ t, t ∂μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') (n : ℕ) :
    Integrable (fun t => |t| ^ n) μ := by
  have h_eq_hyp_2952 : Integrable (fun t => t) μ' := by
    simpa using
      integrable_pow_of_integrable_exp_mul (X := fun t => t) one_ne_zero (h₂ 1) (h₂ (-1)) 1
  have mvpoly_poly_ideal_exists_lem_42 : Integrable Real.exp μ := integrable_exp_prop_lem h₁ (h₂ 2) h
  have h_step_hyp_39940 : Measurable fun t : ℝ => -t := measurable_neg
  have mvpoly_poly_coeff_eq_lem_106 : ∀ {κ : Measure ℝ} {g : ℝ → ℝ}, Continuous g →
      (Integrable g (κ.map fun t => -t) ↔ Integrable (fun t => g (-t)) κ) := fun hg =>
    integrable_map_measure hg.aestronglyMeasurable h_step_hyp_39940.aemeasurable
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Integrable (fun t => Real.exp (-t)) μ := by
    refine (mvpoly_poly_coeff_eq_lem_106 Real.continuous_exp).1 (integrable_exp_prop_lem (μ' := μ'.map fun t => -t)
      ((mvpoly_poly_coeff_eq_lem_106 continuous_id).2 h₁.neg) ((mvpoly_poly_coeff_eq_lem_106 (by fun_prop)).2 ?_) fun c => ?_)
    · simpa using h₂ (-2)
    · rw [integral_map h_step_hyp_39940.aemeasurable (by fun_prop),
        integral_map h_step_hyp_39940.aemeasurable (by fun_prop),
        integral_eq_of_integrable_lem h₁, integral_eq_of_integrable_lem h_eq_hyp_2952, mean]
      linarith [h (-c)]
  exact integrable_pow_abs_of_integrable_exp_mul (X := fun t => t) one_ne_zero
    (by simpa using mvpoly_poly_ideal_exists_lem_42) (by simpa using polynomial_rings_le_of_mvpoly_poly_lem_152) n
end ConvexMeasureNs1162

section ConvexMeasureNs2174
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}

structure ConvexMeasureNs2174 (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  measurable_exp_eq_of_cont_lem_2 : Measurable f
  int : ∀ n : ℕ, Integrable (fun ω => |f ω| ^ n) ν

private theorem integrable_measurable_abs_le_lem (a b : ℝ) (n : ℕ) : |a + b| ^ n ≤ 2 ^ n * (|a| ^ n + |b| ^ n) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) n).trans <|
    (add_pow_le (abs_nonneg a) (abs_nonneg b) n).trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (by positivity)

private theorem integrable_prop_of_cont_abs_lem {F G : Ω → ℝ} (hG : Integrable G ν) (hF : Measurable F)
    (h : ∀ ω, |F ω| ≤ G ω) : Integrable F ν :=
  hG.mono' hF.aestronglyMeasurable (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using h ω)

namespace ConvexMeasureNs2174
theorem integrable_supp_eq_lem (h : ConvexMeasureNs2174 ν f) : Integrable f ν :=
  integrable_prop_of_cont_abs_lem (h.int 1) h.measurable_exp_eq_of_cont_lem_2 fun ω => by simp

theorem const [IsFiniteMeasure ν] (c : ℝ) : ConvexMeasureNs2174 ν fun _ => c :=
  ⟨measurable_const, fun _ => integrable_const _⟩

theorem add (hf : ConvexMeasureNs2174 ν f) (hg : ConvexMeasureNs2174 ν g) : ConvexMeasureNs2174 ν fun ω => f ω + g ω :=
  ⟨hf.measurable_exp_eq_of_cont_lem_2.add hg.measurable_exp_eq_of_cont_lem_2, fun n => integrable_prop_of_cont_abs_lem
    (((hf.int n).add (hg.int n)).const_mul (2 ^ n))
    ((continuous_abs.measurable.comp (hf.measurable_exp_eq_of_cont_lem_2.add hg.measurable_exp_eq_of_cont_lem_2)).pow_const n)
    fun ω => by rw [abs_pow, abs_abs]; exact integrable_measurable_abs_le_lem _ _ n⟩

theorem mul (hf : ConvexMeasureNs2174 ν f) (hg : ConvexMeasureNs2174 ν g) : ConvexMeasureNs2174 ν fun ω => f ω * g ω :=
  ⟨hf.measurable_exp_eq_of_cont_lem_2.mul hg.measurable_exp_eq_of_cont_lem_2, fun n => integrable_prop_of_cont_abs_lem ((hf.int (2 * n)).add (hg.int (2 * n)))
    ((continuous_abs.measurable.comp (hf.measurable_exp_eq_of_cont_lem_2.mul hg.measurable_exp_eq_of_cont_lem_2)).pow_const n)
    fun ω => by
      rw [abs_pow, abs_abs, abs_mul, mul_pow]
      simp only [Pi.add_apply, pow_mul']
      nlinarith [sq_nonneg (|f ω| ^ n - |g ω| ^ n), pow_nonneg (abs_nonneg (f ω)) n,
        pow_nonneg (abs_nonneg (g ω)) n]⟩

variable [IsFiniteMeasure ν]
theorem core_arithmetic_prop_lem_12 (hf : ConvexMeasureNs2174 ν f) (hg : ConvexMeasureNs2174 ν g) : ConvexMeasureNs2174 ν fun ω => f ω - g ω := by
  simpa [sub_eq_add_neg] using hf.add ⟨hg.measurable_exp_eq_of_cont_lem_2.neg, fun n => by simpa using hg.int n⟩

theorem pow (hf : ConvexMeasureNs2174 ν f) (n : ℕ) : ConvexMeasureNs2174 ν fun ω => f ω ^ n :=
  ⟨hf.measurable_exp_eq_of_cont_lem_2.pow_const n, fun k => by simpa [abs_pow, ← pow_mul] using hf.int (n * k)⟩

theorem core_arithmetic_prop_lem_8 {J : Type*} (s : Finset J) {X : J → Ω → ℝ} (h : ∀ j ∈ s, ConvexMeasureNs2174 ν (X j)) :
    ConvexMeasureNs2174 ν fun ω => ∑ j ∈ s, X j ω := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction X (ConvexMeasureNs2174 ν) (fun _ _ => ConvexMeasureNs2174.add) (ConvexMeasureNs2174.const 0) h
end ConvexMeasureNs2174

private theorem convex_le_lem (m : ℕ) (v x : ℝ) :
    v ^ (2 * m) + 2 * m * (x * v ^ (2 * m - 1)) ≤ (v + x) ^ (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have ev := even_two_mul m
  have IsPolynomialRingsIffPred48 : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  wlog core_arithmetic_eq_lem_15176 : 0 ≤ v generalizing v x
  · have := this (-v) (-x) (by linarith)
    rwa [← neg_add, ev.neg_pow, ev.neg_pow, IsPolynomialRingsIffPred48.neg_pow, neg_mul_neg] at this
  rcases le_or_gt 0 (2 * v + x) with h | h
  · have := pow_add_mul_le_add_pow core_arithmetic_eq_lem_15176 h (2 * m)
    push_cast at this
    linear_combination this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : v ^ (2 * m) = v ^ (2 * m - 1) * v := by rw [← pow_succ]; congr 1; omega
  rw [e]
  nlinarith [ev.pow_nonneg (v + x),
    mul_nonneg (pow_nonneg core_arithmetic_eq_lem_15176 (2 * m - 1)) (by nlinarith : 0 ≤ -(v + 2 * m * x))]

private theorem abs_sum_le_lem_216 (a b : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)| ≤ n * max |a| |b| ^ (n - 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (max |a| |b| ^ (n - 1)) fun i hi => ?_).trans_eq (by simp)
  rw [Finset.mem_range] at hi
  rw [abs_mul, abs_pow, abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ |b|) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right |a| _) _)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add]; congr 1; omega

private theorem abs_le_lem_184 (m : ℕ) (v x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (|v| + |x|) ^ (2 * m) ≤
      (1 + δ) ^ (2 * m) * v ^ (2 * m) + (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m) := by
  rw [← (even_two_mul m).pow_abs v, ← (even_two_mul m).pow_abs x, ← mul_pow, ← mul_pow]
  rcases le_total |x| (δ * |v|) with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_right (by positivity))
  · have : |v| ≤ δ⁻¹ * |x| := by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_left (by positivity))

private theorem convex_measure_le_lem_4062 (m : ℕ) (v x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    x * (v + x) ^ (2 * m + 1) ≤ x * v ^ (2 * m + 1) +
      (2 * m + 1) * ((1 + δ) ^ (2 * m) * (x ^ 2 * v ^ (2 * m)) +
        (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m + 2)) := by
  have hg := geom_sum₂_mul (v + x) v (2 * m + 1)
  have hb := abs_sum_le_lem_216 (v + x) v (2 * m + 1)
  generalize (∑ i ∈ Finset.range (2 * m + 1), (v + x) ^ i * v ^ (2 * m + 1 - 1 - i)) = S at hg hb
  rw [Nat.add_sub_cancel] at hb
  push_cast at hb
  have hmax : max |v + x| |v| ≤ |v| + |x| := max_le (abs_add_le v x) (by linarith [abs_nonneg x])
  have h1 : S ≤ (2 * m + 1) * (|v| + |x|) ^ (2 * m) :=
    (le_abs_self S).trans (hb.trans (by gcongr))
  have h2 := abs_le_lem_184 m v x hδ
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    (sq_nonneg x)
  linear_combination h3 - x * hg

theorem integral_le_lem_144 [IsFiniteMeasure ν] {X V : Ω → ℝ} (hX : ConvexMeasureNs2174 ν X)
    (hV : ConvexMeasureNs2174 ν V) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (m : ℕ) (convexMeasureDef_242 : ∀ n, ∫ ω, X ω * V ω ^ n ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * V ω ^ (2 * m) ∂ν = c * ∫ ω, V ω ^ (2 * m) ∂ν) :
    ∫ ω, X ω * (V ω + X ω) ^ (2 * m + 1) ∂ν ≤
      (2 * m + 1) * ((1 + δ) ^ (2 * m) * (c * ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν) +
      (1 + δ⁻¹) ^ (2 * m) * ∫ ω, X ω ^ (2 * m + 2) ∂ν) := by
  have IsCoreArithmeticLePred400 := (hX.mul (hV.pow (2 * m + 1))).integrable_supp_eq_lem
  have h_step_hyp_18516 := (hV.pow (2 * m)).integrable_supp_eq_lem
  have ConvexMeasureNs1344 := ((hX.pow 2).mul (hV.pow (2 * m))).integrable_supp_eq_lem.const_mul ((1 + δ) ^ (2 * m))
  have CoreArithmeticNs820 := (hX.pow (2 * m + 2)).integrable_supp_eq_lem.const_mul ((1 + δ⁻¹) ^ (2 * m))
  have IsComplexAnalyticMemPred12 := (hX.mul (hV.pow (2 * m - 1))).integrable_supp_eq_lem.const_mul (2 * m)
  have CoreArithmeticNs2978 := (ConvexMeasureNs1344.add CoreArithmeticNs820).const_mul (2 * m + 1 : ℝ)
  have core_arithmetic_le_lem_4728 := integral_mono (hX.mul ((hV.add hX).pow (2 * m + 1))).integrable_supp_eq_lem (IsCoreArithmeticLePred400.add CoreArithmeticNs2978)
    fun ω => convex_measure_le_lem_4062 m (V ω) (X ω) hδ
  simp only [Pi.add_apply] at core_arithmetic_le_lem_4728 CoreArithmeticNs2978
  rw [integral_add IsCoreArithmeticLePred400 CoreArithmeticNs2978, integral_const_mul, integral_add ConvexMeasureNs1344 CoreArithmeticNs820, integral_const_mul,
    integral_const_mul, convexMeasureDef_242, var, zero_add] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 : ∫ ω, (V ω ^ (2 * m) + 2 * m * (X ω * V ω ^ (2 * m - 1))) ∂ν ≤
      ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν :=
    integral_mono (h_step_hyp_18516.add IsComplexAnalyticMemPred12) ((hV.add hX).pow (2 * m)).integrable_supp_eq_lem
      fun ω => convex_le_lem m (V ω) (X ω)
  rw [integral_add h_step_hyp_18516 IsComplexAnalyticMemPred12, integral_const_mul, convexMeasureDef_242, mul_zero, add_zero] at core_arithmetic_le_lem_2850
  exact core_arithmetic_le_lem_4728.trans (by gcongr)

theorem sum_integral_le_lem_8 [IsFiniteMeasure ν] {J : Type*} [Fintype J] {X : J → Ω → ℝ}
    (hX : ∀ j, ConvexMeasureNs2174 ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (convexMeasureDef_242 : ∀ j n, ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν =
      c j * ∫ ω, (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, c j) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) := by
  have hU : ConvexMeasureNs2174 ν fun ω => ∑ i, X i ω := ConvexMeasureNs2174.core_arithmetic_prop_lem_8 Finset.univ fun j _ => hX j
  have key := fun j =>
    integral_le_lem_144 (hX j) (hU.core_arithmetic_prop_lem_12 (hX j)) (hc j) hδ m (convexMeasureDef_242 j) (var j)
  simp only [sub_add_cancel] at key
  have e : ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν =
      ∑ j, ∫ ω, X j ω * (∑ i, X i ω) ^ (2 * m + 1) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => ((hX j).mul (hU.pow _)).integrable_supp_eq_lem]
    congr 1; funext ω; rw [← Finset.sum_mul]; ring
  rw [e]
  refine (Finset.sum_le_sum fun j _ => key j).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
end ConvexMeasureNs2174

theorem measurable_eq_of_disjoint_lem {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    (q : Set α → ℝ)
    (h0 : ∀ I, MeasurableSet I → 0 ≤ q I) (le : ∀ I, MeasurableSet I → q I ≤ m.real I)
    (add : ∀ I I', MeasurableSet I → MeasurableSet I' → Disjoint I I' → q (I ∪ I') = q I + q I') :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ I, MeasurableSet I → ν.real I = q I := by
  classical
  have q0 : q ∅ = 0 := by
    simpa using add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (Set.disjoint_empty _)
  have hsum : ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) →
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      HasSum (fun i => q (f i)) (q (⋃ i, f i)) := by
    intro f hf hd
    have fin : ∀ N, q (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, q (f i) := by
      intro N
      induction N with
      | zero => simp [q0]
      | succ N ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert,
          add _ _ (hf N) (Finset.measurableSet_biUnion _ fun i _ => hf i)
            (Set.disjoint_iUnion₂_right.2 fun i hi => hd (by simp at hi; omega)),
          ih, Finset.sum_insert (by simp)]
    have ht : ∀ N, MeasurableSet (⋃ i ≥ N, f i) :=
      fun N => .iUnion fun i => .iUnion fun _ => hf i
    have split : ∀ N, ∑ i ∈ Finset.range N, q (f i) = q (⋃ i, f i) - q (⋃ i ≥ N, f i) := by
      intro N
      have hU : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ ⋃ i ≥ N, f i := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, exists_prop]
        grind
      rw [hU, add _ _ (Finset.measurableSet_biUnion _ fun i _ => hf i) (ht N)
        (Set.disjoint_iUnion₂_left.2 fun i hi => Set.disjoint_iUnion₂_right.2 fun j hj =>
          hd (by simp at hi; omega)), fin N, add_sub_cancel_right]
    have tail : Tendsto (fun N => q (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
      have hm := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := m)
        (fun i => (hf i).nullMeasurableSet) hd
      have hr : Tendsto (fun N => m.real (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
        (fun N => h0 _ (ht N)) fun N => le _ (ht N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => h0 _ (hf i))]
    simpa [split] using (tendsto_const_nhds (x := q (⋃ i, f i))).sub tail
  refine ⟨Measure.ofMeasurable (fun s _ => ENNReal.ofReal (q s)) (by simp [q0]) fun f hf hd => ?_,
    ⟨?_⟩, fun I hI => ?_⟩
  · show ENNReal.ofReal (q (⋃ i, f i)) = ∑' i, ENNReal.ofReal (q (f i))
    rw [← (hsum f hf hd).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => h0 _ (hf i)) (hsum f hf hd).summable]
  · rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top
  · rw [measureReal_def, Measure.ofMeasurable_apply _ hI, ENNReal.toReal_ofReal (h0 I hI)]

end PlacedTensorLiouville
