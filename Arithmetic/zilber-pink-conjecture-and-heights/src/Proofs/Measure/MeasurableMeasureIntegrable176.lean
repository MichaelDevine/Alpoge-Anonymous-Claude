module

public import Proofs.Measure.MeasurableMeasureIntegral75

import Proofs.Measure.MeasurableMeasureLinIndep2

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs857 aux_sym_5666 aux_sym_7932 aux_sym_1150 auxDef_270 aux_sym_10664)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lt_lem_818 card_lt_lem_24 e aux_sym_312 zmodDef_303 measureEnnrealDef)
export _root_.aux_sym_4249.aux_sym_1256 (aux_decl_26)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (B a aux_lem_11811 m)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_5666 (const aux_decl_6)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099 (aux_eq_lem_8159 AuxNs1035 AuxNs3685 aux_sym_363 card_eq_lem_58 aux_sym_4076)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099 (aux_eq_lem_7460 card_eq_of_nnreal_lem_3 aux_eq_lem_5208 zmodNnrealSumDef aux_lem_4759 aux_sym_1605)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099 (aux_lem_258 aux_sym_10411 eq_zero_of_nnreal_lem_26 zmod_eq_zero_of_nnreal_lem_2 aux_eq_lem_11902 hom)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099 (lin_indep_zmod_lem_14 aux_sym_378 card_lem_38 card_lem_41 le_of_nnreal_lem_13 zmod_ne_lem_5)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099 (aux_sym_6851)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs1035
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs1035 (aux_eq_lem_10364 integrable_of_measure_lem aux_eq_zero_lem_234 integral_eq_lem_52)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs1035
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs3685
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs3685 (indicator_eq_lem_5 aux_eq_zero_lem_5 aux_lem_16368)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5099.AuxNs3685
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def aux_sym_231 (η l : ℝ) : ℝ := l * (1 + η / 2)

def aux_sym_197 (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def aux_sym_3054 (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (aux_sym_231 η l)

def aux_sym_153 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def aux_sym_5292 (η l : ℝ) : ℝ≥0 := (aux_sym_231 η l).toNNReal

def aux_sym_18 (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def aux_sym_6937 (η l : ℝ) : ℝ → ℝ≥0 := (aux_sym_3054 η l).indicator 1

structure aux_sym_5591 (p : ℕ) (η l : ℝ) : Prop where
  aux_sym_9678 : 7 ≤ p
  aux_sym_5940 : 0 < η
  aux_sym_2271 : η < 1 / 4
  aux_sym_1758 : 1 ≤ lo η l
  hip : aux_sym_231 η l ≤ p

theorem aux_sym_5591.aux_decl_269 {p : ℕ} {η l : ℝ} (h : aux_sym_5591 p η l) : 1 ≤ l := by
  have h1 := h.aux_sym_1758
  have := h.aux_sym_5940
  have := h.aux_sym_2271
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem aux_sym_5591.aux_lem_20288 {p : ℕ} {η l : ℝ} (aux_sym_9678 : 7 ≤ p) (aux_sym_5940 : 0 < η) (aux_sym_2271 : η < 1 / 4) (aux_sym_1247 : 2 ≤ l)
    (lp : 2 * l ≤ p) : aux_sym_5591 p η l where
  aux_sym_9678 := aux_sym_9678
  aux_sym_5940 := aux_sym_5940
  aux_sym_2271 := aux_sym_2271
  aux_sym_1758 := by unfold lo; nlinarith
  hip := by unfold aux_sym_231; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem aux_sym_5591.aux_subset_lem_4 {η l : ℝ} (h : aux_sym_5591 p η l) : aux_sym_3054 η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.aux_sym_1758.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem aux_sym_5591.aux_sym_10720 {η l : ℝ} (h : aux_sym_5591 p η l) : 0 < lo η l ∧ lo η l ≤ aux_sym_231 η l := by
  have := h.aux_sym_5940; have := h.aux_sym_2271; have := h.aux_decl_269; simp only [lo, aux_sym_231]; constructor <;> nlinarith

theorem aux_sym_9561 (η l : ℝ) : aux_sym_5666 p (aux_sym_6937 η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]

theorem aux_lem_4157 (η l : ℝ) : aux_sym_5666 p (aux_sym_18 η l) := by
  have hc : Continuous (aux_sym_18 η l) := by unfold aux_sym_18; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem aux_sym_6255 {η l : ℝ} (μ : ℝ) :
    ((aux_sym_6937 η l μ : NNReal) : ℝ) = (aux_sym_3054 η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]

private theorem integral_indicator_eq_lem_7 {η l : ℝ} (h : aux_sym_5591 p η l) (f : ℝ → ℝ) :
    ∫ μ, (aux_sym_3054 η l).indicator f μ ∂measureEnnrealDef p = ∫ μ in lo η l..aux_sym_231 η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.aux_sym_10720
  rw [aux_sym_3054, integral_indicator measurableSet_Ioo, measureEnnrealDef,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (aux_sym_231 η l) ⊆ Set.Ico 1 (p : ℝ) from h.aux_subset_lem_4),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem aux_sym_5591.integral_eq_lem_21 {η l : ℝ} (h : aux_sym_5591 p η l) : ∫ μ, (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = aux_sym_197 η ∧
    ∫ μ, μ * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = aux_sym_231 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.aux_sym_10720
  have h_step_53725 : ∀ n : ℕ, (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) = (aux_sym_3054 η l).indicator (· ^ n) := by
    intro n; funext μ; rw [aux_sym_6255]; by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (aux_sym_231 η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h_step_53725 0; simp only [pow_zero, one_mul] at h0
    rw [h0, integral_indicator_eq_lem_7 h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), aux_sym_197, lo, aux_sym_231,
      mul_div_mul_left _ _ (by linarith [h.aux_decl_269] : l ≠ 0)]
  · have h1 := h_step_53725 1; simp only [pow_one] at h1
    rw [h1, integral_indicator_eq_lem_7 h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [h_step_53725 2, integral_indicator_eq_lem_7 h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem aux_sym_5591.aux_lem_369 {η l : ℝ} (h : aux_sym_5591 p η l) (μ : ℝ) :
    (aux_sym_18 η l μ : ℝ) ≤ η * l / 2 ∧ (0 < aux_sym_18 η l μ ↔ μ ∈ aux_sym_3054 η l) := by
  have := h.aux_sym_5940; have := h.aux_decl_269
  refine ⟨?_, ?_⟩
  · rw [aux_sym_18, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, aux_sym_231] at h1 h2 ⊢
    linarith
  · simp only [aux_sym_18, Real.toNNReal_pos, lt_min_iff, aux_sym_3054, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem aux_sym_5591.aux_sym_5122 {η l : ℝ} (h : aux_sym_5591 p η l) : η / 2 ≤ aux_sym_197 η ∧ aux_sym_197 η ≤ η ∧ Real.exp
    (aux_sym_197 η) ≤ 1 + η := by
  have := h.aux_sym_5940; have := h.aux_sym_2271
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [aux_sym_197, Real.exp_log hx0]; linarith

private theorem integral_exp_le_lem_23 {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem aux_sym_5591.integral_le_lem_24 {η l : ℝ} (h : aux_sym_5591 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in aux_sym_3054 η l, (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2 ∂measureEnnrealDef p ≤ l ^ 2 / ρ := by
  have := h.aux_sym_5940; have := h.aux_sym_2271; have := h.aux_decl_269
  obtain ⟨hlo, hle⟩ := h.aux_sym_10720
  have h_step_22640 : 0 < ρ := by linarith
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_4200 : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have aux_sym_2202 : ∀ μ ∈ Set.Icc (lo η l) (aux_sym_231 η l), μ⁻¹ * (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (aux_sym_231 η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (aux_sym_18 η l μ : ℝ) = min (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l) := by
      rw [aux_sym_18, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (aux_sym_231 η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (aux_sym_231 η l - μ)) 0)]
    have e1 := aux_sym_4200 (2 * (μ - lo η l)) (by linarith)
    have e2 := aux_sym_4200 (aux_sym_231 η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (aux_sym_18 η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (aux_sym_18 η l) := by unfold aux_sym_18; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (aux_sym_3054 η l) from measurableSet_Ioo),
    integral_indicator_eq_lem_7 h]
  calc ∫ μ in lo η l..aux_sym_231 η l, μ⁻¹ * (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..aux_sym_231 η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (aux_sym_231 η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact aux_sym_2202
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..aux_sym_231 η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..aux_sym_231 η l, Real.exp (-(c * (aux_sym_231 η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (integral_exp_le_lem_23 (by positivity)).1
        · exact (integral_exp_le_lem_23 hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open AuxNs5099

private theorem sum_eq_of_zmod_nnreal_lem_8 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (aux_sym_10411 N s t ω) = g (aux_sym_10664 N ω) := by
  obtain ⟨h1, h2⟩ := AuxNs5099.eq_zero_of_nnreal_lem_26 N s (aux_decl_26 N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (aux_decl_26 N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem of_zmod_nnreal_lem_66 (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    zmodNnrealSumDef (hom (aux_sym_363 N) γ μ) (fun t => hom (aux_sym_10411 N s t) γ μ) =
      zmodNnrealSumDef (hom (aux_sym_363 N) γ μ) (fun t => hom (aux_sym_10411 N s' t) γ μ) := by
  simp only [zmodNnrealSumDef]
  congr 1
  have key := fun s₀ => sum_eq_of_zmod_nnreal_lem_8 N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (aux_sym_363 N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem aux_sym_5591.le_of_nnreal_lem_132 {η l : ℝ} (h : aux_sym_5591 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (aux_sym_3054 : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * aux_sym_10664 (aux_sym_1150 p) ω ≤ 4 * lo η l - 3 * l := by
  have aux_sym_9678 := h.aux_sym_9678
  have aux_sym_5940 := h.aux_sym_5940
  have aux_sym_2271 := h.aux_sym_2271
  have aux_sym_1758 := h.aux_sym_1758
  have hip := h.hip
  have aux_sym_2346 : lo η l = l * (1 - η / 4) := rfl
  have aux_sym_7786 : aux_sym_231 η l = l * (1 + η / 2) := rfl
  have h_step_25617 : (7 : ℝ) ≤ p := by exact_mod_cast aux_sym_9678
  have μ1 := hμ.1
  have h_step_22754 := hμ.2
  have l1 : 1 ≤ l := by
    rw [aux_sym_2346] at aux_sym_1758
    by_contra c
    push_neg at c
    nlinarith
  have aux_sym_3848 : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [aux_sym_7786] at hip; nlinarith
  have d0 := (aux_sym_10664 (aux_sym_1150 p) ω).coe_nonneg
  have h_step_6981 : 5 * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 3 * ω → μ * aux_sym_10664 (aux_sym_1150 p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * aux_sym_10664 (aux_sym_1150 p) ω) ≤ 3 * l := by nlinarith
    rw [aux_sym_2346]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (aux_sym_10664 (aux_sym_1150 p) ((p : ℝ≥0) * ν) : ℝ) = p * aux_sym_10664 (aux_sym_1150 p) ν := by
    intro ν
    have e : aux_sym_10664 (aux_sym_1150 p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * aux_sym_10664 (aux_sym_1150 p) ν := (aux_lt_lem_818 (aux_sym_1150 p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact h_step_6981 (AuxNs5099.le_of_nnreal_lem_13 aux_sym_9678 a.1 a.2 aux_sym_3054)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases h_step_28957 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (AuxNs5099.aux_sym_6851 aux_sym_9678 h_step_28957.1 h_step_28957.2 (6 : ZMod p)).1
      have h_step_18253 : (p : ℝ) * aux_sym_10664 (aux_sym_1150 p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * aux_sym_10664 (aux_sym_1150 p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left h_step_18253 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * aux_sym_10664 (aux_sym_1150 p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * aux_sym_10664 (aux_sym_1150 p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := AuxNs5099.le_of_nnreal_lem_13 aux_sym_9678 (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) h_step_28957
      rw [e, hν] at h5
      apply h_step_6981
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with h_step_7405
    have h_step_5284 : (p : ℝ≥0) * ν = ω := by rw [h_step_7405]; exact mul_div_cancel₀ ω hp0.ne'
    have h_step_52667 : (p : ℝ) * ν = ω := by rw [← h_step_5284, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [h_step_5284] at e
    by_cases h_step_28957 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (AuxNs5099.aux_sym_6851 aux_sym_9678 h_step_28957.1 h_step_28957.2 (6 : ZMod p)).1
      have aux_sym_9722 : (aux_sym_10664 (aux_sym_1150 p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * aux_sym_10664 (aux_sym_1150 p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (aux_sym_10664 (aux_sym_1150 p) ν : ℝ)) = (μ * p) * aux_sym_10664 (aux_sym_1150 p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left aux_sym_9722 (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [h_step_52667, hω]
      rw [aux_sym_2346]
      rw [aux_sym_7786] at hip
      nlinarith
    · have h5 := AuxNs5099.le_of_nnreal_lem_13 aux_sym_9678 (ω := ν) (by nlinarith) (by nlinarith) h_step_28957
      apply h_step_6981
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem aux_decl_303 {η l : ℝ} (hP : aux_sym_5591 p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ +
        hom (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ aux_sym_153 η l ∧
      hom (aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ +
          hom (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - aux_sym_153 η l =
        aux_sym_18 η l μ ∧
      ((hom (aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ +
          hom (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ +
          hom (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have h_step_6784 := hP.aux_sym_9678
  have h_step_25833 := hP.aux_sym_5940
  have h_step_52513 := hP.aux_sym_2271
  have aux_sym_2961 := hP.aux_decl_269
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with h_step_8456
  have hw : μ * (ω : ℝ) = l := by
    rw [h_step_8456, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - aux_sym_10664 (aux_sym_1150 p) ω) / 2) := by
    rw [AuxNs5099.aux_eq_lem_5208 hμ0.le, AuxNs5099.card_eq_of_nnreal_lem_3, AuxNs5099.card_eq_lem_58 h_step_6784]
    push_cast
    rfl
  have hg : ∀ u, (hom (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) u ω := fun _ => AuxNs5099.aux_eq_lem_5208 hμ0.le
  have hab : (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 2) ω = aux_sym_10664 (aux_sym_1150 p) ω := by
    exact_mod_cast (AuxNs5099.zmod_eq_zero_of_nnreal_lem_2 h_step_6784 ω).1
  have hθ : ((aux_sym_153 η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have h_step_44553 : l * η ≤ l / 4 := by nlinarith
  have hD0 := (aux_sym_10664 (aux_sym_1150 p) ω).2
  have ha0 := (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have aux_sym_989 := (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have h_step_19909 : 0 ≤ μ * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have h_step_34433 : μ * (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * aux_sym_10664 (aux_sym_1150 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have h_step_21050 : μ * (aux_sym_10411 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * aux_sym_10664 (aux_sym_1150 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, aux_sym_18, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, aux_sym_231, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases h_step_3053 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, h_step_22666⟩ := AuxNs5099.aux_sym_6851 h_step_6784 h_step_3053.1 h_step_3053.2 (OnePoint.some 6)
    obtain ⟨h_step_12529, h_step_34886⟩ := AuxNs5099.eq_zero_of_nnreal_lem_26 (aux_sym_1150 p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => h_step_22666
    have hE : μ * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [h_step_12529, h_step_34886 _ (AuxNs5099.zmod_ne_lem_5 h_step_6784).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using aux_sym_5591.le_of_nnreal_lem_132 hP hμ hw h_step_3053
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp h_step_3053 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem card_indicator_ne_zero_lem {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (h_step_41736 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (aux_sym_363 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (aux_sym_10411 N s u) γ μ = 0) ∧
      hom (aux_sym_363 N) γ μ + hom (aux_sym_10411 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := AuxNs5099.AuxNs3685.aux_eq_zero_lem_5 (AuxNs5099.card_lem_38 N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      AuxNs5099.AuxNs3685.aux_eq_zero_lem_5 (AuxNs5099.card_lem_41 N s u) h0, ?_⟩
    simp [hb, h0, AuxNs5099.AuxNs3685.aux_eq_zero_lem_5 (AuxNs5099.card_lem_41 N s s) h0]
  obtain ⟨aux_sym_8976, h_step_30432⟩ := h_step_41736.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact aux_sym_8976
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact h_step_30432) (by positivity)
  obtain ⟨hd, h_step_22666⟩ := card_lt_lem_24 N _ h1 h2
  obtain ⟨hgs, hgu⟩ := AuxNs5099.eq_zero_of_nnreal_lem_26 N s s fun h => by rw [h_step_22666 h]; rfl
  have hle : aux_sym_10664 N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : aux_sym_363 N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [aux_sym_363, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have h_step_49709 : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub h_step_49709, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace AuxNs857
open _root_.aux_sym_4249.aux_sym_1256.AuxNs857

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {d d' : auxDef_270 p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)

include hd hγ

theorem of_zmod_finset_lem_4 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.AuxNs3975 (y v)) (s) :
    aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v) ⊞₂ y v) s = aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s
        ⊞₂ aux_sym_312 p N y s ∧
    aux_sym_6129 (aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s) (aux_sym_312 p N y s) = 0 := by
  obtain ⟨B', -, h_step_47818, aux_sym_8385⟩ := AuxNs5099.aux_lem_4759 B hd
  have hy' : ∀ v ∈ N, B'.AuxNs3975 (y v) := fun v aux_sym_6589 => h_step_47818 _ (hy v aux_sym_6589)
  simp only [aux_sym_8385 γ hγ]
  refine ⟨AuxNs5099.aux_lem_258 B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ]
  · rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ, aux_sym_10020.aux_sym_876]
    exact AuxNs5099.AuxNs1035.aux_eq_zero_lem_234 B' (AuxNs5099.aux_sym_1605 N s hγ)
      ((AuxNs857.aux_lem_11811 B').fib N y s hy')

theorem of_zmod_nnreal_lem_56 {γ' : ℝ → ℝ≥0} (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_312 p N (fun v => B.F (γ + γ') (zmodDef_303 p d d' v)) s =
      aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s ⊞₂ aux_sym_312 p N
          (fun v => B.F γ' (zmodDef_303 p d d' v)) s := by
  obtain ⟨B', -, -, aux_sym_8385⟩ := AuxNs5099.aux_lem_4759 B hd
  simp only [aux_sym_8385 _ hγ, aux_sym_8385 _ hγ', aux_sym_8385 _ (hγ.add hγ')]
  rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ, AuxNs5099.aux_eq_lem_11902 B' N s hγ',
    AuxNs5099.aux_eq_lem_11902 B' N s (hγ.add hγ')]
  exact AuxNs5099.aux_eq_lem_7460 B' N s hγ hγ' h0

theorem card_indicator_ne_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (zmodDef_303 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (zmodDef_303 p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := AuxNs5099.aux_lem_4759 B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    card_indicator_ne_zero_lem N s hμ.1 (h μ hμ)
  have aux_sym_7047 := AuxNs5099.lin_indep_zmod_lem_14 (p := p) hst
  have hbase := AuxNs5099.AuxNs3685.aux_lem_16368 (AuxNs5099.card_lem_38 N) hγ
  have aux_sym_3898 := fun u =>
    AuxNs5099.AuxNs3685.aux_lem_16368 (AuxNs5099.card_lem_41 N s u) hγ
  have hk : aux_sym_5666 p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).aux_sym_60 measurable_real_toNNReal
  have hi1 : aux_sym_5666 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    aux_sym_5666.aux_decl_6.aux_decl_155 ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (zmodDef_303 p d d' v)) = AuxNs5099.aux_sym_378 B' γ from funext (hB' γ hγ),
    AuxNs5099.aux_eq_lem_11902 B' N s hγ, AuxNs5099.aux_sym_4076,
    AuxNs5099.AuxNs1035.aux_eq_lem_10364 B' (AuxNs5099.aux_sym_1605 N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine AuxNs5099.aux_eq_lem_8159 B' (hbase.add (aux_sym_3898 s)) (hk)
      (aux_sym_7047.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine AuxNs5099.aux_eq_lem_8159 B' (hbase.add (aux_sym_3898 t)) (hi1)
      (aux_sym_7047.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end AuxNs857

theorem measure_integrable_eq_zero_of_finset_lem (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, aux_sym_5666 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, aux_sym_5666 p γ → ∀ s, aux_sym_2804 (aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => AuxNs5099.zmodNnrealSumDef (AuxNs5099.hom (AuxNs5099.aux_sym_363 N) (fun _ => τ) μ)
    (fun t => AuxNs5099.hom (AuxNs5099.aux_sym_10411 N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [zmodNnrealSumDef, (card_lem_38 N).aux_eq_zero_lem_5 (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (card_lem_41 N OnePoint.infty t).aux_eq_zero_lem_5 (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact AuxNs5099.AuxNs1035.integrable_of_measure_lem (AuxNs5099.aux_sym_1605 N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, aux_sym_8385⟩ := AuxNs5099.aux_lem_4759 B hd
    simp only [aux_sym_8385 γ hγ]
    rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ, AuxNs5099.aux_sym_4076,
      AuxNs5099.AuxNs1035.integral_eq_lem_52 B' (AuxNs5099.aux_sym_1605 N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => of_zmod_nnreal_lem_66 N s OnePoint.infty γ μ)

theorem measurable_lin_indep_le_lem {η l : ℝ} (h : aux_sym_5591 p η l) : ∃ h_step_12601 h_step_26546 : ℝ → ℝ≥0, aux_sym_5666 p h_step_12601
    ∧ aux_sym_5666 p h_step_26546 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_26546 μ ≤ aux_sym_153 η l ∧ h_step_12601 μ - aux_sym_153 η l = aux_sym_18 η l μ ∧
        (h_step_12601 μ + h_step_26546 μ : ℝ) = 3 * l) ∧
    ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        aux_sym_312 p (aux_sym_1150 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (zmodDef_303 p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator h_step_12601) (zmodDef_303 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_26546)
              (zmodDef_303 p d d' (2 : ZMod p)) := by
  have h_step_6784 := h.aux_sym_9678
  have hb := AuxNs5099.card_lem_38 (aux_sym_1150 p)
  have hg := AuxNs5099.card_lem_41 (aux_sym_1150 p) (OnePoint.some 6)
  have hc := aux_sym_5666.const (p := p) l.toNNReal
  have h_step_15161 := (AuxNs5099.AuxNs3685.aux_lem_16368 hb hc).add
    (AuxNs5099.AuxNs3685.aux_lem_16368 (hg (OnePoint.some 6)) hc)
  have hp2 := (AuxNs5099.AuxNs3685.aux_lem_16368 hb hc).add
    (AuxNs5099.AuxNs3685.aux_lem_16368 (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, h_step_15161, hp2, fun μ hμ => aux_decl_303 h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, aux_sym_8385⟩ := AuxNs5099.aux_lem_4759 B hd
  have h_step_13127 := hc.aux_decl_155 hS
  simp only [aux_sym_8385 _ h_step_13127, aux_sym_8385 _ (h_step_15161.aux_decl_155 hS), aux_sym_8385 _ (hp2.aux_decl_155 hS)]
  rw [AuxNs5099.aux_eq_lem_11902 B' _ _ h_step_13127, AuxNs5099.aux_sym_4076, AuxNs5099.AuxNs1035.aux_eq_lem_10364 B'
    (AuxNs5099.aux_sym_1605 _ _ h_step_13127) (AuxNs5099.zmod_ne_lem_5 h_step_6784) fun u aux_sym_10106 h2 μ _ => by
      simp only [AuxNs5099.hom, ((AuxNs5099.zmod_eq_zero_of_nnreal_lem_2 h_step_6784 _).2 u aux_sym_10106 h2), mul_zero]]
  simp only [AuxNs5099.AuxNs3685.indicator_eq_lem_5 hb, AuxNs5099.AuxNs3685.indicator_eq_lem_5 (hg _),
    Set.indicator_add']

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
