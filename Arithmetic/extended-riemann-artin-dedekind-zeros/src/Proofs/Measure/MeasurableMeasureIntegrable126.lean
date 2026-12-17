module

public import Proofs.Matrix.MatrixEnnrealNnrealLe4
public import Proofs.Measure.MeasurableMeasureIntegrableLe66

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

theorem integrable_lem_44 {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) (c : ℝ) :
    IntegrableOn (fun a => aux_sym_127 L - val (x.step a)) (Iio c) := by
  have hmono : Monotone fun a => aux_sym_127 L - val (x.step a) := fun a b h =>
    sub_le_sub_left (aux_sym_6440.aux_sym_5520 (x.anti h)) _
  refine IntegrableOn.mono_set (IntegrableOn.union ?_
      ((hmono.monotoneOn _).integrableOn_isCompact isCompact_Icc))
    fun a (ha : a < c) => (lt_or_ge a (-1)).imp id fun h => ⟨h, ha.le⟩
  refine Integrable.mono' (x.integrable_fld_2.mono_set (Iio_subset_Iio (by norm_num))).norm
    hmono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a (ha : a < -1)
  rw [norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

theorem sum_le_of_matrix_lem_25 {M : aux_sym_3844.{0} ℚ} {σ κ : Type} [Fintype σ] [DecidableEq σ] (v : Matrix σ κ ℤ)
    (U : κ → M.Sub Unit) (e : σ → κ) (he : ∀ j j', v j' (e j) = if j' = j then 1 else 0) :
    aux_sym_3844.aux_sym_6360 (⊤ : M.Sub σ) - aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v U) ≤ ∑ j, (M.aux_sym_127 - aux_sym_3844.aux_sym_6360 (U (e j))) := by
  have hj : ∀ j, M.aux_sym_127 - aux_sym_3844.aux_sym_6360 (U (e j)) = (M.rel ⊤ (U (e j))).toReal :=
    fun j => (aux_sym_3844.aux_eq_lem_7888 le_top).symm
  simp_rw [hj, ← aux_sym_3844.aux_eq_lem_7888 (le_top : matrixISupDef_2 v U ≤ ⊤),
    ← ENNReal.toReal_sum fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _) ?_
  have hT : (⊤ : M.Sub σ) = aux_sym_3327 (1 : Matrix σ σ ℚ) fun _ => ⊤ := by
    rw [matrix_eq_lem_307, AuxStruct26.Sub.aux_eq_lem_10144]
  rw [hT]
  refine sum_le_of_matrix_lem_24 M.toAuxStruct318 1 (fun _ => ⊤) (fun j => U (e j)) fun j => ?_
  rw [matrixISupDef_2]
  convert le_iSup (fun i => AuxStruct26.Sub.aux_sym_139 (fun j' => ((v j' i : ℤ) : ℚ)) (U i)) (e j) using 2
  funext m
  simp [he, Matrix.one_apply]

section real
variable {f : ℝ → ℝ} {m : ℝ}

theorem integrable_integral_lt_lem_2 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (Integrable fun β => Real.exp (a * β) * if β < 0 then m else 0) ∧
      a * ∫ β, (Real.exp (a * β) * if β < 0 then m else 0) = m := by
  have h : (fun β => Real.exp (a * β) * if β < 0 then m else 0) =
      (Iio 0).indicator fun β => m * Real.exp (a * β) := by
    funext β; by_cases hβ : β < 0 <;> simp [indicator, hβ, mul_comm]
  rw [h, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio,
    integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic ha, mul_zero,
    Real.exp_zero]
  exact ⟨((integrableOn_exp_mul_Iic ha 0).mono_set Iio_subset_Iic_self).const_mul m,
    by field_simp⟩

theorem tendsto_nhds_lem_157 (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (high : Integrable fun β => Real.exp β * f β) (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => ∫ β, Real.exp (1 / L * β) * (f β - if β < 0 then m else 0)) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β => Real.exp β * f β + (Iio 0).indicator (fun β => m - f β) β)
    (Eventually.of_forall fun L => ((measurable_const.mul measurable_id).exp.mul
      (hf.sub (Measurable.ite measurableSet_Iio measurable_const
        measurable_const))).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun β => ?_)
    (high.add ((integrable_indicator_iff measurableSet_Iio).2 low))
    (Eventually.of_forall fun β => ?_)
  · have h_step_48468 : 0 ≤ β → 1 / (L : ℝ) * β ≤ β := fun hβ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · simpa using hβ
      · exact mul_le_of_le_one_left hβ (div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity))
    by_cases hβ : β < 0
    · simp only [hβ, if_true, indicator, mem_Iio, norm_mul, Real.norm_eq_abs, Real.abs_exp,
        abs_of_nonpos (sub_nonpos.2 (hm β))]
      have h1 : Real.exp (1 / L * β) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ.le)
      nlinarith [Real.exp_pos β, Real.exp_pos (1 / L * β), h₀ β, hm β]
    · simp only [hβ, if_false, indicator, mem_Iio, sub_zero, add_zero, norm_mul, Real.norm_eq_abs,
        Real.abs_exp, abs_of_nonneg (h₀ β)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h_step_48468 (not_lt.1 hβ))) (h₀ β)
  · convert ((tendsto_one_div_atTop_nhds_zero_nat.mul_const β).rexp.mul_const
      (f β - if β < 0 then m else 0)) using 2
    simp

theorem tendsto_filter_lem_8 {J : ℕ → ℝ} {J₀ : ℝ} (hm : 0 < m) (aux_sym_5952 : Tendsto J atTop (𝓝 J₀)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (m + 1 / L * J L) - Real.log m))) atTop (𝓝 J₀) := by
  have h0 : Tendsto (fun L : ℕ => 1 / (L : ℝ) * J L) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.mul aux_sym_5952
  have hg : Tendsto (fun L : ℕ => (L : ℝ) * (1 / L * J L / m)) atTop (𝓝 (J₀ / m)) :=
    (aux_sym_5952.div_const m).congr' <| (eventually_ne_atTop 0).mono fun L hL => by
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
      field_simp
  have e : m * (J₀ / m) = J₀ := by field_simp
  have := (Real.tendsto_nat_mul_log_one_add_of_tendsto hg).const_mul m
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [h0.eventually (lt_mem_nhds (neg_lt_zero.2 hm))] with L hL
  rw [← Real.log_div (ne_of_gt (by linarith)) hm.ne', add_div, div_self hm.ne']

theorem integral_tendsto_lt_of_measurable_lem {V : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (hV : ∀ a > 0, (Integrable fun β => Real.exp (a * β) * f β) ∧
      V a = ∫ β, a * Real.exp (a * β) * f β)
    (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (V (1 / L)) - Real.log m))) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  have hm0 : 0 ≤ m := (h₀ 0).trans (hm 0)
  rcases hm0.eq_or_lt with rfl | hpos
  · have : ∀ β, f β = 0 := fun β => le_antisymm (hm β) (h₀ β)
    simp [this]
  have key : ∀ a > 0, V a = m + a * ∫ β, Real.exp (a * β) * (f β - if β < 0 then m else 0) := by
    intro a ha
    obtain ⟨hi, aux_sym_6589⟩ := hV a ha
    obtain ⟨hw, hw'⟩ := integrable_integral_lt_lem_2 ha m
    simp_rw [mul_sub]
    rw [integral_sub hi hw, aux_sym_6589, mul_sub, hw']
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    ring
  have high : Integrable fun β => Real.exp β * f β := by simpa using (hV 1 one_pos).1
  refine (tendsto_filter_lem_8 hpos (tendsto_nhds_lem_157 hf h₀ hm high low)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [key _ (by positivity)]
end real

end aux_sym_4249.AuxNs65.AuxNs4112
