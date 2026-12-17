module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasurableMeasureIntegral123
import Proofs.Measure.MeasurableMeasureIntegralEq46
import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.MeasurableMeasureNs71
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

section AuxNs2219

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem aux_le_lem_1413 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (aux_sym_3898 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.aux_sym_6004 k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.aux_sym_6004 k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.aux_sym_6004 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.aux_sym_6004, h], by simpa [Cone.aux_sym_6004, h] using hhi, by simp [Cone.aux_sym_6004, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨h_step_32383, h_step_27654⟩, h2, -⟩ := aux_sym_3898 m μ hd
    have hμ : 0 < μ := hlo.trans_le h_step_32383
    have ht : (Cone.aux_sym_6004 k a c m μ : ℝ) = μ / k := by
      simp only [Cone.aux_sym_6004, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right h_step_27654 hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem aux_lem_13585 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (aux_sym_3898 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    AuxNs5949 n (a - Cone.aux_sym_6004 k a c) ∧ AuxNs5949 n (c + Cone.aux_sym_6004 k a c) := by
  have htc : ∀ m μ, Cone.aux_sym_6004 k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (aux_le_lem_1413 hk hlo hlh aux_sym_3898 m μ).1
    exact_mod_cast this
  have aux_sym_1270 : ∀ m, Measurable (Cone.aux_sym_6004 k a c m) := fun m => by
    unfold Cone.aux_sym_6004
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have aux_sym_6647 : ∀ m, n ≤ m → Cone.aux_sym_6004 k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.aux_sym_6004, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (aux_sym_1270 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (aux_sym_1270 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.aux_sym_6004 k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.aux_sym_6004 k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, aux_sym_6647 m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.aux_sym_6004 k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.aux_sym_6004 k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, aux_sym_6647 m hm]

end AuxNs2219


section Integrals

open MeasureTheory

private theorem integral_eq_lem_111 {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂aux_sym_1256.measureEnnrealDef p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : aux_sym_1256.measureEnnrealDef p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrable_of_measurable_lem_6 {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (aux_sym_1256.measureEnnrealDef p) := by
  have := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrable_nnreal_of_measurable_lem {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (aux_sym_1256.measureEnnrealDef p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrable_of_measurable_lem_6 (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section AuxNs2219

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem integral_le_of_measurable_nnreal_lem_4 (h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    aux_sym_4249.AuxNs4096.integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p f) + aux_sym_4249.AuxNs4096.integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p g) -
        2 / k * ∫ μ in aux_sym_4249.AuxNs4096.aux_decl_165 p, ((f μ : ℝ) - g μ) ≤
      aux_sym_4249.AuxNs4096.integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f - t)) (aux_sym_9833.aux_sym_23 p (f - t)) +
        aux_sym_4249.AuxNs4096.integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (g + t)) (aux_sym_9833.aux_sym_23 p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have h_step_26491 : ∀ h : ℝ → ℝ≥0, aux_sym_9833.aux_sym_23 p h = I.indicator h := fun h => by simp only [aux_sym_9833.aux_sym_23, h_step_41930, hI]
  have h_step_37723 : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have h_step_2978 : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have h_step_23932 : ∫ μ, q μ ∂aux_sym_1256.measureEnnrealDef p = 1 / k * ∫ μ in aux_sym_4249.AuxNs4096.aux_decl_165 p, ((f μ : ℝ) - g μ) := by
    rw [integral_eq_lem_111, h_step_41930, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases h_step_33305 : μ ∈ I
      · rw [hq, Set.indicator_of_mem h_step_33305, Set.indicator_of_mem h_step_33305, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem h_step_33305, Set.indicator_of_notMem h_step_33305, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (aux_sym_1256.measureEnnrealDef p) := by
    refine integrable_of_measurable_lem_6 ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (h_step_37723 μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast h_step_2978 μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have h_step_43354 := integrable_nnreal_of_measurable_lem (p := p) hIm hf hfB
  have h_step_49723 := integrable_nnreal_of_measurable_lem (p := p) hIm hg fun μ => (h_step_2978 μ).trans (hfB μ)
  have h_step_17739 := integrable_nnreal_of_measurable_lem (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have h_step_11589 := integrable_nnreal_of_measurable_lem (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in aux_sym_4249.AuxNs4096.aux_decl_165 p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂aux_sym_1256.measureEnnrealDef p := by
    rw [h_step_23932]; ring
  have hsub := integral_sub (μ := aux_sym_1256.measureEnnrealDef p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (h_step_43354.add h_step_49723) (iq.const_mul 2)
  have aux_sym_1264 := integral_add (μ := aux_sym_1256.measureEnnrealDef p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) h_step_43354 h_step_49723
  have h_step_10283 := integral_add (μ := aux_sym_1256.measureEnnrealDef p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) h_step_17739 h_step_11589
  have aux_sym_514 := integral_const_mul (μ := aux_sym_1256.measureEnnrealDef p) (2 : ℝ) q
  have hmono := integral_mono (μ := aux_sym_1256.measureEnnrealDef p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((h_step_43354.add h_step_49723).sub (iq.const_mul 2)) (h_step_17739.add h_step_11589) (fun μ => ?_)
  · unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef
    simp only [h_step_26491]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (h_step_37723 μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem aux_le_lem_8876 (hW : auxDef_5356) (hk : 0 < k) (hlo : 0 < lo) (ha : AuxNs5949 n a)
    (hc : AuxNs5949 n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (aux_sym_3898 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.aux_decl_156 p n a a + Cone.aux_decl_156 p n c c - 2 / k * nnrealFinsetSumDef_4 p n a c ≤
      Cone.aux_decl_156 p n (a - Cone.aux_sym_6004 k a c) (a - Cone.aux_sym_6004 k a c) +
        Cone.aux_decl_156 p n (c + Cone.aux_sym_6004 k a c) (c + Cone.aux_sym_6004 k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_35010 : ∀ m μ, (Cone.aux_sym_6004 k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.aux_sym_6004 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have aux_sym_7719 : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have aux_sym_9449 : Cone.aux_sym_6004 k a c m μ = 0 :=  by simp [Cone.aux_sym_6004, he]
      rw [aux_sym_9449, aux_sym_7719, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have aux_sym_8036 : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨h_step_32383, -⟩, h2, -⟩ := aux_sym_3898 m μ aux_sym_8036
      have hμ : 0 < μ := lt_of_lt_of_le hlo h_step_32383
      have ht : (Cone.aux_sym_6004 k a c m μ : ℝ) = μ / k := by
        have aux_sym_799 : Cone.aux_sym_6004 k a c m μ = μ.toNNReal / k := by simp [Cone.aux_sym_6004, he]
        rw [aux_sym_799, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) h_step_17142.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.aux_sym_6004 k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.aux_decl_156 nnrealFinsetSumDef_4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => integral_le_of_measurable_nnreal_lem_4 (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (h_step_35010 m μ).1) (fun μ => (h_step_35010 m μ).2)

end AuxNs2219


private theorem log_eq_lem_106 {p : ℕ} [Fact p.Prime] : (measureEnnrealDef p).real Set.univ = Real.log p := by
  have h1 : (measureEnnrealDef p).real Set.univ = ((measureEnnrealDef p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have aux_sym_5417 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, AuxNs6342.measure_log_eq_lem, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal aux_sym_5417]

theorem aux_le_lem_7963 {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.aux_sym_6029 p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  have hi : ∀ i, AuxNs4096.aux_decl_804 p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9833.aux_sym_23 p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂measureEnnrealDef p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, log_eq_lem_106]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(aux_sym_9833.aux_sym_23 p (f i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.aux_sym_6029 p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end aux_sym_9833.MeasurableMeasureNs71
