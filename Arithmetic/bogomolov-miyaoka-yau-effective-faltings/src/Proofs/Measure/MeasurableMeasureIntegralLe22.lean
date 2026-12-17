import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Measure.MeasurableMeasureIntegralLe15

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs884

open AuxNs6225 AuxNs6225.AuxNs9
open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_sym_127 (N : ℕ) (α : ℝ) (hα : 0 ≤ α) (p : ℂ[X]) (c : ℂ) (ρ : ℝ) (hN : p.natDegree ≤ N) (hρ : 0 < ρ) :
    ENNReal.ofReal (Real.pi / 2 * ((1 / ((N : ℝ) + 1) / 2) ^ N) ^ α * ‖p.eval c‖ ^ α * ρ ^ 2) ≤
      ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α) := by
  set δ : ℝ := 1 / ((N : ℝ) + 1) with h_step_52427
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_step_9379 : (N : ℝ) * δ ^ 2 ≤ 1 / 4 := by
    rw [h_step_52427, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  set k : ℝ := δ / 2 with h_step_4589
  have aux_sym_6142 : 0 ≤ k := by positivity
  have aux_sym_6640 : k ≤ 1 := by rw [h_step_4589]; linarith
  set U : Set ℂ := ⋃ z ∈ p.roots.toFinset, Metric.ball z (δ * ρ) with hU
  set S : Set ℂ := Metric.ball c ρ \ U with h_step_38171
  have hS : MeasurableSet S :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hvol : ∀ (a : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (Metric.ball a r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    intro a r hr
    rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  have aux_sym_2202 : ∀ T ∈ S, (k ^ N) ^ α * ‖p.eval c‖ ^ α ≤ ‖p.eval T‖ ^ α := by
    intro T hT
    rw [h_step_38171, Set.mem_sdiff, hU] at hT
    obtain ⟨h_step_13241, hTU⟩ := hT
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, not_exists] at hTU
    have h_step_54295 : ∀ z ∈ p.roots, k * ‖c - z‖ ≤ ‖T - z‖ := fun z hz =>
      norm_le_of_complex_dist_lem_6 c z T δ ρ aux_sym_6035.le hδ1 (Metric.mem_ball.mp h_step_13241)
        (fun h => hTU z hz (Metric.mem_ball.mpr h))
    have aux_sym_8200 := norm_card_le_of_complex_lem_12 p.roots T c k aux_sym_6142 h_step_54295
    have hcard : Multiset.card p.roots ≤ N :=
      (IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN
    have h_step_47642 : k ^ N ≤ k ^ Multiset.card p.roots := pow_le_pow_of_le_one aux_sym_6142 aux_sym_6640 hcard
    have h_step_7688 : k ^ N * ‖p.eval c‖ ≤ ‖p.eval T‖ := by
      rw [eval_prod_eq_of_poly_lem_7 p c, eval_prod_eq_of_poly_lem_7 p T, norm_mul, norm_mul]
      calc k ^ N * (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖)
          ≤ k ^ Multiset.card p.roots *
              (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖) :=
            mul_le_mul_of_nonneg_right h_step_47642 (by positivity)
        _ = ‖p.leadingCoeff‖ *
              (k ^ Multiset.card p.roots * ‖(p.roots.map fun z => c - z).prod‖) := by ring
        _ ≤ ‖p.leadingCoeff‖ * ‖(p.roots.map fun z => T - z).prod‖ :=
            mul_le_mul_of_nonneg_left aux_sym_8200 (norm_nonneg _)
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) h_step_7688 hα
  have h_step_14318 : MeasureTheory.volume U ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
    have hc : (p.roots.toFinset.card : ℝ) ≤ N := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans
        ((IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN)
    calc MeasureTheory.volume U
        ≤ ∑ z ∈ p.roots.toFinset, MeasureTheory.volume (Metric.ball z (δ * ρ)) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ z ∈ p.roots.toFinset, ENNReal.ofReal ((δ * ρ) ^ 2 * Real.pi) :=
          Finset.sum_congr rfl fun z _ => hvol z _ (by positivity)
      _ = ENNReal.ofReal (p.roots.toFinset.card * ((δ * ρ) ^ 2 * Real.pi)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
          apply ENNReal.ofReal_le_ofReal
          have h_step_30745 : 0 ≤ ρ ^ 2 * Real.pi := by positivity
          calc (p.roots.toFinset.card : ℝ) * ((δ * ρ) ^ 2 * Real.pi)
              = (p.roots.toFinset.card * δ ^ 2) * (ρ ^ 2 * Real.pi) := by ring
            _ ≤ (N * δ ^ 2) * (ρ ^ 2 * Real.pi) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) h_step_30745
            _ ≤ 1 / 4 * (ρ ^ 2 * Real.pi) := mul_le_mul_of_nonneg_right h_step_9379 h_step_30745
            _ = ρ ^ 2 * Real.pi / 4 := by ring
  have h_step_54617 : ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) ≤ MeasureTheory.volume S := by
    have hsub : Metric.ball c ρ ⊆ S ∪ U := by
      intro T hT
      by_cases h : T ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hT, h⟩
    have h1 : ENNReal.ofReal (ρ ^ 2 * Real.pi) ≤
        MeasureTheory.volume S + ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
      rw [← hvol c ρ hρ.le]
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl h_step_14318))
    have h2 := tsub_le_iff_right.mpr h1
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
    nlinarith [Real.pi_pos, sq_nonneg ρ]
  calc ENNReal.ofReal (Real.pi / 2 * (k ^ N) ^ α * ‖p.eval c‖ ^ α * ρ ^ 2)
      = ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) *
          ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) * MeasureTheory.volume S := by gcongr
    _ = ∫⁻ _ in S, ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) :=
        (MeasureTheory.setLIntegral_const _ _).symm
    _ ≤ ∫⁻ T in S, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.setLIntegral_mono' hS fun T hT => ENNReal.ofReal_le_ofReal (aux_sym_2202 T hT)
    _ ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.lintegral_mono_set Set.sdiff_subset

theorem aux_lem_13476 : integralPolyComplexDef_2 := by
  have one : ∀ p : ℕ × ℝ, (1 : ℝ) ≤ ((2 * ((p.1 : ℝ) + 1)) ^ p.1) ^ ⌈p.2⌉₊ := fun p =>
    one_le_pow₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]))
  refine ⟨fun p => aux_decl_401 (((2 * ((p.1 : ℝ) + 1)) ^ p.1) ^ ⌈p.2⌉₊)⁻¹,
    .aux_lem_1230 (.aux_lem_28723 _ one) (by simp only [inv_inv]; fun_prop), fun N α hα => ⟨_, by positivity, rfl, ?_⟩⟩
  intro p c ρ hN hρ
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (aux_sym_127 N α hα p c ρ hN hρ)
  have e : (1 / ((N : ℝ) + 1) / 2) ^ N = ((2 * ((N : ℝ) + 1)) ^ N)⁻¹ := by
    rw [← inv_pow]; congr 1; field_simp
  have h1 : (1 : ℝ) ≤ (2 * ((N : ℝ) + 1)) ^ N := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have h2 : (((2 * ((N : ℝ) + 1)) ^ N) ^ ⌈α⌉₊)⁻¹ ≤ ((1 / ((N : ℝ) + 1) / 2) ^ N) ^ α := by
    rw [e, Real.inv_rpow (by positivity), ← Real.rpow_natCast _ ⌈α⌉₊]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil α))
  have h3 : (1 : ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)) (by positivity)
  exact le_mul_of_one_le_left (by positivity) h3

end aux_sym_5167.aux_sym_7037.AuxNs884
