import Proofs.Measure.MeasureMvpolyComplex13

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs3595
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open AuxNs329

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem integral_complex_eq_of_ennreal_lem_3 (C : aux_sym_2191 X 1) (g : X → ℝ≥0∞) :
    C.aux_sym_127 g = ∫⁻ z : ℂ, ∑' x : C.aux_sym_124 (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem integral_ennreal_lt_of_continuous_lem (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (mvpolyComplexNormDef_12 C.Δ ρ)ᶜ, ∑' x : C.aux_sym_124 (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := le_of_mvpoly_complex_lem sh hC (compact_of_mvpoly_complex_lem C.Δ ρ)
    (fun z hz => mvpoly_eval_ne_zero_of_complex_lem_10 hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.aux_sym_377 : ℝ≥0∞) * ENNReal.ofReal c)
    (of_mvpoly_complex_lem_9 C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := mvpoly_dist_ne_zero_lem_2 sh hC (mvpoly_eval_ne_zero_of_complex_lem_10 hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [sum_eq_of_ennreal_nnreal_lem_8 hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (compact_of_mvpoly_complex_lem C.Δ ρ).measure_lt_top

theorem indicator_sum_of_complex_lem (h : C.mvpolyComplexContinuousDef β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (mvpolyComplexNormDef_12 C.Δ ρ).indicator (fun z => ∑' x : C.aux_sym_124 (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(complexNormDef_42 (e i) ρ ∩ complexOptionDef_17 (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ mvpolyComplexNormDef_12 C.Δ ρ
  · have hb := complex_eq_lem_305 h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ complexNormDef_42 (e i) ρ ∩ complexOptionDef_17 (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (iff_of_complex_lem_101 h hρ hρr i (aux_subset_lem_27 _ hρr s.2.1)).2 s.2.1

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs3595
