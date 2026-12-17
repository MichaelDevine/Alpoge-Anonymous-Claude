module

public import Proofs.Measure.MeasurableMeasureIntegrableLe63
public import Proofs.Measure.MeasureIntegrableIntegralEqZero8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_14963 : AuxNs1460 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem of_nnreal_lem_34 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem of_nnreal_lem_290 (A : ℝ≥0) : AuxNs1460 fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (of_nnreal_lem_34 A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem eq_of_nnreal_lem_233 (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem aux_mem_lem_2672 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem aux_lem_24862 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : AuxNs1460 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := aux_mem_lem_2672 hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem integral_dist_eq_lem_7 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x : aux_sym_6440 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.aux_decl_3 := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [aux_sym_4449, aux_eq_lem_11156, aux_eq_lem_8437, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem integral_dist_eq_lem_10 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.aux_decl_3 := by
  simpa [aux_eq_lem_174] using integral_dist_eq_lem_7 id φ aux_lem_14963 h x

theorem of_nnreal_lem_489 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : aux_sym_6440 L → aux_sym_6440 L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [aux_sym_4449, aux_eq_lem_11156, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, aux_sym_4449, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((aux_lem_11108 x y).sub (aux_lem_1879 x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem of_nnreal_lem_366 (A : ℝ≥0) : LipschitzWith 1 (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) := by
  rw [show (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) = comp _ (of_nnreal_lem_290 A) from funext (eq_of_nnreal_lem_430 A _)]
  exact of_nnreal_lem_489 _ (of_nnreal_lem_34 A)

theorem integral_dist_eq_of_nnreal_lem (A : ℝ≥0) (x : aux_sym_6440 L) :
    dist x (x.aux_decl_133 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.aux_decl_3 := by
  rw [eq_of_nnreal_lem_430 A (of_nnreal_lem_290 A) x, integral_dist_eq_lem_10]
  exact integral_congr_ae (ae_of_all _ fun a => eq_of_nnreal_lem_233 A a)

theorem le_of_measurable_measure_lem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem dist_le_lem_299 {δ θ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) :
    dist x (x.aux_decl_82 δ θ hδ) ≤ δ * √(aux_sym_127 L) := by
  rw [aux_eq_lem_2663 hδ (aux_lem_24862 hδ θ), ← aux_eq_lem_8542 x]
  exact le_of_measurable_measure_lem hδ.le (integral_dist_eq_lem_10 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(aux_mem_lem_2672 hδ θ a).1], (aux_mem_lem_2672 hδ θ a).2⟩)

theorem dist_le_lem_143 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux_sym_366 δ)
    (h₂ : y ≤ x.aux_sym_366 δ) : dist x y ≤ δ * √(aux_sym_127 L) := by
  have h : ∀ᵐ p ∂aux_decl_825 x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (aux_eq_lem_4314 x y ▸ aux_le_lem_9365 h₂)
  rw [← aux_eq_lem_11026 x y]
  exact le_of_measurable_measure_lem hδ (aux_sym_4449 x y) (((aux_le_lem_9365 h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun A : ℝ≥0 => aux_decl_133 A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.aux_decl_3) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.aux_decl_3) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (aux_lem_10232 x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← integral_dist_eq_of_nnreal_lem, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end aux_sym_6440.AuxNs6457
end aux_sym_4249
