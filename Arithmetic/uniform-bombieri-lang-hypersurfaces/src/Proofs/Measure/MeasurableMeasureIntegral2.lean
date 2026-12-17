module

public import Proofs.Measure.MeasureIntegrableIntegralLe22
public import Proofs.Measure.MeasureIntegrableIntegralEqZero4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_14963 : AuxNs1460 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem of_nnreal_lem_290 (A : ℝ≥0) : AuxNs1460 fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem of_nnreal_lem_34 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem eq_of_nnreal_lem_233 (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem aux_mem_lem_2672 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem aux_lem_24862 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : AuxNs1460 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := aux_mem_lem_2672 hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem integral_dist_eq_lem_7 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x : aux_sym_6440 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.aux_decl_3 := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [aux_sym_4449, aux_eq_lem_11156, aux_eq_lem_8437, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem integral_dist_eq_lem_10 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.aux_decl_3 := by
  simpa only [aux_eq_lem_174, id_eq] using integral_dist_eq_lem_7 id φ aux_lem_14963 h x

theorem of_nnreal_lem_489 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : aux_sym_6440 L → aux_sym_6440 L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, aux_sym_4449, aux_sym_4449, aux_eq_lem_11156, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((aux_lem_11108 x y).sub (aux_lem_1879 x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem of_nnreal_lem_366 (A : ℝ≥0) : LipschitzWith 1 (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) := by
  rw [show (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) = comp _ (of_nnreal_lem_290 A) from funext (eq_of_nnreal_lem_430 A _)]
  exact of_nnreal_lem_489 _ (of_nnreal_lem_34 A)

theorem integral_dist_eq_of_nnreal_lem (A : ℝ≥0) (x : aux_sym_6440 L) : dist x (x.aux_decl_133 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.aux_decl_3 := by
  rw [eq_of_nnreal_lem_430 A (of_nnreal_lem_290 A), integral_dist_eq_lem_10]
  simp only [eq_of_nnreal_lem_233]

theorem le_of_measurable_measure_lem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem dist_le_lem_299 {δ θ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) : dist x (x.aux_decl_82 δ θ hδ) ≤ δ * √(aux_sym_127 L) := by
  rw [aux_eq_lem_2663 hδ (aux_lem_24862 hδ θ), ← aux_eq_lem_8542 x]
  refine le_of_measurable_measure_lem hδ.le (integral_dist_eq_lem_10 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := aux_mem_lem_2672 hδ θ a
  rwa [abs_of_nonneg h₁]

theorem dist_le_lem_143 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux_sym_366 δ) (h₂ : y ≤ x.aux_sym_366 δ) :
    dist x y ≤ δ * √(aux_sym_127 L) := by
  have up := aux_le_lem_9365 h₁
  have down := aux_le_lem_9365 h₂
  rw [aux_eq_lem_4314 x y] at down
  rw [← aux_eq_lem_11026 x y]
  refine le_of_measurable_measure_lem hδ (aux_sym_4449 x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun A : ℝ≥0 => aux_decl_133 A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.aux_decl_3) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.aux_decl_3)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (aux_lem_10232 x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← integral_dist_eq_of_nnreal_lem, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end aux_sym_6440.AuxNs6457
end aux_sym_4249
