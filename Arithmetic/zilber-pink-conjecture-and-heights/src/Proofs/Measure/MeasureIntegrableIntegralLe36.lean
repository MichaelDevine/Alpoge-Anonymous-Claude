module

public import Proofs.Measure.MeasureMatrixTendsto13

import Proofs.Measure.MeasurableMeasureIntegralEq37

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs1425
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem aux_le_lem_9003 (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem aux_le_lem_9984 (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem dist_eq_lem_97 (a b : M.F) : dist a b ^ 2 = aux_sym_2804 a ^ 2 + aux_sym_2804 b ^ 2 - 2 * aux_sym_6129 a b := by
  unfold aux_sym_6129; ring

instance (x y : M.F) : IsFiniteMeasure (measureDef_9 x y) := by unfold measureDef_9; infer_instance

theorem aux_lem_2067 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (measureDef_9 x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((aux_sym_6440.aux_lem_11108 x y).sub (aux_sym_6440.aux_lem_1879 x y))

theorem integral_dist_eq_lem_5 (x y : M.F) : ∫ t, t ^ 2 ∂measureDef_9 x y = dist x y ^ 2 := by
  rw [measureDef_9, integral_map (by fun_prop) (by fun_prop), aux_sym_6440.aux_sym_4449]

theorem aux_eq_lem_3337 (x y : M.F) : (measureDef_9 x y).real Set.univ = M.aux_sym_127 := by
  rw [measureDef_9, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, aux_sym_6440.aux_eq_lem_11026]; rfl

theorem integrable_lem_8 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact aux_le_lem_9003 t A)

theorem tendsto_nhds_lem_56 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem integral_dist_le_lem_8 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂measureDef_9 x y) + 2 * A ^ 2 * M.aux_sym_127 := by
  have hint := integrable_lem_8 (aux_lem_2067 x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (aux_lem_2067 x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => aux_le_lem_9984 t A
  simp only [Pi.add_apply] at this
  rw [integral_dist_eq_lem_5, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, aux_eq_lem_3337] at this; linarith

theorem aux_eq_lem_5545 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (V x : X) :
    aux_sym_6129 V (x ⊞₂ V) = aux_sym_6129 V x + aux_sym_6129 V V := by
  rw [aux_sym_7494 x V]; unfold aux_sym_6129; rw [dist_eq_lem_127, aux_eq_lem_15214, dist_self]; unfold aux_sym_6129; ring

theorem dist_le_of_nnreal_lem_27 (V x y : M.F) (t : ℝ≥0) : distNnrealIInfDef V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem dist_le_lem_265 (V x y : M.F) : distNnrealIInfDef V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using dist_le_of_nnreal_lem_27 V x y 1

theorem dist_eq_lem_5 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    distNnrealIInfDef V u u' = dist u u' := by
  unfold distNnrealIInfDef; simp_rw [aux_sym_3844.dist_eq_of_nnreal_lem_2 h]; exact ciInf_const

theorem dist_eq_lem_131 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    distNnrealIInfDef V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold distNnrealIInfDef
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using eq_of_nnreal_lem_262 w V 1 t, aux_sym_3844.dist_eq_of_nnreal_lem_2 h]
  exact ciInf_const

theorem dist_eq_lem_151 (V x : M.F) : distNnrealIInfDef V x V = dist x V := dist_eq_lem_5 (aux_eq_lem_5545 V x)

theorem aux_eq_lem_13063 (V u : M.F) : measureDef_9 (u ⊞₂ V) V = measureDef_9 u 0 := by
  have h0 : aux_sym_6440.aux_decl_825 u (0 : M.F) = (aux_sym_6440.aux_decl_3 u).map (fun a => (a, (0 : ℝ))) :=
    AuxNs2919.eq_of_measurable_lem_5 measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [aux_sym_6440.aux_sym_8603]
  unfold measureDef_9
  rw [aux_sym_7494 u V, aux_sym_6440.aux_eq_lem_4314 V (V ⊞₂ u), aux_sym_6440.aux_eq_lem_11724, h0, ← aux_sym_6440.aux_eq_lem_6242 V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem dist_le_lem_71 (V x u : M.F) :
    aux_sym_6129 x u - aux_sym_6129 V u ≤ (dist x V ^ 2 + aux_sym_2804 u ^ 2 - distNnrealIInfDef V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (aux_le_lem_8617 V x (u ⊞₂ V)) (dist_le_lem_277 V x (u ⊞₂ V)) 2
  linarith [dist_eq_lem_97 x (u ⊞₂ V), dist_eq_lem_97 x V, aux_eq_lem_15214 u V, aux_sym_10020.aux_lem_27896 x u V, aux_sym_876 V u]

theorem dist_eq_lem_12 {V x y z : M.F} (h : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := aux_sym_3844.dist_eq_of_nnreal_lem_2 (aux_eq_lem_5545 V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using aux_sym_2792 (1 : ℝ≥0) 1 V] at h1
  rw [← h1, dist_eq_lem_97, dist_eq_lem_97 x V, dist_eq_lem_97 y V, dist_eq_lem_97 x y, aux_eq_lem_15214, ← aux_sym_2604 ((2 : ℝ≥0) • V), aux_sym_3973,
    eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876 (x ⊞₂ y) V, h, aux_sym_876 x V, aux_sym_876 y V]
  push_cast; ring

theorem dist_le_lem_158 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : distNnrealIInfDef V z x ≤ dist y V :=
  (dist_le_lem_265 V z x).trans (by rw [← e]; simpa using dist_lem_19 x y x V)

end aux_sym_4249.aux_sym_1256.AuxNs1425
