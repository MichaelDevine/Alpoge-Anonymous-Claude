module

public import Proofs.Measure.MeasureMatrixTendsto5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1425
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

instance (x y : M.F) : IsFiniteMeasure (measureDef_9 x y) := by unfold measureDef_9; infer_instance

theorem aux_lem_2067 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (measureDef_9 x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((aux_sym_6440.aux_lem_11108 x y).sub (aux_sym_6440.aux_lem_1879 x y))

theorem integral_dist_eq_lem_5 (x y : M.F) : ∫ t, t ^ 2 ∂measureDef_9 x y = dist x y ^ 2 := by
  rw [aux_sym_6440.aux_sym_4449, measureDef_9, integral_map (by fun_prop) (by fun_prop)]

theorem aux_eq_lem_3337 (x y : M.F) : (measureDef_9 x y).real Set.univ = M.aux_sym_127 := by
  rw [measureDef_9, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, aux_sym_6440.aux_eq_lem_11026]
  rfl

theorem integrable_lem_8 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_nhds_lem_56 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem integral_dist_le_lem_8 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂measureDef_9 x y) + 2 * A ^ 2 * M.aux_sym_127 := by
  have int := integrable_lem_8 (aux_lem_2067 x y) A
  rw [← integral_dist_eq_lem_5, ← aux_eq_lem_3337 x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (aux_lem_2067 x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem aux_eq_lem_5545 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (V x : X) :
    aux_sym_6129 V (x ⊞₂ V) = aux_sym_6129 V x + aux_sym_6129 V V := by
  have h₁ := dist_lem V (V ⊞₂ x)
  rw [dist_eq_lem_127, aux_eq_lem_15214] at h₁
  rw [aux_sym_7494, aux_sym_2604]
  linarith

theorem dist_le_of_nnreal_lem_27 (V x y : M.F) (t : ℝ≥0) : distNnrealIInfDef V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem dist_le_lem_265 (V x y : M.F) : distNnrealIInfDef V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using dist_le_of_nnreal_lem_27 V x y 1

theorem dist_eq_lem_5 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') : distNnrealIInfDef V u u' = dist u u' := by
  simp only [distNnrealIInfDef, aux_sym_6944 V u u' h, ciInf_const]

theorem dist_eq_lem_131 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    distNnrealIInfDef V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← eq_of_nnreal_lem_262, one_smul]
  simp only [distNnrealIInfDef, shift, aux_sym_6944 V u u' h, ciInf_const]

theorem dist_eq_lem_151 (V x : M.F) : distNnrealIInfDef V x V = dist x V := dist_eq_lem_5 (aux_eq_lem_5545 V x)

theorem aux_eq_lem_13063 (V u : M.F) : measureDef_9 (u ⊞₂ V) V = measureDef_9 u 0 := by
  simpa only [aux_sym_3680] using aux_eq_lem_11394 V u 0 (by simp)

theorem dist_le_lem_71 (V x u : M.F) :
    aux_sym_6129 x u - aux_sym_6129 V u ≤ (dist x V ^ 2 + aux_sym_2804 u ^ 2 - distNnrealIInfDef V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (aux_le_lem_8617 V x (u ⊞₂ V)) (dist_le_lem_277 V x (u ⊞₂ V)) 2
  rw [dist_lem, aux_eq_lem_15214] at h₁
  have h₂ := aux_lem_27896 x u V
  rw [dist_lem, aux_sym_876 V u]
  linarith

theorem dist_eq_lem_12 {V x y z : M.F} (h : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := aux_sym_6944 V z V (aux_eq_lem_5545 V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using aux_sym_2792 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 _ V, h, dist_lem, dist_lem, dist_lem,
    aux_sym_876 x V, aux_sym_876 y V]
  push_cast
  ring

theorem dist_le_lem_158 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : distNnrealIInfDef V z x ≤ dist y V := by
  refine (dist_le_lem_265 V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using dist_lem_19 x y x V

end aux_sym_4249.aux_sym_1256.AuxNs1425
