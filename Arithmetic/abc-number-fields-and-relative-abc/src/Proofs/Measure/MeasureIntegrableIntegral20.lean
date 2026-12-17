module

public import Proofs.Measure.MeasurePolyMatrixEq6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

abbrev auxDef_5823 (z : M.F) (θ : ℝ) : M.F := (z.aux_sym_366 θ).aux_decl_82 1 0 one_pos

theorem aux_eq_lem_2038 (z : M.F) (θ a : ℝ) : (auxDef_5823 z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem aux_lem_15078 (z : M.F) (θ : ℝ) (n : ℕ) : AuxNs2652 ((auxDef_5823 z θ).aux_decl_133 n) n := by
  refine ⟨fun a => ?_, (aux_sym_6440.of_nnreal_lem_371 _ n).low _ le_rfl, (aux_sym_6440.of_nnreal_lem_371 _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [aux_sym_6440.aux_sym_7525, aux_eq_lem_2038, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem le_of_nnreal_lem_113 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.aux_decl_133 A).step a ≤ (z'.aux_decl_133 A).step a := by
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem aux_le_lem_7017 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    aux_sym_2804 ((auxDef_5823 z θ).aux_decl_133 n) ≤ √M.aux_sym_127 + (aux_sym_2804 z + √M.aux_sym_127) := by
  have clip := (aux_sym_6440.of_nnreal_lem_366 (n : ℝ≥0)).dist_le_mul (auxDef_5823 z θ) 0
  rw [(aux_sym_6440.aux_lem_2976.mono (NNReal.coe_nonneg _)).aux_eq_lem_10710, NNReal.coe_one, one_mul] at clip
  have round := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (z.aux_sym_366 θ)
  rw [one_mul, dist_comm] at round
  have const : aux_sym_2804 ((0 : M.F).aux_sym_366 θ) ≤ √M.aux_sym_127 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [aux_sym_6440.aux_eq_lem_13215]
    have := aux_sym_6440.aux_le_lem_8212 (x := (aux_sym_6440.const θ : M.F)) (R := 1)
      (aux_sym_6440.aux_eq_lem_12571 (by linarith [hθ.1])) fun a ha => aux_sym_6440.aux_eq_lem_3421 (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.aux_sym_366 θ) ((0 : M.F).aux_sym_366 θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (aux_sym_6440.dist_eq_lem_94 z 0 θ).le const))))

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_9097 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) : 𝔟.aux_sym_281 g z = 𝔟.matrixDef_241 g z R := by
  rw [𝔟.integral_eq_lem_81 hg (aux_lem_3694 hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.matrixDef_241 g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [matrixDef_223, step]
  rfl

theorem aux_le_lem_8316 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.aux_sym_281 g z ≤ 𝔟.aux_sym_281 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_nhds_lem_103 hg z) (𝔟.tendsto_nhds_lem_103 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.aux_le_lem_9886 h q) q.cast_nonneg

theorem aux_eq_zero_lem_1967 : 𝔟.aux_sym_281 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_nhds_lem_103 hg 0) (by simp [eq_zero_of_matrix_lem_22])

theorem tendsto_nhds_lem_165 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.aux_sym_281 g (z.aux_decl_133 n)) atTop (𝓝 (𝔟.aux_sym_281 g z)) := by
  have lim := (aux_sym_6440.tendsto_nhds_lem_263 z).const_mul √𝔟.aux_sym_332
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.dist_le_lem_35 hg _ _

theorem integral_eq_lem_8 (z : M.F) (n : ℕ) :
    𝔟.aux_sym_281 g (z.aux_decl_133 n) = ∫ θ in (0 : ℝ)..1, 𝔟.aux_sym_281 g ((auxDef_5823 z θ).aux_decl_133 n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.matrixDef_223 g (2 * n) (z.aux_decl_133 n) a - n * 𝔟.aux_sym_332) n
  rw [sub_zero] at flip
  rw [𝔟.integral_eq_lem_81 hg (R := n) (aux_sym_6440.of_nnreal_lem_371 z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.aux_eq_lem_9097 hg (aux_lem_15078 z θ n), matrixDef_241, matrixDef_223, matrixDef_212, aux_sym_640]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [aux_sym_6440.aux_sym_7525, aux_eq_lem_2038, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem integral_eq_lem_66 (z : M.F) : 𝔟.aux_sym_281 g z = ∫ θ in (0 : ℝ)..1, 𝔟.aux_sym_281 g (auxDef_5823 z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_nhds_lem_165 hg z) ?_
  simp only [𝔟.integral_eq_lem_8 hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.aux_sym_332 * (√M.aux_sym_127 + (aux_sym_2804 z + √M.aux_sym_127))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_nhds_lem_165 hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.aux_le_lem_8316 hg (le_of_nnreal_lem_113 (fun a => ?_) _)).aestronglyMeasurable
    rw [aux_eq_lem_2038, aux_eq_lem_2038]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.dist_le_lem_35 hg ((auxDef_5823 z θ).aux_decl_133 n) 0
    rw [𝔟.aux_eq_zero_lem_1967 hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (aux_le_lem_7017 z hθ n) (Real.sqrt_nonneg _))

theorem aux_eq_lem_5816 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.aux_sym_281 g z = aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z := by
  have hz : z.AuxNs381 (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.integral_eq_lem_81 hg hz, aux_sym_6440.integral_le_lem_47, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [matrixDef_223, 𝔟.eq_of_det_lem_16 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.eq_of_det_lem_28 hg,
      ite_eq_right ha.1.not_ge]
    simp [aux_sym_3844.aux_eq_lem_4150]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, aux_sym_7861.val_bot, sub_zero]

end AuxNs4727

theorem AuxStruct209.integral_of_matrix_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) ∧
    aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q) =
      ∫ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) := by
  have mean : (auxDef_6773 z q).aux_sym_181 - (auxDef_6773 (0 : M.F) q).aux_sym_181 = z.aux_sym_181 * q := by
    have := AuxNs4727.eq_of_det_lem_55 hg ⊤ z q
    rw [AuxNs4727.matrixDef_181, AuxNs4727.aux_eq_lem_8431 _ hg, aux_eq_lem_13467, aux_sym_876, aux_sym_876 (auxDef_6773 0 q)] at this
    simpa only [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul] using this
  have e : ∀ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) =
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.aux_sym_3864 g hg q).step a)) (auxDef_6773 z q) - if a ≤ 0 then (auxDef_6773 z q).aux_sym_181 else 0) -
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.aux_sym_3864 g hg q).step a)) (auxDef_6773 0 q) - if a ≤ 0 then (auxDef_6773 (0 : M.F) q).aux_sym_181 else 0) := by
    intro a
    rw [AuxNs4727.matrixDef_181, aux_sym_876, aux_sym_876 (auxDef_6773 0 q), ← mean]
    change _ = aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.step a).aux_sym_3864 g q)) _ - _ - (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.step a).aux_sym_3864 g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(aux_sym_6440.integrable_le_lem_5 _ _).sub (aux_sym_6440.integrable_le_lem_5 _ _), ?_⟩
  rw [integral_sub (aux_sym_6440.integrable_le_lem_5 _ _) (aux_sym_6440.integrable_le_lem_5 _ _), ← aux_sym_6440.integral_lem_11, ← aux_sym_6440.integral_lem_11,
    aux_sym_876, aux_sym_876 (auxDef_6773 0 q)]

theorem AuxStruct209.integral_tendsto_le_of_matrix_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) / q) atTop
      (𝓝 (c.aux_sym_281 g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.aux_sym_281 g z = ∫ a, ((c.step a).aux_sym_281 g z - if a ≤ 0 then z.aux_sym_181 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) / q =
      (c.step a).matrixDef_181 g z q / q - if a ≤ 0 then z.aux_sym_181 else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.aux_sym_127 * aux_sym_2804 z + |z.aux_sym_181|)
    (.of_forall fun q => ((c.integral_of_matrix_lem hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have aux_sym_10973 := (c.step a).dist_le_lem_122 hg z 0 q
      rw [AuxNs4727.eq_zero_of_matrix_lem_22, zero_div, sub_zero] at aux_sym_10973
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (aux_sym_10973.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).aux_le_lem_7068) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = AuxNs4727.const ⊤ :=
        le_antisymm (fun e => le_top.trans (AuxNs4727.aux_eq_lem_15885 e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, AuxNs4727.eq_of_det_lem_55 hg, ite_eq_left h.2.le, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = AuxNs4727.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (AuxNs4727.aux_eq_lem_1469 e).le.trans bot_le
      rw [bot, AuxNs4727.eq_of_det_lem_55 hg, ite_eq_right (by linarith [h.2]), aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, zero_mul, sub_self]
  · refine (((c.step a).tendsto_nhds_lem_103 hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end aux_sym_10033
end aux_sym_4249
