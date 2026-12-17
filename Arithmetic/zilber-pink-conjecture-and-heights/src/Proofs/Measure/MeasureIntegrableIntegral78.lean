module
public import Proofs.Measure.MeasureIntegrableIntegralLe55

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

abbrev auxDef_5823 (z : M.F) (θ : ℝ) : M.F := (z.aux_sym_366 θ).aux_decl_82 1 0 one_pos

theorem aux_eq_lem_2038 (z : M.F) (θ a : ℝ) : (auxDef_5823 z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [auxDef_5823]

theorem aux_lem_15078 (z : M.F) (θ : ℝ) (n : ℕ) : AuxNs2652 ((auxDef_5823 z θ).aux_decl_133 n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [aux_sym_6440.aux_sym_7525, aux_eq_lem_2038, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem le_of_nnreal_lem_113 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.aux_decl_133 A).step a ≤ (z'.aux_decl_133 A).step a := by
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs <;> simp [h a]

theorem aux_le_lem_7017 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    aux_sym_2804 ((auxDef_5823 z θ).aux_decl_133 n) ≤ √M.aux_sym_127 + (aux_sym_2804 z + √M.aux_sym_127) := by
  have h₁ : dist ((auxDef_5823 z θ).aux_decl_133 n) 0 ≤ dist (auxDef_5823 z θ) 0 := by
    have := (aux_sym_6440.of_nnreal_lem_366 (L := M.Sub Unit) n).dist_le_mul (auxDef_5823 z θ) 0
    rwa [(aux_sym_6440.aux_lem_2976.mono (n : ℝ≥0).coe_nonneg).aux_eq_lem_10710, NNReal.coe_one, one_mul] at this
  have h₂ : dist (auxDef_5823 z θ) (z.aux_sym_366 θ) ≤ 1 * √M.aux_sym_127 := (dist_comm _ _).trans_le (aux_sym_6440.dist_le_lem_299 one_pos _)
  have h₃ : dist (z.aux_sym_366 θ) z ≤ θ * √M.aux_sym_127 :=
    aux_sym_6440.dist_le_lem_143 hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.aux_sym_127 + (dist z 0 + √M.aux_sym_127)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.aux_sym_127) hθ.2, dist_triangle (auxDef_5823 z θ) (z.aux_sym_366 θ) 0,
    dist_triangle (z.aux_sym_366 θ) z 0]

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_9097 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) : 𝔟.aux_sym_281 g z = 𝔟.matrixDef_241 g z R := by
  rw [𝔟.integral_eq_lem_81 hg (aux_lem_3694 hz), matrixDef_241, intervalIntegral.integral_congr_ae
    (g := fun _ => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 g (2 * R) ⊓ aux_sym_640 z R) - R * 𝔟.aux_sym_332) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [matrixDef_223, matrixDef_212, aux_sym_640, key]

theorem aux_le_lem_8316 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.aux_sym_281 g z ≤ 𝔟.aux_sym_281 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_nhds_lem_103 hg z) (𝔟.tendsto_nhds_lem_103 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.aux_le_lem_9886 h q) q.cast_nonneg

theorem aux_eq_zero_lem_1967 : 𝔟.aux_sym_281 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_nhds_lem_103 hg 0) (by simp [AuxNs4727.eq_zero_of_matrix_lem_22])

theorem tendsto_nhds_lem_165 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.aux_sym_281 g (z.aux_decl_133 n)) atTop (𝓝 (𝔟.aux_sym_281 g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (aux_sym_6440.tendsto_nhds_lem_263 z).const_mul √𝔟.aux_sym_332))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.dist_le_lem_35 hg _ _

theorem integral_eq_lem_8 (z : M.F) (n : ℕ) :
    𝔟.aux_sym_281 g (z.aux_decl_133 n) = ∫ θ in (0 : ℝ)..1, 𝔟.aux_sym_281 g ((auxDef_5823 z θ).aux_decl_133 n) := by
  have hw : (z.aux_decl_133 n).AuxNs381 ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ aux_sym_6440.of_nnreal_lem_371 z n
  have aux_sym_3836 : (∫ θ in (0 : ℝ)..1, (𝔟.matrixDef_223 g (2 * n) (z.aux_decl_133 n) (n - θ) - n * 𝔟.aux_sym_332)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.matrixDef_223 g (2 * n) (z.aux_decl_133 n) a - n * 𝔟.aux_sym_332) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.matrixDef_223 g (2 * n) (z.aux_decl_133 n) a - n * 𝔟.aux_sym_332) (n : ℝ)
  rw [𝔟.integral_eq_lem_81 hg hw, ← aux_sym_3836]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have h_step_23956 : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.aux_decl_133 n).step (n - θ - (i : ℕ)) = ((auxDef_5823 z θ).aux_decl_133 n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [aux_sym_6440.aux_sym_7525, aux_eq_lem_2038, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.aux_eq_lem_9097 hg (aux_lem_15078 z θ n), matrixDef_241]
  simp only [matrixDef_223, matrixDef_212, aux_sym_640, key]

theorem integral_eq_lem_66 (z : M.F) : 𝔟.aux_sym_281 g z = ∫ θ in (0 : ℝ)..1, 𝔟.aux_sym_281 g (auxDef_5823 z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_nhds_lem_165 hg z)
    ((tendsto_congr fun n => (𝔟.integral_eq_lem_8 hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.aux_sym_332 * (√M.aux_sym_127 + (aux_sym_2804 z + √M.aux_sym_127))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_nhds_lem_165 hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.aux_le_lem_8316 hg (le_of_nnreal_lem_113 (fun a => ?_) n)).aestronglyMeasurable
    rw [aux_eq_lem_2038, aux_eq_lem_2038]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.dist_le_lem_35 hg ((auxDef_5823 z θ).aux_decl_133 n) 0
    rw [𝔟.aux_eq_zero_lem_1967 hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (aux_le_lem_7017 z hθ n) (Real.sqrt_nonneg _))

theorem aux_eq_lem_5816 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.aux_sym_281 g z = aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z := by
  have hz : z.AuxNs381 ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.aux_sym_347 (aux_sym_1536 g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, aux_sym_7861.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.integral_eq_lem_81 hg hz, aux_sym_6440.integral_le_lem_47, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.matrixDef_212 g (1 + 1) _ - _ = _
  rw [𝔟.eq_of_det_lem_16 hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.eq_of_det_lem_28 hg, ite_eq_right (by linarith [ha.1]), aux_sym_3844.aux_eq_lem_4150]
  simp

end AuxNs4727

theorem AuxStruct209.integral_of_matrix_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) ∧
    aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q) =
      ∫ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) := by
  have hm : (auxDef_6773 z q).aux_sym_181 - (auxDef_6773 (0 : M.F) q).aux_sym_181 = z.aux_sym_181 * q := by
    have := AuxNs4727.eq_of_det_lem_55 hg ⊤ z q
    rwa [AuxNs4727.matrixDef_181, AuxNs4727.aux_eq_lem_8431 _ hg, aux_eq_lem_13467, aux_sym_876 _ (aux_sym_6440.aux_sym_294 ⊤), aux_sym_876 _ (aux_sym_6440.aux_sym_294 ⊤), aux_sym_6440.aux_eq_lem_4633,
      aux_sym_6440.aux_eq_lem_4633, aux_sym_6440.aux_eq_lem_4633] at this
  have e : ∀ a, (c.step a).matrixDef_181 g z q - (if a ≤ 0 then z.aux_sym_181 * q else 0) =
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.aux_sym_3864 g hg q).step a)) (auxDef_6773 z q) - if a ≤ 0 then (auxDef_6773 z q).aux_sym_181 else 0) -
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((c.aux_sym_3864 g hg q).step a)) (auxDef_6773 (0 : M.F) q) - if a ≤ 0 then (auxDef_6773 (0 : M.F) q).aux_sym_181 else 0) :=
    fun a => by
      rw [AuxNs4727.matrixDef_181, AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662, aux_sym_876 (auxDef_6773 z q), aux_sym_876 (auxDef_6773 (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := aux_sym_6440.integrable_le_lem_5 (c.aux_sym_3864 g hg q) (auxDef_6773 z q)
  have i₂ := aux_sym_6440.integrable_le_lem_5 (c.aux_sym_3864 g hg q) (auxDef_6773 (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← aux_sym_6440.integral_lem_11, ← aux_sym_6440.integral_lem_11, aux_sym_876 (auxDef_6773 z q),
    aux_sym_876 (auxDef_6773 (0 : M.F) q)]

theorem AuxStruct209.integral_tendsto_le_of_matrix_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixDef_181 g z q - if a ≤ 0 then z.aux_sym_181 * q else 0) / q) atTop
      (𝓝 (c.aux_sym_281 g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = AuxNs4727.const ⊤) ∧
      ∀ a ≥ R, c.step a = AuxNs4727.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_15885]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_1469]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).matrixDef_181 g z q - (if a ≤ 0 then z.aux_sym_181 * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, AuxNs4727.eq_of_det_lem_55 hg, aux_sym_6440.aux_eq_lem_4633, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, AuxNs4727.eq_of_det_lem_55 hg, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have aux_sym_4440 : ∀ (q : ℕ) a, |(c.step a).matrixDef_181 g z q / q| ≤ √M.aux_sym_127 * aux_sym_2804 z := fun q a => by
    have := (c.step a).dist_le_lem_122 hg z 0 q
    rw [AuxNs4727.eq_zero_of_matrix_lem_22, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).aux_le_lem_7068) dist_nonneg)
  have lim : c.aux_sym_281 g z = ∫ a, ((c.step a).aux_sym_281 g z - if a ≤ 0 then z.aux_sym_181 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.aux_sym_127 * aux_sym_2804 z + |z.aux_sym_181|)
    (fun q => ((c.integral_of_matrix_lem hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (aux_sym_4440 q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).tendsto_nhds_lem_103 hg z).sub_const (if a ≤ 0 then z.aux_sym_181 else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end aux_sym_10033
end aux_sym_4249
