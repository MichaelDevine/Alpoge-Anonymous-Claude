module

public import Proofs.Measure.MeasurePolyDetEqZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs768

variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F) (x : aux_sym_8690 Λ M)

section Density
@[reducible] local instance h_step_6974 : MetricSpace (aux_sym_8690 Λ M) := AuxStruct315.distDef_2

private theorem continuous_of_dist_lem {Y : Type*} [PseudoMetricSpace Y] {F : aux_sym_8690 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(aux_decl_247 x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => aux_decl_247 x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem continuous_lem_77 : Continuous (aux_sym_8690.aux_sym_281 s z : aux_sym_8690 Λ M → ℝ) := continuous_of_dist_lem (aux_sym_2804 z) fun x y =>
  abs_sub_le_iff.2 ⟨aux_sym_8690.aux_le_lem_2807 s z x y, aux_eq_lem_10867 x y ▸ aux_sym_8690.aux_le_lem_2807 s z y x⟩

private theorem continuous_lem_105 : Continuous (aux_sym_6440.aux_sym_294 : aux_sym_8690 Λ M → AuxNs4528 Λ M) := continuous_of_dist_lem 1 fun x y => by
  rw [← aux_sym_6440.dist_eq_lem_60, Real.sqrt_sq dist_nonneg, one_mul]

private theorem aux_le_lem_9719 {F G : aux_sym_8690 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : AuxStruct209 M), c.auxDef_782 Λ f = aux_sym_6440.aux_sym_294 x → F x ≤ G x) (x : aux_sym_8690 Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, aux_sym_3679, -⟩ := aux_sym_8690.aux_le_lem_6252 x x (half_pos hε)
  exact ⟨_, h _ f _ (aux_eq_lem_3384 𝔟 fin f), aux_sym_3679.trans_lt (half_lt_self hε)⟩

theorem aux_le_lem_4484 : aux_sym_6129 (aux_sym_6440.aux_sym_294 x) (AuxNs4528.aux_sym_2745 Λ z) ≤ aux_sym_8690.aux_sym_281 s z x := by
  refine aux_le_lem_9719 (continuous_lem_125.comp (continuous_lem_105.prodMk continuous_const)) (continuous_lem_77 s z)
    (fun x f c e => ?_) x
  have := aux_lem_31526 (Λ := Λ) c f s 0 z
  rwa [e, aux_sym_3680, aux_eq_lem_4703, aux_eq_lem_4703, aux_sym_8690.aux_lem_6402, zero_add, aux_sym_876] at this

theorem aux_le_lem_9146 : aux_sym_8690.aux_sym_281 s z x ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.1 s)) z := by
  have fib : ∀ x : aux_sym_8690 Λ M, AuxNs4528.aux_sym_347 (aux_sym_6440.aux_sym_294 x) s = aux_sym_6440.aux_sym_294 (x.1 s) := fun x => aux_sym_6440.aux_eq_lem_1166 ..
  have cont : Continuous fun x : aux_sym_8690 Λ M => AuxNs4528.aux_sym_347 (aux_sym_6440.aux_sym_294 x) s :=
    (aux_sym_6440.aux_lem_22837 (aux_sym_8690.ev s) (aux_sym_8690.aux_sym_4922 s) (aux_sym_8690.aux_eq_lem_975 s)).continuous.comp continuous_lem_105
  rw [← fib]
  refine aux_le_lem_9719 (continuous_lem_77 s z) (continuous_lem_125.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := aux_le_lem_9324 (Λ := Λ) c f s z
  rwa [e, aux_eq_lem_4703, aux_sym_876] at this

theorem dist_le_lem_90 : aux_sym_8690.aux_sym_281 s z x - aux_sym_8690.aux_sym_281 s z' x ≤ dist z z' * aux_sym_2804 (aux_sym_6440.aux_sym_294 x) := by
  refine aux_le_lem_9719 ((continuous_lem_77 s z).sub (continuous_lem_77 s z'))
    ((continuous_lem_105.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := dist_le_lem_349 (Λ := Λ) c f s z z'
  rwa [e, aux_eq_lem_4703, aux_eq_lem_4703] at this
end Density

theorem continuous_lem_194 : Continuous fun z : M.F => aux_sym_8690.aux_sym_281 s z x := by
  refine (LipschitzWith.of_le_add_mul' (aux_sym_2804 (aux_sym_6440.aux_sym_294 x)) fun z z' => ?_).continuous
  linarith [dist_le_lem_90 s z z' x]

theorem measurable_lem_62 : Measurable fun a => aux_sym_8690.aux_sym_281 s z (ξ.step a) := by
  have aux_sym_700 : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => aux_sym_8690.aux_sym_281 s y' (ξ.step a) - aux_sym_8690.aux_sym_281 s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [aux_sym_8690.aux_le_lem_5452 s (ξ.anti hab) h]
  simpa [aux_sym_8690.aux_lem_6402] using (aux_sym_700 (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (aux_sym_700 (le_sup_left : z ≤ z ⊔ 0))

theorem integrable_lem_82 : Integrable (aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z) ξ) := by
  refine aux_sym_6440.integrable_of_measurable_lem_2 (measurable_lem_62 ξ s z) ?_ ?_
    fun a => ⟨aux_le_lem_4484 s z _, aux_le_lem_9146 s z _⟩
  · simpa only [aux_eq_lem_6729, AuxNs4528.aux_sym_2745, aux_sym_6440.aux_eq_lem_4859] using aux_sym_6440.integrable_le_lem_5 ξ (AuxNs4528.aux_sym_2745 Λ z)
  · simpa only [aux_eq_lem_6729] using! aux_sym_6440.integrable_le_lem_5 (ξ.aux_sym_347 s) z

private theorem aux_le_lem_9642 {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z) ξ a| ≤ |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z₁) ξ a| + |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z₂) ξ a| := by
  simp only [aux_sym_6440.auxDef_13798]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [aux_sym_8690.aux_le_lem_5452 s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [aux_sym_8690.aux_le_lem_5452 s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [aux_eq_zero_lem_596] using aux_sym_8690.aux_le_lem_5452 s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [aux_eq_zero_lem_596] using aux_sym_8690.aux_le_lem_5452 s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_nhds_lem_165 : Tendsto (fun A : ℝ≥0 => AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ) atTop (𝓝 (AuxNs4528.aux_sym_281 s z ξ)) := by
  simp only [AuxNs4528.aux_sym_281, aux_sym_6440.integral_eq_of_integrable_lem_4 (integrable_lem_82 ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrable_lem_82 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => aux_le_lem_9642 ξ s (z.mem_of_nnreal_lem_10 A).1 (z.mem_of_nnreal_lem_10 A).2 a)
    ((integrable_lem_82 ξ s _).abs.add (integrable_lem_82 ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : aux_sym_8690 Λ M, Tendsto (fun A : ℝ≥0 => aux_sym_8690.aux_sym_281 s (z.aux_decl_133 A) x) atTop (𝓝 (aux_sym_8690.aux_sym_281 s z x)) := fun x =>
    ((continuous_lem_194 s x).tendsto z).comp z.tendsto_nhds_lem_256
  simp only [aux_sym_6440.auxDef_13798]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem aux_le_lem_1141 {R : ℝ} (hz : z.AuxNs381 R) (x y : aux_sym_8690 Λ M) (h : y ≤ x) :
    |aux_sym_8690.aux_sym_281 s z x - aux_sym_8690.aux_sym_281 s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : aux_sym_8690 Λ M), aux_sym_8690.aux_sym_281 s (aux_sym_6440.const c : M.F) x = c * val x := fun c x => by
    rw [← aux_sym_6440.aux_eq_lem_13215, aux_sym_8690.aux_eq_lem_2751, aux_sym_8690.aux_lem_6402, zero_add]
  have low := aux_sym_8690.aux_le_lem_5452 s h (z := aux_sym_6440.const (-R)) (z' := z) fun a => by
    rw [aux_sym_6440.aux_sym_7735]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := aux_sym_8690.aux_le_lem_5452 s h (z := z) (z' := aux_sym_6440.const R) fun a => by
    rw [aux_sym_6440.aux_sym_7735]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuous_of_nnreal_lem (A : ℝ≥0) : Continuous (AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) : AuxNs4528 Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(aux_sym_127 (aux_sym_8690 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (aux_sym_6440.dist_le_of_integrable_lem A.coe_nonneg
    (aux_le_lem_6940 (aux_le_lem_1141 s _ (z.of_nnreal_lem_371 A))) (integrable_lem_82 ξ s _) (integrable_lem_82 η s _))

end AuxNs768
end aux_sym_10033
end aux_sym_4249
