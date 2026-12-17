module
public import Proofs.Measure.MeasurePolyDetEqZero2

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
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(aux_decl_247 x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : aux_sym_8690 Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem dist_eq_lem_104 {L : Type*} [aux_sym_7861 L] (S T : L) : dist (aux_sym_6440.aux_sym_294 S) (aux_sym_6440.aux_sym_294 T) = √(aux_decl_247 S T) := by
  rw [← aux_sym_6440.dist_eq_lem_60, Real.sqrt_sq dist_nonneg]

private theorem continuous_lem_77 : Continuous (aux_sym_8690.aux_sym_281 s z : aux_sym_8690 Λ M → ℝ) :=
  continuous_of_dist_lem (aux_sym_2804 z) fun x y => abs_sub_le_iff.2
    ⟨aux_sym_8690.aux_le_lem_2807 s z x y, AuxStruct315.aux_eq_lem_10867 x y ▸ aux_sym_8690.aux_le_lem_2807 s z y x⟩

private theorem continuous_lem_105 : Continuous (aux_sym_6440.aux_sym_294 : aux_sym_8690 Λ M → AuxNs4528 Λ M) :=
  continuous_of_dist_lem 1 fun x y => by rw [dist_eq_lem_104, one_mul]

private theorem continuous_lem_164 : Continuous fun x : aux_sym_8690 Λ M => aux_sym_6440.aux_sym_294 (x.1 s) :=
  continuous_of_dist_lem 1 fun x y => by
    rw [dist_eq_lem_104, one_mul]
    exact Real.sqrt_le_sqrt ((aux_sym_8690.aux_iff_lem_1894 x y _).1 le_rfl s)

private theorem aux_le_lem_9719 {F G : aux_sym_8690 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : AuxStruct209 M), c.auxDef_782 Λ f = aux_sym_6440.aux_sym_294 x → F x ≤ G x) (x : aux_sym_8690 Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : AuxStruct209 M), c.auxDef_782 Λ f = aux_sym_6440.aux_sym_294 y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := aux_sym_8690.aux_le_lem_6252 (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, auxDef_9313 𝔞 ha, aux_eq_lem_3384 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem aux_le_lem_4484 : aux_sym_6129 (aux_sym_6440.aux_sym_294 x) (AuxNs4528.aux_sym_2745 Λ z) ≤ aux_sym_8690.aux_sym_281 s z x := by
  refine aux_le_lem_9719 (continuous_lem_125.comp (continuous_lem_105.prodMk continuous_const)) (continuous_lem_77 s z) (fun y f c hc => ?_) x
  have := aux_lem_31526 (Λ := Λ) c f s 0 z
  rwa [hc, aux_sym_3680, aux_eq_lem_4703, aux_eq_lem_4703, aux_sym_8690.aux_lem_6402, zero_add, aux_sym_876] at this

theorem aux_le_lem_9146 : aux_sym_8690.aux_sym_281 s z x ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.1 s)) z := by
  refine aux_le_lem_9719 (continuous_lem_77 s z)
    (continuous_lem_125.comp ((continuous_lem_164 s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : AuxNs4528.aux_sym_347 (aux_sym_6440.aux_sym_294 y) s = aux_sym_6440.aux_sym_294 (y.1 s) := aux_sym_6440.aux_eq_lem_1166 _ _ _ y
  have := aux_le_lem_9324 (Λ := Λ) c f s z
  rwa [hc, aux_eq_lem_4703, e, aux_sym_876] at this

theorem dist_le_lem_90 : aux_sym_8690.aux_sym_281 s z x - aux_sym_8690.aux_sym_281 s z' x ≤ dist z z' * aux_sym_2804 (aux_sym_6440.aux_sym_294 x) := by
  refine aux_le_lem_9719 ((continuous_lem_77 s z).sub (continuous_lem_77 s z')) (continuous_const.mul (continuous_lem_105.dist continuous_const))
    (fun y f c hc => ?_) x
  have := dist_le_lem_349 (Λ := Λ) c f s z z'
  rwa [hc, aux_eq_lem_4703, aux_eq_lem_4703] at this
end Density

theorem continuous_lem_194 : Continuous fun z : M.F => aux_sym_8690.aux_sym_281 s z x :=
  (LipschitzWith.of_le_add_mul' (aux_sym_2804 (aux_sym_6440.aux_sym_294 x)) fun z z' => by
    linarith [dist_le_lem_90 s z z' x]).continuous

theorem measurable_lem_62 : Measurable fun a => aux_sym_8690.aux_sym_281 s z (ξ.step a) := by
  have up : Monotone fun x : aux_sym_8690 Λ M => aux_sym_8690.aux_sym_281 s z x - aux_sym_8690.aux_sym_281 s (z ⊓ 0) x := fun y x h => by
    have := aux_sym_8690.aux_le_lem_5452 s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : aux_sym_8690 Λ M => aux_sym_8690.aux_sym_281 s (z ⊓ 0) x := fun y x h => by
    have := aux_sym_8690.aux_le_lem_5452 s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [aux_sym_8690.aux_lem_6402, aux_sym_8690.aux_lem_6402] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem aux_le_lem_9642 {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z) ξ a| ≤ |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z₁) ξ a| + |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := aux_sym_8690.aux_le_lem_5452 s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := aux_sym_8690.aux_le_lem_5452 s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [aux_sym_6440.auxDef_13798, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := aux_sym_8690.aux_le_lem_5452 s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := aux_sym_8690.aux_le_lem_5452 s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [aux_sym_6440.auxDef_13798, ha.not_ge, ↓reduceIte, aux_eq_zero_lem_596] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem integrable_lem_82 : Integrable (aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s z) ξ) := by
  refine aux_sym_6440.integrable_of_measurable_lem_2 (lo := fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) (AuxNs4528.aux_sym_2745 Λ z))
    (hi := fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 ((ξ.aux_sym_347 s).step a)) z) (measurable_lem_62 ξ s z) ?_ ?_
    fun a => ⟨aux_le_lem_4484 s z _, aux_le_lem_9146 s z _⟩
  · simpa only [show (AuxNs4528.aux_sym_2745 Λ z).aux_sym_181 = z.aux_sym_181 from aux_sym_6440.aux_eq_lem_4859 _ _ _ _, aux_eq_lem_6729] using aux_sym_6440.integrable_le_lem_5 ξ (AuxNs4528.aux_sym_2745 Λ z)
  · simpa only [aux_eq_lem_6729] using aux_sym_6440.integrable_le_lem_5 (ξ.aux_sym_347 s) z

theorem tendsto_nhds_lem_165 : Tendsto (fun A : ℝ≥0 => AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ) atTop (𝓝 (AuxNs4528.aux_sym_281 s z ξ)) := by
  have e : ∀ w : M.F, AuxNs4528.aux_sym_281 s w ξ = ∫ a, aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s w) ξ a :=
    fun w => aux_sym_6440.integral_eq_of_integrable_lem_4 (integrable_lem_82 ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s (z ⊓ 0)) ξ a| + |aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (integrable_lem_82 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((integrable_lem_82 ξ s _).abs.add (integrable_lem_82 ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact aux_le_lem_9642 ξ s _ (aux_sym_6440.mem_of_nnreal_lem_10 A z).1 (aux_sym_6440.mem_of_nnreal_lem_10 A z).2 a
  · have c := fun x : aux_sym_8690 Λ M => ((continuous_lem_194 s x).tendsto z).comp (aux_sym_6440.tendsto_nhds_lem_256 z)
    unfold aux_sym_6440.auxDef_13798
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem aux_le_lem_1141 {R : ℝ} (hz : z.AuxNs381 R) (x y : aux_sym_8690 Λ M) (h : y ≤ x) :
    |aux_sym_8690.aux_sym_281 s z x - aux_sym_8690.aux_sym_281 s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (aux_sym_6440.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [aux_sym_6440.aux_sym_7735]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (aux_sym_6440.const R : M.F).step a := fun a => by
    rw [aux_sym_6440.aux_sym_7735]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, aux_sym_8690.aux_sym_281 s (aux_sym_6440.const c : M.F) x - aux_sym_8690.aux_sym_281 s (aux_sym_6440.const c) y = c * (val x - val y) := fun c => by
    simp only [← aux_sym_6440.aux_eq_lem_13215, aux_sym_8690.aux_eq_lem_2751, aux_sym_8690.aux_lem_6402]
    ring
  have h₁ := aux_sym_8690.aux_le_lem_5452 s h lo
  have h₂ := aux_sym_8690.aux_le_lem_5452 s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_of_nnreal_lem (A : ℝ≥0) : Continuous (AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) : AuxNs4528 Λ M → ℝ) := by
  have aux_sym_10973 : ∀ S T : aux_sym_8690 Λ M, aux_sym_8690.aux_sym_281 s (z.aux_decl_133 A) S - aux_sym_8690.aux_sym_281 s (z.aux_decl_133 A) T ≤ A * aux_decl_247 S T :=
    AuxStruct315.aux_le_lem_6940 (aux_le_lem_1141 s _ (aux_sym_6440.of_nnreal_lem_371 z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(aux_sym_127 (aux_sym_8690 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (aux_sym_6440.dist_le_of_integrable_lem A.2 aux_sym_10973 (integrable_lem_82 ξ s _) (integrable_lem_82 η s _))

end AuxNs768
end aux_sym_10033
end aux_sym_4249
