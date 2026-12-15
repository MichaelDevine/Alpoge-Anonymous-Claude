module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.MatrixLinear.TopMultiplicativeSpectrumPointPart2

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]
theorem abs_eq_lem_1118 {x y : X} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ tensorLiouvilleDef_126 x y) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [CoreArithmeticNs3666.abs_le_lem_16 x y, dist_nonneg (x := x) (y := y)])

variable [CoreArithmeticNs176 X]
theorem matrix_linear_le_lem_970 (x y : X) : tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  have h := CoreArithmeticNs3666.abs_le_lem_16 x (x ⊞₂ y)
  rw [CoreArithmeticNs3666.convex_measure_le_lem_3588, CoreArithmeticNs3666.convex_measure_le_lem_3988] at h
  linarith

theorem matrix_linear_eq_lem_12270 {x y z : X} (hx : tensorLiouvilleDef_126 x (y ⊞₂ z) ≤ tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x z)
    (hy : tensorLiouvilleDef_126 y (x ⊞₂ z) ≤ tensorLiouvilleDef_126 y x + tensorLiouvilleDef_126 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine abs_eq_lem_1118 ?_ ?_ <;> linarith [convex_measure_le_lem_3684 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), convex_measure_le_lem_3684 x y z,
    convex_measure_le_lem_3684 (x ⊞₂ (y ⊞₂ z)) x z, matrix_linear_le_lem_970 x (y ⊞₂ z), convex_measure_le_lem_3684 y x (y ⊞₂ z), matrix_linear_le_lem_970 y z,
    convex_measure_le_lem_3684 z x (y ⊞₂ z), convex_measure_le_lem_3684 z y z, convex_measure_eq_zero_lem_266 z, convex_measure_le_lem_3988 x (y ⊞₂ z), convex_measure_le_lem_3988 y z,
    convex_measure_le_lem_3988 y (x ⊞₂ z), convex_measure_le_lem_3988 x z,
    convex_measure_eq_lem_500 x y, convex_measure_eq_lem_500 x z, convex_measure_eq_lem_500 y z, convex_measure_eq_lem_500 (x ⊞₂ (y ⊞₂ z)) x, convex_measure_eq_lem_500 (x ⊞₂ (y ⊞₂ z)) y,
    convex_measure_eq_lem_500 (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  (Q : MatrixLinearNs2836 a)

def cont_measurable_norm_eq_lem : ℝ := norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2

private theorem core_arithmetic_eq_lem_24402 (g : MatrixLinearNs2728 p) (z w : M.F) : a.convexMeasureDef_370 g (z ⊞₂ w) = a.convexMeasureDef_370 g z ⊞₂ a.convexMeasureDef_370 g w :=
  convex_measure_eq_lem_1150 _ _ z w


theorem matrix_linear_eq_lem_3124 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (Q.F d) ^ 2 = cont_measurable_norm_eq_lem Q := by
  obtain ⟨g, hg, -⟩ := matrix_linear_eventually_of_zmod_lem (B := ⊥) (d := d) (by simpa using hd)
  rw [cont_measurable_norm_eq_lem, ← hg, ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0)]
  exact congrArg (· ^ 2) (convex_measure_eq_lem_3402 _ _ _)

theorem matrix_linear_le_lem_1130 {u v : ArtinGaloisStruct14 p} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ poly_eq_lem_2 u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.convex_measure_eq_lem_2454 c u fun hc => core_arithmetic_eq_lem_15176 (by simp [hc]), CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
    positivity
  obtain ⟨g, h0, h1⟩ := core_arithmetic_le_lem_1182 hu huv
  rw [← h0, ← h1, ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_500]
  exact ((convex_measure_eq_lem_2520 _ _ _ _).trans Q.prop_fld_870).ge

theorem flat {u v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu : u ∉ poly_eq_lem_2 v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := core_arithmetic_le_lem_1182 core_arithmetic_eq_lem_15176 hu
  have := congrArg (a.convexMeasureDef_370 g) Q.convex_measure_eq_of_lin_indep_zmod_lem_2
  rwa [core_arithmetic_eq_lem_24402, core_arithmetic_eq_lem_24402, Q.prop_fld_178 g _ fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h,
    Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0),
    map_add, h0, h1] at this

inductive SchemesCurvesNs758 : IsMultiplicativeSpectrumPoint p → M.F → Prop
  | bot : SchemesCurvesNs758 ⊥ 0
  | step {B x d} : SchemesCurvesNs758 B x → d ∉ B → SchemesCurvesNs758 (poly_eq_lem_2 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : IsMultiplicativeSpectrumPoint p} {x y ξ : M.F} {d : ArtinGaloisStruct14 p}
theorem zmod_exists_lem_38 (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem submodule_card_exists_of_mvpoly_poly_lem (Q : MatrixLinearNs2836 a) (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : ∃ x, SchemesCurvesNs758 Q B x :=
  matrix_linear_prop_of_zmod_lem_4 (P := fun D => ∃ x, SchemesCurvesNs758 Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace SchemesCurvesNs758
theorem fin (h : SchemesCurvesNs758 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : SchemesCurvesNs758 Q B x) (g : MatrixLinearNs2728 p) : SchemesCurvesNs758 Q (B.map g.1.toLinearMap) (a.convexMeasureDef_370 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.convexMeasureDef_370 g 0 = 0 from convex_measure_eq_zero_lem_734 _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, core_arithmetic_eq_lem_24402,
      Q.prop_fld_178 g d (zmod_exists_lem_38 hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, h_deriv_hyp_20⟩ := mem_map.1 hm; rwa [← g.1.injective h_deriv_hyp_20])

theorem finrank_abs_zmod_ne_zero_lem (h : SchemesCurvesNs758 Q B x) {g : MatrixLinearNs2728 p} (hg : ∀ v ∈ B, g.1 v = v) : a.convexMeasureDef_370 g x = x := by
  induction h with
  | bot => exact convex_measure_eq_zero_lem_734 _ _
  | @step B x d h hd ih =>
    rw [core_arithmetic_eq_lem_24402, Q.prop_fld_178 g d (zmod_exists_lem_38 hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem finrank_zmod_le_lem_2 (h : SchemesCurvesNs758 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ tensorLiouvilleDef_126 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ tensorLiouvilleDef_126 ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_zmod_eq_lem_4 hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (zmod_exists_lem_38 hd),
      ih fun w hw => ht w (mem_sup_right hw), convex_measure_le_lem_3684 ξ (Q.F d) x]

theorem matrix_linear_eq_zero_lem_1374 (h : SchemesCurvesNs758 Q B x) (hd : d ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (Q.F d) x := by
  simpa using h.finrank_zmod_le_lem_2 fun w _ hw => matrix_linear_le_lem_1130 Q hd hw

variable (hQ : Q.CoreArithmeticNs2236)
include hQ
theorem matrix_linear_eq_zero_lem_1342 (h : SchemesCurvesNs758 Q B x) (hd : d ∉ B) : tensorLiouvilleDef_126 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.matrix_linear_eq_zero_lem_1374 (zmod_exists_lem_38 hd))
  obtain ⟨g, hg, h_norm_le_hyp_172⟩ := matrix_linear_eventually_of_zmod_lem hd
  rw [← hg, ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← ConvexMeasureNs1594.convex_measure_eq_lem_2502 (a := a) (x := x), ← mul_inv_cancel g,
    ConvexMeasureNs1594.convex_measure_eq_lem_3448]
  exact (convex_measure_eq_lem_2520 _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [h_norm_le_hyp_172] with n hn using (h.map g⁻¹).finrank_abs_zmod_ne_zero_lem hn

theorem finrank_abs_zmod_eq_lem (h : SchemesCurvesNs758 Q B x) : norm_integral_eq_of_measurable_lem x ^ 2 = cont_measurable_norm_eq_lem Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [convex_measure_le_lem_3988, ih, matrix_linear_eq_lem_3124 Q (zmod_exists_lem_38 hd), h.matrix_linear_eq_zero_lem_1342 hQ hd, finrank_zmod_eq_lem_4 hd]
    ring

theorem swap {u v : ArtinGaloisStruct14 p} (h : SchemesCurvesNs758 Q C x) (hu : u ∉ C) (core_arithmetic_eq_lem_15176 : v ∉ poly_eq_lem_2 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := zmod_exists_lem_38 hu
  have abs_sum_le_lem_246 := zmod_exists_lem_38 core_arithmetic_eq_lem_15176
  apply matrix_linear_eq_lem_12270
  · rw [(h.step hu).matrix_linear_eq_zero_lem_1342 hQ core_arithmetic_eq_lem_15176]
    linarith [matrix_linear_le_lem_1130 Q abs_sum_le_lem_246 hu0, h.matrix_linear_eq_zero_lem_1374 abs_sum_le_lem_246]
  · rw [(h.step fun h_step_hyp_25646 => core_arithmetic_eq_lem_15176 (mem_sup_right h_step_hyp_25646)).matrix_linear_eq_zero_lem_1342 hQ (matrix_linear_eq_lem_13008 hu core_arithmetic_eq_lem_15176)]
    linarith [matrix_linear_le_lem_1130 Q hu0 abs_sum_le_lem_246, h.matrix_linear_eq_zero_lem_1374 hu0]

private theorem matrix_linear_eq_lem_13164 (h : SchemesCurvesNs758 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 x (Q.F u))
    (h' : SchemesCurvesNs758 Q B y) :
    x = y := by
  have := h'.finrank_zmod_le_lem_2 lines
  exact abs_eq_lem_1118 (by rwa [h.finrank_abs_zmod_eq_lem hQ]) (by rwa [h'.finrank_abs_zmod_eq_lem hQ])

theorem finrank_abs_zmod_ne_zero_lem_2 (h : SchemesCurvesNs758 Q B x) : ∀ d ∈ B, d ≠ 0 → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, SchemesCurvesNs758 Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h core_arithmetic_eq_lem_15176 =>
  have := h.fin
  have abs_sum_le_lem_246 := zmod_exists_lem_38 core_arithmetic_eq_lem_15176
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_zmod_eq_lem_4 core_arithmetic_eq_lem_15176]
    linarith
  have core_arithmetic_le_lem_2380 : ∀ u Y, u ≠ 0 → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 Y (Q.F w) → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [convex_measure_eq_lem_500] at hY ⊢
    linarith [convex_measure_le_lem_3684 (Q.F w) (Q.F u) Y, matrix_linear_le_lem_1130 Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact core_arithmetic_le_lem_2380 v x abs_sum_le_lem_246 (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases matrix_linear_exists_lem_1318 : t = 0
  · rw [matrix_linear_exists_lem_1318, add_zero, Q.convex_measure_eq_lem_2454 r v hr, convex_measure_eq_lem_500, matrix_linear_le_lem_970, matrix_linear_eq_lem_3124 Q abs_sum_le_lem_246]
    linarith [h.matrix_linear_eq_zero_lem_1374 abs_sum_le_lem_246]
  by_cases hle : B ≤ poly_eq_lem_2 t
  · have hB : B = poly_eq_lem_2 t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := matrix_linear_eq_lem_13164 hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [convex_measure_eq_lem_2852] using SchemesCurvesNs758.bot.step (Q := Q) (d := t) (by simpa using matrix_linear_exists_lem_1318))
    rw [hx, ← Q.convex_measure_eq_lem_2454 r v hr,
      ← flat Q matrix_linear_exists_lem_1318 fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      convex_measure_eq_lem_500, matrix_linear_le_lem_970, matrix_linear_eq_lem_3124 Q hw0]
    linarith [matrix_linear_le_lem_1130 Q hw0 matrix_linear_exists_lem_1318]
  obtain ⟨w', h_step_hyp_23494, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := sum_exists_lem_64 hwt
  have h_ne_zero_hyp_34 : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := matrix_linear_eq_lem_4916 h_step_hyp_23494 h_ne_zero_hyp_34
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have h_mem_hyp_2902 : w' ∉ D := fun hm => h_ne_zero_hyp_34 (mem_inf.1 hm).2
  have h_ideal_eq_hyp_44 : v ∉ D := fun hm => core_arithmetic_eq_lem_15176 (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := submodule_card_exists_of_mvpoly_poly_lem Q D
  rw [matrix_linear_eq_lem_13164 hQ h (ih _ hlt h rfl) (hsup ▸ hz.step h_mem_hyp_2902), hz.swap hQ h_mem_hyp_2902 (by rwa [hsup])]
  refine core_arithmetic_le_lem_2380 w' _ (zmod_exists_lem_38 h_mem_hyp_2902) (ih _ ?_ (hz.step h_ideal_eq_hyp_44) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_zmod_eq_lem_4 h_ideal_eq_hyp_44, ← finrank_zmod_eq_lem_8 h_step_hyp_23494 h_ne_zero_hyp_34]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem convex_measure_mem_lem_14 (h : SchemesCurvesNs758 Q B x) (h' : SchemesCurvesNs758 Q B y) : x = y :=
  matrix_linear_eq_lem_13164 hQ h (h.finrank_abs_zmod_ne_zero_lem_2 hQ) h'

end SchemesCurvesNs758

end PlacedTensorLiouville.MatrixLinearNs370.Top
