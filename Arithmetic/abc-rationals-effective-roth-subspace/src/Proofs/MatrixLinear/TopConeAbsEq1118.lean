module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.MatrixLinear.TopMultiplicativeSpectrumPoint

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]
theorem abs_eq_lem_1118 {x y : X} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ tensorLiouvilleDef_126 x y) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [abs_le_lem_16]
  linarith
variable [CoreArithmeticNs176 X]
theorem matrix_linear_le_lem_970 (x y : X) : tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  rw [tensorLiouvilleDef_126, convex_measure_le_lem_3988, convex_measure_le_lem_3588]; ring
theorem matrix_linear_eq_lem_12270 {x y z : X} (hx : tensorLiouvilleDef_126 x (y ⊞₂ z) ≤ tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x z) (hy : tensorLiouvilleDef_126 y (x ⊞₂ z) ≤ tensorLiouvilleDef_126 y x + tensorLiouvilleDef_126 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y + tensorLiouvilleDef_126 w z ≤ tensorLiouvilleDef_126 (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [convex_measure_le_lem_3684 w x (y ⊞₂ z), convex_measure_le_lem_3684 w y z, convex_measure_eq_lem_500 w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [convex_measure_eq_zero_lem_266] at h₁ h₂ h₃
  have h₄ := convex_measure_le_lem_3684 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := convex_measure_le_lem_3684 (x ⊞₂ (y ⊞₂ z)) x z
  refine abs_eq_lem_1118 ?_ ?_ <;> rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988] <;> linarith [convex_measure_eq_lem_500 y x, convex_measure_eq_lem_500 z x, convex_measure_eq_lem_500 z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (Q : MatrixLinearNs2836 a)

def cont_measurable_norm_eq_lem : ℝ := norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2
theorem matrix_linear_eq_lem_3124 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (Q.F d) ^ 2 = cont_measurable_norm_eq_lem Q := by
  obtain ⟨g, hg, -⟩ := matrix_linear_eventually_of_zmod_lem (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402, cont_measurable_norm_eq_lem]
theorem matrix_linear_le_lem_1130 {u v : ArtinGaloisStruct14 p} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (Q.F u) (Q.F v) := by
  by_cases h : u ∈ poly_eq_lem_2 v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.convex_measure_eq_lem_2454 r v (left_ne_zero_of_smul hu), convex_measure_eq_zero_lem_266]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := core_arithmetic_le_lem_1182 core_arithmetic_eq_lem_15176 h
    rw [← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520, Q.prop_fld_870]
theorem flat {u v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu : u ∉ poly_eq_lem_2 v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := core_arithmetic_le_lem_1182 core_arithmetic_eq_lem_15176 hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
  rw [← map_add, ← Q.prop_fld_178 g _ ne, ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370,
    ← convex_measure_eq_lem_1150, ← convex_measure_eq_lem_1150, Q.convex_measure_eq_of_lin_indep_zmod_lem_2]

inductive SchemesCurvesNs758 : IsMultiplicativeSpectrumPoint p → M.F → Prop
  | bot : SchemesCurvesNs758 ⊥ 0
  | step {B x d} : SchemesCurvesNs758 B x → d ∉ B → SchemesCurvesNs758 (poly_eq_lem_2 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : IsMultiplicativeSpectrumPoint p} {x y ξ : M.F} {d : ArtinGaloisStruct14 p}
theorem zmod_exists_lem_38 (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem submodule_card_exists_of_mvpoly_poly_lem (Q : MatrixLinearNs2836 a) (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : ∃ x, SchemesCurvesNs758 Q B x :=
  matrix_linear_prop_of_zmod_lem_4 (P := fun B => ∃ x, SchemesCurvesNs758 Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace SchemesCurvesNs758
theorem fin (h : SchemesCurvesNs758 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : SchemesCurvesNs758 Q B x) (g : MatrixLinearNs2728 p) : SchemesCurvesNs758 Q (B.map g.1.toLinearMap) (a.convexMeasureDef_370 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_734]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150]
    change SchemesCurvesNs758 Q _ (a.convexMeasureDef_370 g _ ⊞₂ a.convexMeasureDef_370 g _)
    rw [Q.prop_fld_178 g _ (zmod_exists_lem_38 hd)]
    exact ih.step (by simpa using hd)
theorem finrank_abs_zmod_ne_zero_lem (h : SchemesCurvesNs758 Q B x) {g : MatrixLinearNs2728 p} (hg : ∀ v ∈ B, g.1 v = v) : a.convexMeasureDef_370 g x = x := by
  induction h with
  | bot => exact convex_measure_eq_zero_lem_734 _ _
  | step _ hd ih =>
    rw [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150]
    change a.convexMeasureDef_370 g _ ⊞₂ a.convexMeasureDef_370 g _ = _
    rw [Q.prop_fld_178 g _ (zmod_exists_lem_38 hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v core_arithmetic_eq_lem_15176 => hg v (mem_sup_right core_arithmetic_eq_lem_15176)]
theorem finrank_zmod_le_lem_2 (h : SchemesCurvesNs758 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ tensorLiouvilleDef_126 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ tensorLiouvilleDef_126 ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_zmod_eq_lem_4 hd]
    linarith [convex_measure_le_lem_3684 ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (zmod_exists_lem_38 hd)]
theorem matrix_linear_eq_zero_lem_1374 (h : SchemesCurvesNs758 Q B x) (hd : d ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (Q.F d) x := by
  simpa using h.finrank_zmod_le_lem_2 fun u _ hu => matrix_linear_le_lem_1130 Q hd hu

variable (hQ : Q.CoreArithmeticNs2236)
include hQ
theorem matrix_linear_eq_zero_lem_1342 (h : SchemesCurvesNs758 Q B x) (hd : d ∉ B) : tensorLiouvilleDef_126 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.matrix_linear_eq_zero_lem_1374 (zmod_exists_lem_38 hd))
  obtain ⟨g, rfl, log_eventually_lem_8⟩ := matrix_linear_eventually_of_zmod_lem hd
  have := hQ _ (log_eventually_lem_8.mono fun n hn => (h.map g⁻¹).finrank_abs_zmod_ne_zero_lem hn)
  rwa [← convex_measure_eq_lem_2520 (a.hom g) (a.matrixLinearDef_900 g Unit), ← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502,
    Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0)] at this
theorem finrank_abs_zmod_eq_lem (h : SchemesCurvesNs758 Q B x) : norm_integral_eq_of_measurable_lem x ^ 2 = cont_measurable_norm_eq_lem Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [convex_measure_le_lem_3988, finrank_zmod_eq_lem_4 hd, ih, h.matrix_linear_eq_zero_lem_1342 hQ hd, matrix_linear_eq_lem_3124 Q (zmod_exists_lem_38 hd)]
    ring
theorem swap {u v : ArtinGaloisStruct14 p} (h : SchemesCurvesNs758 Q C x) (hu : u ∉ C) (core_arithmetic_eq_lem_15176 : v ∉ poly_eq_lem_2 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => core_arithmetic_eq_lem_15176 (mem_sup_right h)
  have u0 := zmod_exists_lem_38 hu
  have v0 := zmod_exists_lem_38 core_arithmetic_eq_lem_15176
  refine matrix_linear_eq_lem_12270 ?_ ?_
  · rw [(h.step hu).matrix_linear_eq_zero_lem_1342 hQ core_arithmetic_eq_lem_15176]
    exact add_nonneg (matrix_linear_le_lem_1130 Q v0 u0) (h.matrix_linear_eq_zero_lem_1374 v0)
  · rw [(h.step hv').matrix_linear_eq_zero_lem_1342 hQ (matrix_linear_eq_lem_13008 hu core_arithmetic_eq_lem_15176)]
    exact add_nonneg (matrix_linear_le_lem_1130 Q u0 v0) (h.matrix_linear_eq_zero_lem_1374 u0)
private theorem matrix_linear_eq_lem_13164 (h : SchemesCurvesNs758 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 x (Q.F u)) (h' : SchemesCurvesNs758 Q B y) :
    x = y := abs_eq_lem_1118 (h.finrank_abs_zmod_eq_lem hQ ▸ h'.finrank_zmod_le_lem_2 lines) (h'.finrank_abs_zmod_eq_lem hQ ▸ h'.finrank_zmod_le_lem_2 lines)
theorem finrank_abs_zmod_ne_zero_lem_2 (h : SchemesCurvesNs758 Q B x) : ∀ d ∈ B, d ≠ 0 → cont_measurable_norm_eq_lem Q ≤ tensorLiouvilleDef_126 x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, core_arithmetic_eq_lem_15176⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_zmod_eq_lem_4 core_arithmetic_eq_lem_15176).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := zmod_exists_lem_38 core_arithmetic_eq_lem_15176
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [convex_measure_eq_lem_500]
  obtain rfl | abelianHeightsDef_526 := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [convex_measure_le_lem_3684 (Q.F u) (Q.F v) x, matrix_linear_le_lem_1130 Q d0 v0, lines u hu d0, convex_measure_eq_lem_500 x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.convex_measure_eq_lem_2454 r v abelianHeightsDef_526, matrix_linear_le_lem_970, matrix_linear_eq_lem_3124 Q v0, h.matrix_linear_eq_zero_lem_1342 hQ core_arithmetic_eq_lem_15176, add_zero]
  by_cases hB : B ≤ poly_eq_lem_2 u
  · obtain rfl : B = poly_eq_lem_2 u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.matrix_linear_eq_lem_13164 hQ lines (SchemesCurvesNs758.bot.step (by simpa using u0)), convex_measure_eq_lem_2852, ← Q.convex_measure_eq_lem_2454 r v abelianHeightsDef_526,
      ← flat Q u0 (by simpa [smul_mem_iff _ abelianHeightsDef_526] using core_arithmetic_eq_lem_15176), matrix_linear_le_lem_970, matrix_linear_eq_lem_3124 Q d0]
    exact le_add_of_nonneg_right (matrix_linear_le_lem_1130 Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, h_val_hyp_230, h_step_hyp_20180⟩ := sum_exists_lem_64 hwu
    have split := matrix_linear_eq_lem_4916 hw (h_val_hyp_230 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := submodule_card_exists_of_mvpoly_poly_lem Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [h_val_hyp_230] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => core_arithmetic_eq_lem_15176 h.1
    have dim' : finrank (ZMod p) ↥(poly_eq_lem_2 v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(poly_eq_lem_2 v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_zmod_eq_lem_4 hv', finrank_zmod_eq_lem_8 hw (h_val_hyp_230 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, h_step_hyp_20180 u (mem_span_singleton_self u)⟩)) d0
    rw [h.matrix_linear_eq_lem_13164 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ core_arithmetic_eq_lem_15176)]
    linarith [convex_measure_le_lem_3684 (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), matrix_linear_le_lem_1130 Q d0 (zmod_exists_lem_38 hw'),
      convex_measure_eq_lem_500 (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem convex_measure_mem_lem_14 (h : SchemesCurvesNs758 Q B x) (h' : SchemesCurvesNs758 Q B y) : x = y := h.matrix_linear_eq_lem_13164 hQ (h.finrank_abs_zmod_ne_zero_lem_2 hQ) h'
end SchemesCurvesNs758

end PlacedTensorLiouville.MatrixLinearNs370.Top
