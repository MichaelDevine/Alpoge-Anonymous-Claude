module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMemPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace MatrixLinearNs1896
theorem convex_measure_le_lem_3814 (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ const ⊤ := convex_measure_iff_lem.2 fun e => by rw [convex_measure_eq_lem_7372]; exact le_top
theorem mono_eventually_lem_6 (𝔟 : MatrixLinearNs1896 M) : const ⊥ ≤ 𝔟 := convex_measure_iff_lem.2 fun e => by rw [convex_measure_eq_lem_694]; exact bot_le
theorem convex_measure_le_lem_1974 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) : 𝔟.convex_measure_prop_lem_8 h_step_hyp_22880 ≤ 𝔟 := convex_measure_iff_lem.2 fun _ => inf_le_left
theorem convex_measure_le_lem_118 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) : 𝔟.convex_measure_prop_lem_8 h_step_hyp_22880 ≤ h_step_hyp_22880 := convex_measure_iff_lem.2 fun _ => inf_le_right
theorem convex_measure_le_lem_56 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) : 𝔟.convex_measure_prop_lem_8 h_step_hyp_22880 = 𝔟 :=
  le_antisymm (convex_measure_le_lem_1974 _ _) (convex_measure_iff_lem.2 fun e => le_inf le_rfl (convex_measure_iff_lem.1 h e))
theorem convex_measure_eq_zero_lem_6 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : h_step_hyp_22880 ≤ 𝔟) : 𝔟.convex_measure_prop_lem_8 h_step_hyp_22880 = h_step_hyp_22880 :=
  le_antisymm (convex_measure_le_lem_118 _ _) (convex_measure_iff_lem.2 fun e => le_inf (convex_measure_iff_lem.1 h e) le_rfl)
theorem convex_measure_eq_zero_lem_132 : (const (⊥ : M.Sub Unit)).artinGaloisDef_56 = 0 := by rw [convex_measure_eq_zero_lem_842, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
end MatrixLinearNs1896

namespace CoreArithmeticNs2430
variable (c c' : CoreArithmeticNs2430 M)

def matrix_linear_prop_of_mvpoly_poly_lem_16 (χ : MatrixLinearNs1896 M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (MatrixLinearNs1896.const ⊤) else 0)

private theorem coreArithmeticDef_324 :
    (∃ a₀, ∀ a ≤ a₀, c.step a = MatrixLinearNs1896.const ⊤) ∧ ∃ a₁, ∀ a ≥ a₁, c.step a = MatrixLinearNs1896.const ⊥ := by
  obtain ⟨⟨a₀, h⟩, a₁, h'⟩ := And.intro c.low c.high
  exact ⟨⟨a₀, fun a ha => le_antisymm (MatrixLinearNs1896.convex_measure_le_lem_3814 _) (h ▸ c.anti ha)⟩,
    a₁, fun a ha => le_antisymm (h' ▸ c.anti ha) (MatrixLinearNs1896.mono_eventually_lem_6 _)⟩

theorem integrable_le_lem_6 {χ : MatrixLinearNs1896 M → ℝ} (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (MatrixLinearNs1896.const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := c.coreArithmeticDef_324
  exact integrable_le_lem c.anti c.fin hlo hhi χ h₀

theorem convex_measure_eq_lem_2184 {χ χ' : MatrixLinearNs1896 M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ = c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  have ht : χ (MatrixLinearNs1896.const ⊤) = χ' (MatrixLinearNs1896.const ⊤) := by rw [← h₀]; exact h a₀
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, h, ht]

theorem schemes_curves_eq_zero_of_submodule_lem {χ : MatrixLinearNs1896 M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ = 0 := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, h]

theorem convex_measure_le_lem_2158 {χ χ' : MatrixLinearNs1896 M → ℝ} (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) (h₀' : χ' (MatrixLinearNs1896.const ⊥) = 0)
    (top : χ (MatrixLinearNs1896.const ⊤) = χ' (MatrixLinearNs1896.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ ≤ c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ' :=
  integral_mono (c.integrable_le_lem_6 h₀) (c.integrable_le_lem_6 h₀') fun a => by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem sum_eq_zero_lem_56 (r : ℝ) (χ : MatrixLinearNs1896 M → ℝ) : r * c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ = c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => r * χ 𝔟 := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem measurable_abs_sum_le_lem_2 {ι : Type*} (s : Finset ι) {χ : ι → MatrixLinearNs1896 M → ℝ}
    (h₀ : ∀ i, χ i (MatrixLinearNs1896.const ⊥) = 0) : c.matrix_linear_prop_of_mvpoly_poly_lem_16 (fun 𝔟 => ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.matrix_linear_prop_of_mvpoly_poly_lem_16 (χ i) := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16]
  rw [← integral_finsetSum s fun i _ => c.integrable_le_lem_6 (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
theorem sum_mem_lem_1958 {χ : MatrixLinearNs1896 M → ℝ} (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) :
    c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ = ∑ S ∈ c.fin.toFinset, χ S * c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 => χ S * if 𝔟 = S then (1 : ℝ) else 0) S (MatrixLinearNs1896.const ⊥) = 0 := fun S => by
    by_cases hS : MatrixLinearNs1896.const ⊥ = S
    · simp [← hS, h₀]
    · simp [hS]
  simp only [c.sum_eq_zero_lem_56]
  rw [← c.measurable_abs_sum_le_lem_2 _ z]
  exact c.convex_measure_eq_lem_2184 fun a => by simp [mul_ite, Finset.sum_ite_eq]

theorem tendsto_eq_lem_542 {ι : Type*} {l : Filter ι} {χ : ι → MatrixLinearNs1896 M → ℝ} {χ₀ : MatrixLinearNs1896 M → ℝ}
    (h₀ : ∀ i, χ i (MatrixLinearNs1896.const ⊥) = 0) (h₀' : χ₀ (MatrixLinearNs1896.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.matrix_linear_prop_of_mvpoly_poly_lem_16 (χ i)) l (𝓝 (c.matrix_linear_prop_of_mvpoly_poly_lem_16 χ₀)) := by
  rw [c.sum_mem_lem_1958 h₀']
  refine (tendsto_finsetSum _ fun S hS => ?_).congr fun i => (c.sum_mem_lem_1958 (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

theorem convex_measure_eq_of_matrix_lem_148 {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (MatrixLinearNs1896.const ⊤).convex_measure_le_lem_46 g z = z.integrable_integral_eq_of_tendsto_lem) :
    c.convex_measure_le_lem_46 g z = c.matrix_linear_prop_of_mvpoly_poly_lem_16 (·.convex_measure_le_lem_46 g z) := by
  rw [show c.convex_measure_le_lem_46 g z = ∫ a, ((c.step a).convex_measure_le_lem_46 g z - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) from rfl]
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, top]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 ha) with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

def convexMeasureDef_688 : ℝ := c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => c'.matrix_linear_prop_of_mvpoly_poly_lem_16 fun h_step_hyp_22880 => (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56
end CoreArithmeticNs2430

structure ConvexMeasureNs730 {L : Type*} [CoreArithmeticExtendNs4 L] (f : MatrixLinearNs1896 M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (MatrixLinearNs1896.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.artinGaloisDef_56

theorem matrix_det_ne_zero_lem_90 {p : K × K} (hp : p ≠ 0) : ConvexMeasureNs730 (fun 𝔟 : MatrixLinearNs1896 M => 𝔟.convex_measure_eq_lem_120 p) 1 where
  mono _ _ h := MatrixLinearNs1896.mono_le_lem_2 h p
  top := MatrixLinearNs1896.convex_measure_eq_lem_1444 ⊤ p
  val_eq 𝔟 := (𝔟.convex_measure_ne_zero_lem_90 hp).trans (one_mul _).symm

theorem convex_measure_eq_of_matrix_det_lem_10 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    ConvexMeasureNs730 (fun 𝔟 : MatrixLinearNs1896 M => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) q where
  mono _ _ h := MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h g q
  top := by rw [MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 ⊤ hg, convex_measure_eq_lem_6178]
  val_eq 𝔟 := 𝔟.convex_measure_eq_lem_3672 hg q

namespace ConvexMeasureNs730
variable {L : Type*} [CoreArithmeticExtendNs4 L] {f : MatrixLinearNs1896 M → L} {q : ℝ} (h : ConvexMeasureNs730 f q) {c c' : CoreArithmeticNs2430 M} {x y : FilteredRingGrading L}
include h

theorem convex_measure_le_lem_3798 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) : q * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 ≤ val (f 𝔟 ⊓ f h_step_hyp_22880) := by
  rw [← h.val_eq]
  exact ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf (h.mono (MatrixLinearNs1896.convex_measure_le_lem_1974 _ _)) (h.mono (MatrixLinearNs1896.convex_measure_le_lem_118 _ _)))
theorem convex_measure_le_lem_2320 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (le : 𝔟 ≤ h_step_hyp_22880) :
    q * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 = val (f 𝔟 ⊓ f h_step_hyp_22880) := by
  rw [MatrixLinearNs1896.convex_measure_le_lem_56 le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem convex_measure_eq_lem_4220 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (le : h_step_hyp_22880 ≤ 𝔟) :
    q * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 = val (f 𝔟 ⊓ f h_step_hyp_22880) := by
  rw [MatrixLinearNs1896.convex_measure_eq_zero_lem_6 le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem IsWittSubspaceLePred2 : f (MatrixLinearNs1896.const ⊥) = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (le_of_eq (by rw [h.val_eq, MatrixLinearNs1896.convex_measure_eq_zero_lem_132, mul_zero]))
theorem convex_measure_eq_zero_lem_1018 (S : L) : val (f (MatrixLinearNs1896.const ⊥) ⊓ S) = 0 := by rw [h.IsWittSubspaceLePred2, bot_inf_eq, CoreArithmeticExtendNs4.val_bot]
theorem convex_measure_eq_zero_lem_366 (S : L) : val (S ⊓ f (MatrixLinearNs1896.const ⊥)) = 0 := by rw [h.IsWittSubspaceLePred2, inf_bot_eq, CoreArithmeticExtendNs4.val_bot]

theorem convex_measure_eq_lem_508 (hx : ∀ a, x.step a = f (c.step a)) (y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y = c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (f 𝔟)) y := by
  rw [FilteredRingGrading.integrable_integral_le_lem_6]
  simp only [CoreArithmeticNs2430.matrix_linear_prop_of_mvpoly_poly_lem_16, hx, h.top, FilteredRingGrading.convex_measure_eq_lem_2104]

theorem convex_measure_eq_lem_5554 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    tensorLiouvilleDef_126 x y = c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => c'.matrix_linear_prop_of_mvpoly_poly_lem_16 fun h_step_hyp_22880 => val (f 𝔟 ⊓ f h_step_hyp_22880) := by
  rw [h.convex_measure_eq_lem_508 hx]
  congr 1; funext 𝔟
  rw [FilteredRingGrading.integral_le_lem_134]
  simp only [CoreArithmeticNs2430.matrix_linear_prop_of_mvpoly_poly_lem_16, hy, h.top, inf_top_eq]

theorem convex_measure_le_lem_3224 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.convexMeasureDef_688 c' ≤ tensorLiouvilleDef_126 x y := by
  rw [h.convex_measure_eq_lem_5554 hx hy, CoreArithmeticNs2430.convexMeasureDef_688]
  simp only [c.sum_eq_zero_lem_56, c'.sum_eq_zero_lem_56]
  refine c.convex_measure_le_lem_2158 (c'.schemes_curves_eq_zero_of_submodule_lem fun _ => ?_) (c'.schemes_curves_eq_zero_of_submodule_lem fun _ => h.convex_measure_eq_zero_lem_1018 _)
    (c'.convex_measure_eq_lem_2184 fun _ => h.convex_measure_eq_lem_4220 (MatrixLinearNs1896.convex_measure_le_lem_3814 _)) fun a => ?_
  · rw [MatrixLinearNs1896.convex_measure_le_lem_56 (MatrixLinearNs1896.mono_eventually_lem_6 _), MatrixLinearNs1896.convex_measure_eq_zero_lem_132, mul_zero]
  refine c'.convex_measure_le_lem_2158 ?_ (h.convex_measure_eq_zero_lem_366 _) (h.convex_measure_le_lem_2320 (MatrixLinearNs1896.convex_measure_le_lem_3814 _)) fun _ => h.convex_measure_le_lem_3798 _ _
  rw [MatrixLinearNs1896.convex_measure_eq_zero_lem_6 (MatrixLinearNs1896.mono_eventually_lem_6 _), MatrixLinearNs1896.convex_measure_eq_zero_lem_132, mul_zero]

theorem tendsto_abs_eq_lem_6 (hx : ∀ a, x.step a = f (c.step a)) : q * c.convexMeasureDef_688 c = norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, h.convex_measure_eq_lem_5554 hx hx, CoreArithmeticNs2430.convexMeasureDef_688]
  simp only [c.sum_eq_zero_lem_56]
  refine c.convex_measure_eq_lem_2184 fun a => c.convex_measure_eq_lem_2184 fun b => ?_
  rcases le_total a b with hab | hab
  · exact h.convex_measure_eq_lem_4220 (c.anti hab)
  · exact h.convex_measure_le_lem_2320 (c.anti hab)
end ConvexMeasureNs730

theorem CoreArithmeticNs2430.tendsto_eq_lem_230 [Infinite K] (c c' : CoreArithmeticNs2430 M) :
    Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (c'.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 (c.convexMeasureDef_688 c')) := by
  have e : ∀ s : OnePoint K, tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (c'.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) =
      c.matrix_linear_prop_of_mvpoly_poly_lem_16 fun 𝔟 => c'.matrix_linear_prop_of_mvpoly_poly_lem_16 fun h_step_hyp_22880 => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) := fun s =>
    (matrix_det_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 s)).convex_measure_eq_lem_5554 (fun _ => rfl) (fun _ => rfl)
  simp only [e, CoreArithmeticNs2430.convexMeasureDef_688]
  refine c.tendsto_eq_lem_542 (fun s => c'.schemes_curves_eq_zero_of_submodule_lem fun _ => ?_) (c'.schemes_curves_eq_zero_of_submodule_lem fun _ => ?_) fun a => ?_
  · rw [MatrixLinearNs1896.convex_measure_eq_lem_1444, bot_inf_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  · rw [MatrixLinearNs1896.convex_measure_le_lem_56 (MatrixLinearNs1896.mono_eventually_lem_6 _), MatrixLinearNs1896.convex_measure_eq_zero_lem_132]
  refine c'.tendsto_eq_lem_542 (fun s => ?_) ?_ fun b => MatrixLinearNs1896.tendsto_eq_lem_8 (c.deg a) (c'.deg b)
  · rw [MatrixLinearNs1896.convex_measure_eq_lem_1444, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  · rw [MatrixLinearNs1896.convex_measure_eq_zero_lem_6 (MatrixLinearNs1896.mono_eventually_lem_6 _), MatrixLinearNs1896.convex_measure_eq_zero_lem_132]

theorem tendsto_eq_lem_456 {F : K × K → ℝ} {r : ℝ}
    (h : Tendsto (fun s : OnePoint K => F (IsConvexMeasureExistsPred2 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem CoreArithmeticNs2430.convex_measure_eq_lem_5642 [Infinite K] (c c' : CoreArithmeticNs2430 M) : c.convexMeasureDef_492 c' = c.convexMeasureDef_688 c' :=
  (tendsto_eq_lem_456 (F := fun p => tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 p) (c'.convex_measure_eq_lem_120 p)) (c.tendsto_eq_lem_230 c')).limUnder_eq

end ConvexMeasureNs2026
end PlacedTensorLiouville
