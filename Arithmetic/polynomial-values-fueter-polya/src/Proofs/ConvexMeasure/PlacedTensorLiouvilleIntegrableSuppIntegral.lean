module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3170

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs2050

omit [Infinite K] in
theorem integrable_supp_integral_eq_lem (c : CoreArithmeticNs2430 M) (χ : MatrixLinearNs1896 M → ℝ) (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (MatrixLinearNs1896.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_le_lem c.anti c.fin (fun a ha => (convex_measure_le_lem_3814 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (mono_eventually_lem_6 _)) χ h₀

omit [Infinite K] in
theorem integrable_mono_eq_lem (c : CoreArithmeticNs2430 M) : Integrable fun a => (c.step a).matrix_linear_le_lem_12 := by
  simpa [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2] using integrable_supp_integral_eq_lem c MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2

def monoDef_18 (y : ConvexMeasureNs1422 Λ M) (fin : (range y.step).Finite) (F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).ConvexMeasureNs128) (top : F ⊤ = MatrixLinearNs1896.const ⊤) (bot : F ⊥ = MatrixLinearNs1896.const ⊥) : CoreArithmeticNs2430 M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := FilteredRingGrading.convex_measure_exists_lem_12 fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem convex_measure_eq_lem_7002 {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {S : M.Sub Unit} (e : 𝔟 = MatrixLinearNs1896.const S) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.gen Λ f 𝔟 h = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S := by
  subst e; exact Subtype.ext (convex_measure_le_lem_3802 f S h)

theorem convex_measure_le_lem_3172 {y : ConvexMeasureNs1422 Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist y (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤ y.matrix_linear_le_lem_12 + ε := by
  obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [mono_mem_lem fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := monoDef_18 y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : FilteredRingGrading.ConvexMeasureNs78 (c.convexMeasureDef_74 Λ f) R :=
    ⟨fun a ha => (convex_measure_eq_lem_7002 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans ConvexMeasureNs1758.convex_measure_eq_lem_700,
      fun a ha => (convex_measure_eq_lem_7002 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans ConvexMeasureNs1758.convex_measure_eq_lem_7616⟩
  have sum_ne_zero_of_abs_lem : ∀ a, convexMeasureDef_34 (y.step a) ((c.convexMeasureDef_74 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).sum_ne_zero_of_abs_lem
  refine ⟨c, (FilteredRingGrading.witt_subspace_le_lem_242 R.coe_nonneg hR hc (fun a => (tendsto_le_lem_20 _ _).trans (sum_ne_zero_of_abs_lem a))
    fun a => (tendsto_le_lem_20 _ _).trans ((convex_measure_le_lem_2826 _ _).trans_le (sum_ne_zero_of_abs_lem a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have matrixLinearDef_792 : ∫ a, ((c.step a).matrix_linear_le_lem_12 / Λ.Q f - (y.step a).matrix_linear_le_lem_12.toReal) ≤ 2 * R * δ :=
    hR.integral_le_lem_36 R.coe_nonneg fin (fun x => (F x).matrix_linear_le_lem_12 / Λ.Q f - x.matrix_linear_le_lem_12.toReal)
      (by simp [bot, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2, polynomial_rings_eq_lem_3596]) (by simp [top, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2, convex_measure_eq_zero_lem_40])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_mono_eq_lem c).div_const _)
    (FilteredRingGrading.integrable_eq_lem_136 fin (fun S => S.matrix_linear_le_lem_12.toReal) (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40])), integral_div] at matrixLinearDef_792
  rw [ConvexMeasureNs1422.matrix_linear_le_lem_12, integral_eq_lem_386 fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 matrixLinearDef_792).trans (add_le_add_right δ₂ _)

theorem convex_measure_le_lem_2268 (ξ : ConvexMeasureNs1422 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, sum_ne_zero_of_abs_lem⟩ := sum_prod_ne_zero_of_mvpoly_poly_lem ξ (half_pos hε)
  filter_upwards [convex_measure_le_lem_3172 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.convexMeasureDef_74 Λ f)]⟩

theorem convex_measure_le_lem_4216 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤ ξ.matrix_linear_le_lem_12 + ε := by
  obtain ⟨y, fin, hy, sum_ne_zero_of_abs_lem, le⟩ := convex_measure_ne_lem_74 h (half_pos hε)
  filter_upwards [convex_measure_le_lem_3172 fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.convexMeasureDef_74 Λ f)], by linarith⟩

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
