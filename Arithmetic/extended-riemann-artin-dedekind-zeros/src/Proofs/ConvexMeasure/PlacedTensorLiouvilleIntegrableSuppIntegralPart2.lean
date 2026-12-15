module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3170Part2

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
  exact integrable_le_lem c.anti c.fin
    (fun a ha => le_antisymm (convex_measure_le_lem_3814 _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (mono_eventually_lem_6 _)) χ h₀

omit [Infinite K] in
theorem integrable_mono_eq_lem (c : CoreArithmeticNs2430 M) : Integrable fun a => (c.step a).matrix_linear_le_lem_12 := by
  simpa [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊤).2] using integrable_supp_integral_eq_lem c MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊥).2

def monoDef_18 (y : ConvexMeasureNs1422 Λ M) (fin : (range y.step).Finite) (F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).ConvexMeasureNs128) (top : F ⊤ = MatrixLinearNs1896.const ⊤)
        (bot : F ⊥ = MatrixLinearNs1896.const ⊥) : CoreArithmeticNs2430 M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := FilteredRingGrading.convex_measure_exists_lem_12 fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem convex_measure_eq_lem_7002 {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {S : M.Sub Unit} (e : 𝔟 = MatrixLinearNs1896.const S) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.gen Λ f 𝔟 h = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S := by
  subst e
  exact ConvexMeasureNs1758.ext fun s => congrFun (convex_measure_le_lem_3802 f S h) s

theorem convex_measure_le_lem_3172 {y : ConvexMeasureNs1422 Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist y (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤
        y.matrix_linear_le_lem_12 + ε := by
  obtain ⟨R, hR⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, h_le_hyp_7184⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.matrix_linear_le_lem_12 ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (ConvexMeasureNs1758 Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [mono_mem_lem fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have prop_fld_1442 : ∀ a, CoreArithmeticNs3170 (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := monoDef_18 y fin F mono (fun a => (prop_fld_1442 a).fin) top bot
  have step : ∀ a, (c.convexMeasureDef_74 Λ f).step a = ConvexMeasureNs1758.gen Λ f (F (y.step a)) (prop_fld_1442 a).fin := fun a =>
      ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : FilteredRingGrading.ConvexMeasureNs78 (c.convexMeasureDef_74 Λ f) R :=
      ⟨fun a ha => by rw [step, convex_measure_eq_lem_7002 ((congrArg F (hR.low a ha)).trans top), ConvexMeasureNs1758.convex_measure_eq_lem_700],
        fun a ha => by rw [step, convex_measure_eq_lem_7002 ((congrArg F (hR.high a ha)).trans bot), ConvexMeasureNs1758.convex_measure_eq_lem_7616]⟩
    refine (FilteredRingGrading.witt_subspace_le_lem_242 (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (tendsto_le_lem_20 _ _).trans (prop_fld_1442 a).sum_ne_zero_of_abs_lem
    · rw [step]
      exact (tendsto_le_lem_20 _ _).trans ((convex_measure_le_lem_2826 _ _).trans_le (prop_fld_1442 a).sum_ne_zero_of_abs_lem)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have h_step_hyp_37684 : y.matrix_linear_le_lem_12 = ∫ a, (y.step a).matrix_linear_le_lem_12.toReal := by
      rw [ConvexMeasureNs1422.matrix_linear_le_lem_12, integral_eq_lem_386 fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have h_step_hyp_48574 : Integrable fun a => (y.step a).matrix_linear_le_lem_12.toReal := by
      simpa [convex_measure_eq_zero_lem_40] using integrable_le_lem y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : ConvexMeasureNs1758 Λ M => x.matrix_linear_le_lem_12.toReal)
            (by simp [polynomial_rings_eq_lem_3596])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [CoreArithmeticNs2430.matrix_linear_le_lem_12, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).matrix_linear_le_lem_12.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrable_mono_eq_lem c).div_const _) (h_step_hyp_48574.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).matrix_linear_le_lem_12 / (Λ.Q f : ℝ) ≤
        (y.step a).matrix_linear_le_lem_12.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (prop_fld_1442 a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = MatrixLinearNs1896.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add h_step_hyp_48574 ii, ← h_step_hyp_37684, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem convex_measure_le_lem_2268 (ξ : ConvexMeasureNs1422 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := sum_prod_ne_zero_of_mvpoly_poly_lem ξ (half_pos hε)
  filter_upwards [convex_measure_le_lem_3172 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem convex_measure_le_lem_4216 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤ ξ.matrix_linear_le_lem_12 + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := convex_measure_ne_lem_74 h (half_pos hε)
  filter_upwards [convex_measure_le_lem_3172 fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
