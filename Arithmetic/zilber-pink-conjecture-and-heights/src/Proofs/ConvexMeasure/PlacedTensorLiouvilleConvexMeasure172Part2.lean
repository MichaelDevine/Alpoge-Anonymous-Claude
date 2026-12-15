module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1422Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMemPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs2050

def convexMeasureDef_172 (x : ConvexMeasureNs1758 Λ M) : EReal := -(x.matrix_linear_le_lem_12 : EReal)

theorem convex_measure_eq_zero_lem_40 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊤ : ConvexMeasureNs1758 Λ M) = 0 := by
  simpa [ConvexMeasureNs1758.convex_measure_eq_lem_700] using ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 (Λ := Λ) (⊤ : M.Sub Unit)
theorem polynomial_rings_eq_lem_3596 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by
  simpa [ConvexMeasureNs1758.convex_measure_eq_lem_7616] using ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 (Λ := Λ) (⊥ : M.Sub Unit)

theorem convex_measure_prop_lem_654 : FilteredRingGrading.ConvexMeasureNs558 (convexMeasureDef_172 : ConvexMeasureNs1758 Λ M → EReal) := by
  refine ⟨by simp [convexMeasureDef_172, polynomial_rings_eq_lem_3596], by simp [convexMeasureDef_172, convex_measure_eq_zero_lem_40], fun x => by simp [convexMeasureDef_172],
    fun x y => ?_, ?_⟩
  · simp only [convexMeasureDef_172]
    rcases eq_or_ne x.matrix_linear_le_lem_12 ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.matrix_linear_le_lem_12 ∞ with hy | hy
    · simp [hy]
    have matrix_linear_le_lem_2338 := ConvexMeasureNs1758.abs_le_lem_768 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).matrix_linear_le_lem_12 ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans matrix_linear_le_lem_2338)
    have hi : (x ⊓ y).matrix_linear_le_lem_12 ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans matrix_linear_le_lem_2338)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 matrix_linear_le_lem_2338
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.matrix_linear_le_lem_12.toReal) + -(y.matrix_linear_le_lem_12.toReal) ≤ -((x ⊔ y).matrix_linear_le_lem_12.toReal) + -((x ⊓ y).matrix_linear_le_lem_12.toReal))
  · let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := ConvexMeasureNs1758 Λ M)
    have matrix_linear_eventually_lem_52 : LowerSemicontinuous (ConvexMeasureNs1758.matrix_linear_le_lem_12 : ConvexMeasureNs1758 Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 coeff_ne_zero_of_val_lem)
      exact (not_le.2 hc)
        (ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14 u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone matrix_linear_eventually_lem_52
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem convex_measure_lt_lem_356 : FilteredRingGrading.ConvexMeasureNs996 (convexMeasureDef_172 : ConvexMeasureNs1758 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [convexMeasureDef_172, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp [convexMeasureDef_172, convex_measure_eq_zero_lem_40, polynomial_rings_eq_lem_3596]

theorem integrable_integral_eq_lem_2 (ξ : ConvexMeasureNs1422 Λ M) : FilteredRingGrading.defect convexMeasureDef_172 0 ξ = ξ.PolynomialRingsNs64 := by
  simp [FilteredRingGrading.defect, ConvexMeasureNs1422.PolynomialRingsNs64, convexMeasureDef_172]

theorem convex_measure_eq_lem_1296 : LowerSemicontinuous (ConvexMeasureNs1422.PolynomialRingsNs64 : ConvexMeasureNs1422 Λ M → ℝ≥0∞) := by
  have e : FilteredRingGrading.defect (convexMeasureDef_172 (Λ := Λ) (M := M)) 0 = ConvexMeasureNs1422.PolynomialRingsNs64 := funext integrable_integral_eq_lem_2
  exact e ▸ convex_measure_lt_lem_356.convex_measure_exists_lem_248 convex_measure_prop_lem_654

theorem convex_measure_ne_lem_112 {ξ : ConvexMeasureNs1422 Λ M} (fin : (range ξ.step).Finite) (h : ξ.ConvexMeasureNs310) (a : ℝ) : (ξ.step a).matrix_linear_le_lem_12 ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := FilteredRingGrading.convex_measure_exists_lem_12 fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem integral_eq_lem_386 {ξ : ConvexMeasureNs1422 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).matrix_linear_le_lem_12 ≠ ∞) :
    ξ.PolynomialRingsNs64 = ENNReal.ofReal (∫ a, (ξ.step a).matrix_linear_le_lem_12.toReal) := by
  have int : Integrable fun a => (ξ.step a).matrix_linear_le_lem_12.toReal :=
    FilteredRingGrading.integrable_eq_lem_136 fin (fun S => S.matrix_linear_le_lem_12.toReal) (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40])
  rw [ConvexMeasureNs1422.PolynomialRingsNs64, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem convex_measure_ne_lem_74 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) : ∃ y : ConvexMeasureNs1422 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) ∧ dist ξ y < ε ∧ y.matrix_linear_le_lem_12 ≤ ξ.matrix_linear_le_lem_12 := by
  obtain ⟨y, fin, -, sum_ne_zero_of_abs_lem, le⟩ := convex_measure_lt_lem_356.convex_measure_exists_lem_146 convex_measure_prop_lem_654 ξ hε
  rw [integrable_integral_eq_lem_2, integrable_integral_eq_lem_2] at le
  exact ⟨y, fin, convex_measure_ne_lem_112 fin (ne_top_of_le_ne_top h le), sum_ne_zero_of_abs_lem, ENNReal.toReal_mono h le⟩

theorem sum_prod_ne_zero_of_mvpoly_poly_lem (ξ : ConvexMeasureNs1422 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : ConvexMeasureNs1422 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : ConvexMeasureNs1758 Λ M, a.matrix_linear_le_lem_12 ≠ ∞ → b.matrix_linear_le_lem_12 ≠ ∞ → (a ⊔ b).matrix_linear_le_lem_12 ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (ConvexMeasureNs1758.abs_le_lem_768 a b))
  have sum_ne_zero_of_abs_lem : ∀ x : ConvexMeasureNs1758 Λ M, ∀ δ > 0, ∃ b : ConvexMeasureNs1758 Λ M, b.matrix_linear_le_lem_12 ≠ ∞ ∧ ConvexMeasureNs2062.convexMeasureDef_34 x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, sum_ne_zero_of_abs_lem⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨ConvexMeasureNs1758.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ConvexMeasureNs1758.core_arithmetic_le_lem_900 f 𝔟 hb), ?_⟩
    exact ((ConvexMeasureNs1758.convex_measure_iff_lem_326 x (ConvexMeasureNs1758.gen Λ f 𝔟 hb) (δ / 2)).2 sum_ne_zero_of_abs_lem).trans_lt (half_lt_self hδ)
  have top : (⊤ : ConvexMeasureNs1758 Λ M).matrix_linear_le_lem_12 ≠ ∞ := by simp [convex_measure_eq_zero_lem_40]
  have bot : (⊥ : ConvexMeasureNs1758 Λ M).matrix_linear_le_lem_12 ≠ ∞ := by simp [polynomial_rings_eq_lem_3596]
  have dense := FilteredRingGrading.abs_mem_lem_246 (𝒟 := {x : ConvexMeasureNs1758 Λ M | x.matrix_linear_le_lem_12 ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => sum_ne_zero_of_abs_lem x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
