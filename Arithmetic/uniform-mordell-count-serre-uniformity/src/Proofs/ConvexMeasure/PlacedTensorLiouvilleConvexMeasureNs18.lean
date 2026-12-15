module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleBoundedSum288

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs948
open ConvexMeasureNs1422
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : ConvexMeasureNs1422 Λ M}

structure ConvexMeasureNs18 (ξ : ConvexMeasureNs1422 Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).matrix_linear_le_lem_12 ≠ ∞

theorem ConvexMeasureNs18.integral_eq_lem_322 (h : ConvexMeasureNs18 ξ) : ξ.PolynomialRingsNs64 = ENNReal.ofReal (∫ a, (ξ.step a).matrix_linear_le_lem_12.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (FilteredRingGrading.integrable_eq_lem_136 h.fin (fun x => x.matrix_linear_le_lem_12.toReal) (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), PolynomialRingsNs64]

theorem ConvexMeasureNs18.convex_measure_eq_lem_2858 (h : ConvexMeasureNs18 ξ) : ξ.ConvexMeasureNs310 := h.integral_eq_lem_322.trans_ne ENNReal.ofReal_ne_top

theorem ConvexMeasureNs18.convex_measure_eq_zero_lem_152 (h : ConvexMeasureNs18 ξ) : PolynomialRingsLemmasNs N z ξ = FilteredRingGrading.integralDef_30 (sumDef_288 N z) ξ := by
  have bot : (ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊥ : ConvexMeasureNs1758 Λ M)).toReal = 0 := by simp [polynomial_rings_eq_lem_3596]
  have top : (ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊤ : ConvexMeasureNs1758 Λ M)).toReal = 0 := by simp [convex_measure_eq_zero_lem_40]
  unfold sumDef_288
  rw [FilteredRingGrading.convex_measure_eq_lem_856 h.fin (by simp [convex_measure_eq_zero_lem_316]) bot, FilteredRingGrading.sum_mem_lem_1752 h.fin N fun v => convex_measure_eq_zero_lem_316 v (z v),
    FilteredRingGrading.integral_eq_lem_228 h.fin bot top, PolynomialRingsLemmasNs, ConvexMeasureNs1422.matrix_linear_le_lem_12, h.integral_eq_lem_322,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem convex_measure_prop_lem_1544 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) : ConvexMeasureNs18 (FilteredRingGrading.propIndicator x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [FilteredRingGrading.convex_measure_le_lem_1502]; split_ifs <;> simp)
  dg a := by
    rw [FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs <;> simp [convex_measure_eq_zero_lem_40, polynomial_rings_eq_lem_3596, hx]

theorem convex_measure_eq_lem_358 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) : PolynomialRingsLemmasNs N z (FilteredRingGrading.propIndicator x) = sumDef_288 N z x := by
  rw [(convex_measure_prop_lem_1544 hx).convex_measure_eq_zero_lem_152, FilteredRingGrading.convex_measure_le_lem_1768 (sum_eq_zero_lem_216 N z)]

theorem convex_measure_prop_lem_1078 (c : CoreArithmeticNs2430 M) (f : ℕ) : ConvexMeasureNs18 (c.convexMeasureDef_74 Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := convex_measure_ne_lem_128 f _ (c.deg a)

def convexMeasureDef_548 (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) : Sublattice (ConvexMeasureNs1758 Λ M) where
  carrier := {x | x.matrix_linear_le_lem_12 ≠ ∞}
  supClosed' _ hx _ hy := (convex_measure_ne_lem_84 hx hy).1
  infClosed' _ hx _ hy := (convex_measure_ne_lem_84 hx hy).2

theorem ConvexMeasureNs18.box (h : ConvexMeasureNs18 ξ) (h' : ConvexMeasureNs18 η) :
    ConvexMeasureNs18 (ξ ⊞₂ η) ∧ PolynomialRingsLemmasNs N z ξ + PolynomialRingsLemmasNs N z η ≤ PolynomialRingsLemmasNs N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := FilteredRingGrading.convex_measure_le_lem_1578 (sumDef_288 N z) (convexMeasureDef_548 Λ M) (sum_eq_zero_lem_216 N z)
    (fun _ hx _ hy => convex_measure_le_lem_3668 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : ConvexMeasureNs18 (ξ ⊞₂ η) := ⟨FilteredRingGrading.convex_measure_finite_lem_4 h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.convex_measure_eq_zero_lem_152, h'.convex_measure_eq_zero_lem_152, simple.convex_measure_eq_zero_lem_152]⟩

theorem ConvexMeasureNs18.core_arithmetic_le_of_poly_lem_2 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h : ConvexMeasureNs18 ξ) :
    ConvexMeasureNs18 (ξ.core_arithmetic_le_of_poly_lem_2 d) ∧ PolynomialRingsLemmasNs N z ξ ≤ PolynomialRingsLemmasNs N (fun v => d.convexMeasureDef_370 (z v)) (ξ.core_arithmetic_le_of_poly_lem_2 d) := by
  have simple : ConvexMeasureNs18 (ξ.core_arithmetic_le_of_poly_lem_2 d) :=
    ⟨FilteredRingGrading.convex_measure_finite_lem_18 _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (ConvexMeasureNs1758.convex_measure_le_lem_4288 d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.convex_measure_eq_zero_lem_152, simple.convex_measure_eq_zero_lem_152, ConvexMeasureNs1422.core_arithmetic_le_of_poly_lem_2, FilteredRingGrading.convex_measure_eq_lem_6452]
  refine FilteredRingGrading.convex_measure_le_lem_340 h.fin (sum_eq_zero_lem_216 N z) ?_ ?_ fun a => convex_measure_le_lem_2232 N z d (h.dg a)
  · rw [FilteredRingGrading.convex_measure_eq_lem_2476 _ (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d), sum_eq_zero_lem_216]
  · simp only [ConvexMeasureNs1758.tendsto_eq_lem_520, sum_ne_lem, ConvexMeasureNs826.ConvexMeasureNs2184.convexMeasureDef_370, FilteredRingGrading.convex_measure_eq_lem_2214]

theorem tendsto_sum_le_of_cont_lem : Continuous fun ξ : ConvexMeasureNs1422 Λ M => ∑ v ∈ N, convex_measure_le_lem_46 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (z v))
    fun ξ η => sub_le_iff_le_add'.1 (convex_measure_le_lem_782 ξ η v (z v))).continuous

theorem convex_measure_le_of_tendsto_lem_28 {x : ℕ → ConvexMeasureNs1422 Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).ConvexMeasureNs310) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ PolynomialRingsLemmasNs N z (x n)) :
    ξ.ConvexMeasureNs310 ∧ c ≤ PolynomialRingsLemmasNs N z ξ := by
  have lim := (((tendsto_sum_le_of_cont_lem N z).tendsto ξ).comp hx).sub hc
  have matrix_linear_le_lem_882 : ∀ n, (x n).PolynomialRingsNs64.toReal ≤ ∑ v ∈ N, convex_measure_le_lem_46 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, convex_measure_le_lem_46 v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (matrix_linear_le_lem_882 n)
  have bound : ξ.PolynomialRingsNs64 ≤ ENNReal.ofReal (∑ v ∈ N, convex_measure_le_lem_46 v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.convex_measure_le_of_tendsto_lem_26 x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (matrix_linear_le_lem_882 n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def IsSumLePred16 (Λ : ConvexMeasureNs412 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : CoreArithmeticNs2430 M) : ℝ :=
  ∑ v ∈ N, convex_measure_le_lem_46 v (z v) (c.convexMeasureDef_74 Λ f) - c.matrix_linear_le_lem_12 / Λ.Q f

theorem tendsto_exists_lem_10 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c ≤ PolynomialRingsLemmasNs N z (c.convexMeasureDef_74 Λ f) :=
  sub_le_sub_left (c.convex_measure_le_lem_2638 f).2 _

theorem tendsto_exists_lem_14 (h : ξ.ConvexMeasureNs310) : ∃ (f : ℕ → ℕ) (c : ℕ → CoreArithmeticNs2430 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).convexMeasureDef_74 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (PolynomialRingsLemmasNs N z ξ)) ∧
      ∀ n, low n ≤ IsSumLePred16 Λ N z (f n) (c n) := by
  choose f _ c sum_ne_zero_of_abs_lem matrix_linear_eq_lem_5466 using fun n : ℕ => ξ.convex_measure_le_lem_100 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).convexMeasureDef_74 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ sum_ne_zero_of_abs_lem n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (matrix_linear_eq_lem_5466 n) _⟩
  simpa only [add_zero, Function.comp_apply, PolynomialRingsLemmasNs] using (((tendsto_sum_le_of_cont_lem N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.matrix_linear_le_lem_12)

theorem convex_measure_le_lem_2942 (h : ξ.ConvexMeasureNs310) (h' : η.ConvexMeasureNs310) : ConvexMeasureNs310 (ξ ⊞₂ η) ∧ PolynomialRingsLemmasNs N z ξ + PolynomialRingsLemmasNs N z η ≤ PolynomialRingsLemmasNs N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, polynomial_rings_le_of_mvpoly_poly_lem_152, le⟩ := tendsto_exists_lem_14 N z h
  obtain ⟨f', c', coeff_exists_of_mvpoly_poly_lem_32, lim', h_eq_hyp_1262, le'⟩ := tendsto_exists_lem_14 N z h'
  have box := fun n => (convex_measure_prop_lem_1078 (Λ := Λ) (c n) (f n)).box N z (convex_measure_prop_lem_1078 (c' n) (f' n))
  exact convex_measure_le_of_tendsto_lem_28 N z ((convex_measure_le_of_cont_lem_2.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.convex_measure_eq_lem_2858) (polynomial_rings_le_of_mvpoly_poly_lem_152.add h_eq_hyp_1262) fun n =>
      (add_le_add ((le n).trans (tendsto_exists_lem_10 N z _ _)) ((le' n).trans (tendsto_exists_lem_10 N z _ _))).trans (box n).2

theorem convex_measure_le_lem_2018 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h : ξ.ConvexMeasureNs310) :
    (ξ.core_arithmetic_le_of_poly_lem_2 d).ConvexMeasureNs310 ∧ PolynomialRingsLemmasNs N z ξ ≤ PolynomialRingsLemmasNs N (fun v => d.convexMeasureDef_370 (z v)) (ξ.core_arithmetic_le_of_poly_lem_2 d) := by
  obtain ⟨f, c, low, lim, polynomial_rings_le_of_mvpoly_poly_lem_152, le⟩ := tendsto_exists_lem_14 N z h
  have matrixLinearDef_1292 := fun n => (convex_measure_prop_lem_1078 (Λ := Λ) (c n) (f n)).core_arithmetic_le_of_poly_lem_2 N z d
  exact convex_measure_le_of_tendsto_lem_28 N _ (((FilteredRingGrading.convex_measure_eq_lem_5148 _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (matrixLinearDef_1292 n).1.convex_measure_eq_lem_2858) polynomial_rings_le_of_mvpoly_poly_lem_152 fun n => ((le n).trans (tendsto_exists_lem_10 N z _ _)).trans (matrixLinearDef_1292 n).2

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
