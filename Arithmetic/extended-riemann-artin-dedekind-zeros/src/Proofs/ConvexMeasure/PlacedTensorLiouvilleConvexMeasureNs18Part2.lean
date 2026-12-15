module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleBoundedSum288Part2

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
  have hi : Integrable fun a => (ξ.step a).matrix_linear_le_lem_12.toReal :=
    FilteredRingGrading.integrable_eq_lem_136 h.fin (fun S : ConvexMeasureNs1758 Λ M => S.matrix_linear_le_lem_12.toReal) (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem ConvexMeasureNs18.convex_measure_eq_lem_2858 (h : ConvexMeasureNs18 ξ) : ξ.ConvexMeasureNs310 :=
  h.integral_eq_lem_322.trans_ne ENNReal.ofReal_ne_top

theorem ConvexMeasureNs18.convex_measure_eq_zero_lem_152 (h : ConvexMeasureNs18 ξ) : PolynomialRingsLemmasNs N z ξ = FilteredRingGrading.integralDef_30 (sumDef_288 N z) ξ := by
  unfold sumDef_288
  rw [FilteredRingGrading.convex_measure_eq_lem_856 h.fin (by simp [convex_measure_eq_zero_lem_316]) (by simp [polynomial_rings_eq_lem_3596]), FilteredRingGrading.sum_mem_lem_1752 h.fin N fun v => convex_measure_eq_zero_lem_316 v (z v),
    FilteredRingGrading.integral_eq_lem_228 h.fin (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40]), PolynomialRingsLemmasNs, ConvexMeasureNs1422.matrix_linear_le_lem_12, h.integral_eq_lem_322,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem convex_measure_prop_lem_1544 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) : ConvexMeasureNs18 (FilteredRingGrading.propIndicator x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_1502]; split_ifs <;> simp)
  dg a := by rw [FilteredRingGrading.convex_measure_le_lem_1502]; split_ifs <;> simp [convex_measure_eq_zero_lem_40, polynomial_rings_eq_lem_3596, hx]

theorem convex_measure_eq_lem_358 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) : PolynomialRingsLemmasNs N z (FilteredRingGrading.propIndicator x) = sumDef_288 N z x := by
  rw [(convex_measure_prop_lem_1544 hx).convex_measure_eq_zero_lem_152, FilteredRingGrading.convex_measure_le_lem_1768 (sum_eq_zero_lem_216 N z)]

theorem convex_measure_prop_lem_1078 (c : CoreArithmeticNs2430 M) (f : ℕ) : ConvexMeasureNs18 (c.convexMeasureDef_74 Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.ConvexMeasureNs128 then ConvexMeasureNs1758.gen Λ f b h else ⊥).subset ?_,
    fun a => convex_measure_ne_lem_128 f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def convexMeasureDef_548 (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) : Sublattice (ConvexMeasureNs1758 Λ M) where
  carrier := {x | x.matrix_linear_le_lem_12 ≠ ∞}
  supClosed' _ hx _ hy := (convex_measure_ne_lem_84 hx hy).1
  infClosed' _ hx _ hy := (convex_measure_ne_lem_84 hx hy).2

theorem ConvexMeasureNs18.box (h : ConvexMeasureNs18 ξ) (h' : ConvexMeasureNs18 η) :
    ConvexMeasureNs18 (ξ ⊞₂ η) ∧ PolynomialRingsLemmasNs N z ξ + PolynomialRingsLemmasNs N z η ≤ PolynomialRingsLemmasNs N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := FilteredRingGrading.convex_measure_le_lem_1578 (sumDef_288 N z) (convexMeasureDef_548 Λ M) (sum_eq_zero_lem_216 N z)
    (fun _ ha _ hb => convex_measure_le_lem_3668 N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : ConvexMeasureNs18 (ξ ⊞₂ η) := ⟨FilteredRingGrading.convex_measure_finite_lem_4 h.fin h'.fin, mem⟩
  rw [h.convex_measure_eq_zero_lem_152, h'.convex_measure_eq_zero_lem_152, hb.convex_measure_eq_zero_lem_152]
  exact ⟨hb, le⟩

theorem ConvexMeasureNs18.core_arithmetic_le_of_poly_lem_2 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h : ConvexMeasureNs18 ξ) :
    ConvexMeasureNs18 (ξ.core_arithmetic_le_of_poly_lem_2 d) ∧ PolynomialRingsLemmasNs N z ξ ≤ PolynomialRingsLemmasNs N (fun v => d.convexMeasureDef_370 (z v)) (ξ.core_arithmetic_le_of_poly_lem_2 d) := by
  have hb : ConvexMeasureNs18 (ξ.core_arithmetic_le_of_poly_lem_2 d) := ⟨FilteredRingGrading.convex_measure_finite_lem_18 _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (ConvexMeasureNs1758.convex_measure_le_lem_4288 d _)⟩
  rw [h.convex_measure_eq_zero_lem_152, hb.convex_measure_eq_zero_lem_152, ConvexMeasureNs1422.core_arithmetic_le_of_poly_lem_2, FilteredRingGrading.convex_measure_eq_lem_6452]
  refine ⟨hb, FilteredRingGrading.convex_measure_le_lem_340 h.fin (sum_eq_zero_lem_216 N z) ?_ ?_ fun a => convex_measure_le_lem_2232 N z d (h.dg a)⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_2476 _ (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d), sum_eq_zero_lem_216]
  · simp only [ConvexMeasureNs1758.tendsto_eq_lem_520, sum_ne_lem, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_242]

theorem tendsto_sum_le_of_cont_lem : Continuous fun ξ : ConvexMeasureNs1422 Λ M => ∑ v ∈ N, convex_measure_le_lem_46 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (z v)) fun ξ η => by
    linarith [convex_measure_le_lem_782 ξ η v (z v)]).continuous

theorem convex_measure_le_of_tendsto_lem_28 {x : ℕ → ConvexMeasureNs1422 Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).ConvexMeasureNs310) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ PolynomialRingsLemmasNs N z (x n)) :
    ξ.ConvexMeasureNs310 ∧ c ≤ PolynomialRingsLemmasNs N z ξ := by
  have core_arithmetic_eq_lem_15176 := (((tendsto_sum_le_of_cont_lem N z).tendsto ξ).comp hx).sub hc
  have IsMvpolyPolyCardExistsPred10 : ∀ n, (x n).matrix_linear_le_lem_12 ≤ ∑ v ∈ N, convex_measure_le_lem_46 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' core_arithmetic_eq_lem_15176 fun n => ENNReal.toReal_nonneg.trans (IsMvpolyPolyCardExistsPred10 n)
  have lim : ξ.PolynomialRingsNs64 ≤ ENNReal.ofReal (∑ v ∈ N, convex_measure_le_lem_46 v (z v) ξ - c) := by
    refine (convex_measure_le_of_tendsto_lem_26 ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal core_arithmetic_eq_lem_15176).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (IsMvpolyPolyCardExistsPred10 n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def IsSumLePred16 (Λ : ConvexMeasureNs412 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : CoreArithmeticNs2430 M) : ℝ :=
  ∑ v ∈ N, convex_measure_le_lem_46 v (z v) (c.convexMeasureDef_74 Λ f) - c.matrix_linear_le_lem_12 / Λ.Q f

theorem tendsto_exists_lem_10 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c ≤ PolynomialRingsLemmasNs N z (c.convexMeasureDef_74 Λ f) :=
  sub_le_sub_left (CoreArithmeticNs2430.convex_measure_le_lem_2638 c f).2 _

theorem tendsto_exists_lem_14 (h : ξ.ConvexMeasureNs310) : ∃ (f : ℕ → ℕ) (c : ℕ → CoreArithmeticNs2430 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).convexMeasureDef_74 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (PolynomialRingsLemmasNs N z ξ)) ∧
      ∀ n, low n ≤ IsSumLePred16 Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => convex_measure_le_lem_100 ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((tendsto_sum_le_of_cont_lem N z).tendsto ξ).comp hξ).sub_const ξ.matrix_linear_le_lem_12).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [IsSumLePred16]
  linarith [(hc n).2]

theorem convex_measure_le_lem_2942 (h : ξ.ConvexMeasureNs310) (h' : η.ConvexMeasureNs310) : ConvexMeasureNs310 (ξ ⊞₂ η) ∧ PolynomialRingsLemmasNs N z ξ + PolynomialRingsLemmasNs N z η ≤ PolynomialRingsLemmasNs N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := tendsto_exists_lem_14 N z h
  obtain ⟨f', c', coeff_exists_of_mvpoly_poly_lem_32, hc', hl', hle'⟩ := tendsto_exists_lem_14 N z h'
  have key := fun n => (convex_measure_prop_lem_1078 (Λ := Λ) (c n) (f n)).box N z (convex_measure_prop_lem_1078 (c' n) (f' n))
  refine convex_measure_le_of_tendsto_lem_28 N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => convex_measure_eq_lem_7224 _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.convex_measure_eq_lem_2858) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (tendsto_exists_lem_10 N z _ _)) ((hle' n).trans (tendsto_exists_lem_10 N z _ _))).trans (key n).2

theorem convex_measure_le_lem_2018 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h : ξ.ConvexMeasureNs310) :
    (ξ.core_arithmetic_le_of_poly_lem_2 d).ConvexMeasureNs310 ∧ PolynomialRingsLemmasNs N z ξ ≤ PolynomialRingsLemmasNs N (fun v => d.convexMeasureDef_370 (z v)) (ξ.core_arithmetic_le_of_poly_lem_2 d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := tendsto_exists_lem_14 N z h
  have key := fun n => (convex_measure_prop_lem_1078 (Λ := Λ) (c n) (f n)).core_arithmetic_le_of_poly_lem_2 N z d
  refine convex_measure_le_of_tendsto_lem_28 N _
    (((FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d) (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d) (ConvexMeasureNs1758.tendsto_eq_lem_520 d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.convex_measure_eq_lem_2858) hl fun n => (hle n).trans ((tendsto_exists_lem_10 N z _ _).trans (key n).2)

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
