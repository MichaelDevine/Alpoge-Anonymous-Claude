module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_ne_zero_lem_198 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : IsProbabilityMeasure (complex_analytic_eq_lem_698 x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), measurable_eq_lem_174, hm, ENNReal.ofReal_one]⟩

theorem convex_measure_eq_lem_5302 {t : ℝ≥0} (ht : t ≠ 0) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (t • x) (t • y) = (complex_analytic_eq_lem_698 x y).map fun z => (t : ℝ) • z := by
  rw [convex_measure_eq_lem_14, convex_measure_eq_lem_14, convex_measure_eq_lem_6924]
  rfl

theorem convex_measure_le_lem_2218 (hm : mass_2 L = 1) : complex_analytic_eq_lem_698 (0 : FilteredRingGrading L) 0 = Measure.dirac 0 :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), convex_measure_ne_zero_lem_168, convex_measure_ne_zero_lem_168]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, CoreArithmeticExtendNs4.val_bot]
end FilteredRingGrading

private theorem disjoint_prop_lem_16 {c c' : ℕ} (h : c ≠ c') (I : Finset CombinatoricsGraphNs16) :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

instance (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) : IsProbabilityMeasure (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')) :=
  FilteredRingGrading.convex_measure_ne_zero_lem_198 (L := P.M.Sub Unit) P.rep.mass _ _

theorem convex_measure_eq_lem_3908 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (x.move g.1)) (P.F (x'.move g.1)) = FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 P.model P.gen
  refine FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun s t => ?_
  rw [FilteredRingGrading.tendsto_eq_lem_66, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem convex_measure_eq_lem_7438 (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((x.IsSumEqPred c).tensorLiouvilleDef_6 w)) (P.F ((x'.IsSumEqPred c).tensorLiouvilleDef_6 w)) =
      (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have convex_measure_eq_lem_3224 : ∀ y : ConvexMeasureNs406 CombinatoricsGraphNs16, y.ConvexMeasureNs1992 I → P.F ((y.IsSumEqPred c).tensorLiouvilleDef_6 w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model (convex_measure_eq_lem_7592.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [convex_measure_eq_lem_3224 x hx, convex_measure_eq_lem_3224 x' hx', FilteredRingGrading.convex_measure_eq_lem_5302 ne, P.convex_measure_eq_lem_3908 ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem convex_measure_eq_of_disjoint_lem_22 {I' : Finset CombinatoricsGraphNs16} {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I')
    (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (x.add y)) (P.F (x'.add y')) =
      ((FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).prod (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16} {A : Finset CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 A → ∀ a,
      (P.F z).step a ∈ {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 P.F A) Unit S} :=
    fun hz a => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact ConvexMeasureNs826.Indep.measurable_eq_lem_184 (P.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem convex_measure_eq_lem_6124 (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun k => (x.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k)))
        (P.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun k => (x'.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k))) =
      (Measure.pi fun _ : J => FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 I → ∀ t : Finset J,
      (ConvexMeasureNs406.core_arithmetic_prop_lem_8 t fun k => (z.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k)).ConvexMeasureNs1992 (t.biUnion fun k => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c k))) :=
    fun hz t => ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => (hz.IsSumEqPred _).tensorLiouvilleDef_6 (hw k))
      fun k _ k' _ hk => disjoint_prop_lem_16 (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, P.rep.zero, FilteredRingGrading.convex_measure_le_lem_2218 (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, sum_mem_lem_410 _ w hk, ← ih, ← P.convex_measure_eq_lem_7438 hx hx' (c k) (hw k)]
    refine P.convex_measure_eq_of_disjoint_lem_22 ((hx.IsSumEqPred _).tensorLiouvilleDef_6 (hw k)) ((hx'.IsSumEqPred _).tensorLiouvilleDef_6 (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_prop_lem_16 (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end ConvexMeasureNs1644

theorem ConvexMeasureNs1854.convex_measure_eq_lem_3624 (W : ConvexMeasureNs1854) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) :
    W.MatrixLinearNs98 x = ConvexMeasureNs406.core_arithmetic_prop_lem_8 Finset.univ fun c : W.s => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c) := by
  funext t
  simp only [ConvexMeasureNs1854.MatrixLinearNs98, ConvexMeasureNs406.core_arithmetic_prop_lem_8, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => ConvexMeasureNs406.tensorLiouvilleDef_6 (W.w c) (ConvexMeasureNs406.IsSumEqPred c x) t).symm
  · exact (Finset.inf_attach W.s fun c => ConvexMeasureNs406.tensorLiouvilleDef_6 (W.w c) (ConvexMeasureNs406.IsSumEqPred c x) t).symm

end PlacedTensorLiouville
