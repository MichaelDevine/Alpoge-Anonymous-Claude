module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsIntegral

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_ne_zero_lem_198 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : IsProbabilityMeasure (complex_analytic_eq_lem_698 x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [measurable_eq_lem_174, hm])

theorem convex_measure_eq_lem_5302 {t : ℝ≥0} (ht : t ≠ 0) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (t • x) (t • y) = (complex_analytic_eq_lem_698 x y).map fun z => (t : ℝ) • z :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_7182 ht, convex_measure_eq_lem_7182 ht,
      ← tendsto_eq_lem_66]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem convex_measure_le_lem_2218 (hm : mass_2 L = 1) : complex_analytic_eq_lem_698 (0 : FilteredRingGrading L) 0 = Measure.dirac 0 :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), convex_measure_ne_zero_lem_168, convex_measure_ne_zero_lem_168]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, CoreArithmeticExtendNs4.val_bot, Prod.le_def, ← hm, mass_2]
end FilteredRingGrading

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

instance (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) : IsProbabilityMeasure (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')) :=
  FilteredRingGrading.convex_measure_ne_zero_lem_198 (L := P.M.Sub Unit) P.rep.mass _ _

theorem convex_measure_eq_lem_3908 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (x.move g.1)) (P.F (x'.move g.1)) = FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x') := by
  obtain ⟨act, matrixLinearDef_900, step⟩ := P.rep.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 P.model P.gen
  refine FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [FilteredRingGrading.tendsto_eq_lem_66, ← step g x a hx, ← step g x' b hx']
  exact (matrixLinearDef_900 g Unit _).symm.trans (congrArg ConvexMeasureNs826.matrixLinearDef_900 ((act.hom g).matrix_linear_eq_lem_1646 _ _))

theorem convex_measure_eq_lem_7438 (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((x.IsSumEqPred c).tensorLiouvilleDef_6 w)) (P.F ((x'.IsSumEqPred c).tensorLiouvilleDef_6 w)) =
      (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
  rw [P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model ⟨_, hx.IsSumEqPred c⟩ ne, P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model ⟨_, hx'.IsSumEqPred c⟩ ne,
    FilteredRingGrading.convex_measure_eq_lem_5302 ne, hg x hx, hg x' hx', P.convex_measure_eq_lem_3908 ⟨I, hx⟩ ⟨I, hx'⟩]

theorem convex_measure_eq_of_disjoint_lem_22 {I' : Finset CombinatoricsGraphNs16} {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I')
    (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (x.add y)) (P.F (x'.add y')) =
      ((FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).prod (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset CombinatoricsGraphNs16} {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 A → ∀ a,
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact ConvexMeasureNs826.Indep.measurable_eq_lem_184 (P.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem convex_measure_eq_lem_6124 (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun k => (x.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k)))
        (P.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun k => (x'.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k))) =
      (Measure.pi fun _ : J => FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have lin_indep_submodule_disjoint_exists_lem : ∀ {k k'}, k ≠ k' → Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c k))) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1).symm
  have on : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 I → ∀ s : Finset J, (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun k => (z.IsSumEqPred (c k)).tensorLiouvilleDef_6 (w k)).ConvexMeasureNs1992
      (s.biUnion fun k => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c k))) := fun hz s =>
    ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 s _ _ (fun k _ => (hz.IsSumEqPred _).tensorLiouvilleDef_6 (hw k)) fun _ _ _ _ ne => lin_indep_submodule_disjoint_exists_lem ne
  induction s using Finset.induction_on with
  | empty =>
    rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, P.rep.zero,
      FilteredRingGrading.convex_measure_le_lem_2218 (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, sum_mem_lem_410 _ w hk, ← ih, ← P.convex_measure_eq_lem_7438 hx hx' (c k) (hw k)]
    exact P.convex_measure_eq_of_disjoint_lem_22 ((hx.IsSumEqPred _).tensorLiouvilleDef_6 (hw k)) ((hx'.IsSumEqPred _).tensorLiouvilleDef_6 (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => lin_indep_submodule_disjoint_exists_lem fun e => hk (e ▸ hk'))
end ConvexMeasureNs1644

theorem ConvexMeasureNs1854.convex_measure_eq_lem_3624 (W : ConvexMeasureNs1854) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) :
    W.MatrixLinearNs98 x = ConvexMeasureNs406.core_arithmetic_prop_lem_8 Finset.univ fun c : W.s => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c) := by
  funext t
  simp only [ConvexMeasureNs1854.MatrixLinearNs98, ConvexMeasureNs406.core_arithmetic_prop_lem_8, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c) t,
    Finset.inf_attach W.s fun c => (x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c) t]

end PlacedTensorLiouville
