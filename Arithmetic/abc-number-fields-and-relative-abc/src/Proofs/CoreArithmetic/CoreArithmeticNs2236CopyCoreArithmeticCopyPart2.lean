import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosed2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1040DisjointExists38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.CoreArithmeticNs2236
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs48

section Copy
variable {K : Type} [Field K]

def CoreArithmeticCopyNs (A : ConvexMeasureNs210 K) (I : Finset CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) ι S

theorem CoreArithmeticCopyNs.mono {A : ConvexMeasureNs210 K} {I J : Finset CombinatoricsGraphNs16} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : CoreArithmeticCopyNs A I S) (le : I ⊆ J) : CoreArithmeticCopyNs A J S :=
  CoreArithmeticNs170.ConvexMeasureNs104.mono (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) (𝒱 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.convex_measure_eq_lem_60 le, e⟩) h

theorem core_arithmetic_exists_lem_194 {A : ConvexMeasureNs210 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    ∃ I, CoreArithmeticCopyNs A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, CoreArithmeticCopyNs A I S) →
      (∃ I, CoreArithmeticCopyNs A I T) →
      ∃ I, CoreArithmeticCopyNs A I S ∧ CoreArithmeticCopyNs A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem disjoint_exists_lem_32 (A : ConvexMeasureNs210 K) (prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (IsCombinatoricsGraphIffPred16 : ∀ a, A.ConvexMeasureNs104 (y.step a)) (mean : y.integrable_integral_eq_of_tendsto_lem = 0)
    (N : Finset CombinatoricsGraphNs16) :
    ∃ (g : PlacedTensorLiouville.SchemesCurvesNs400 CombinatoricsGraphNs16) (I I' : Finset CombinatoricsGraphNs16), N ⊆ I ∧ Disjoint I I' ∧ (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I' ∧
      dist y (A.matrix_linear_eq_lem_120 g y) ^ 2 = 2 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ^ 2 := by
  choose! J matrix_eq_zero_lem_168 using fun (S : A.M.Sub Unit) (hS : A.ConvexMeasureNs104 S) => core_arithmetic_exists_lem_194 hS
  obtain ⟨I', g, hd, -, h_step_hyp_47612, h_ne_zero_hyp_1162⟩ := CombinatoricsGraphNs1040.disjoint_exists_lem_38 (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, CoreArithmeticCopyNs A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (matrix_eq_zero_lem_168 _ (IsCombinatoricsGraphIffPred16 a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have val_fld_6358 : ∀ a, CoreArithmeticCopyNs A I' ((A.matrix_linear_eq_lem_120 g y).step a) := fun a =>
    (A.act.hom g).abs_sum_exists_of_deg_lem (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_step_hyp_47612 h_ne_zero_hyp_1162, e ▸ A.core_arithmetic_eq_lem_21950 g x b hx⟩) (on a)
  have zero : ∀ I a, CoreArithmeticCopyNs A I ((0 : A.M.F).step a) := fun I a => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    exacts [CoreArithmeticNs170.ConvexMeasureNs104.top _, CoreArithmeticNs170.ConvexMeasureNs104.bot _]
  have log_eventually_lem_8 := ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) A.mass on
      (zero _)
    (zero _) val_fld_6358 (mean.trans FilteredRingGrading.convex_measure_eq_zero_lem_854.symm)
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, dist_comm 0, ← CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← convex_measure_eq_zero_lem_266 (A.matrix_linear_eq_lem_120 g y), A.convex_measure_eq_lem_6266,
      convex_measure_eq_zero_lem_266] at log_eventually_lem_8
  exact ⟨g, _, I', Finset.subset_union_right, hd, h_step_hyp_47612, log_eventually_lem_8.trans (two_mul _).symm⟩

end Copy

theorem convex_measure_prop_lem_880 {Γ : Type} {g : SchemesCurvesNs400} {I I' N : Finset CombinatoricsGraphNs16} (hN : N ⊆ I)
    (mv : (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I') (E : towerBound → Γ) (hE : DependsOn E (N : Set CombinatoricsGraphNs16)) :
    DependsOn (convex_measure_eq_lem_1760 g E) (I' : Set CombinatoricsGraphNs16) := by
  intro ω ω' e
  have h1 : (coreArithmeticDef_826 I') ω ω' := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem core_arithmetic_eq_lem_24060 : IsDisjointExistsPred10 := by
  intro A y hy N
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have core_arithmetic_le_lem_5908 : (Set.range y.matrix_linear_eq_lem_3254.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.integrable_integral_eq_of_tendsto_lem, rfl⟩)
  have words' : ∀ a, A.toConvexMeasureNs210.ConvexMeasureNs104 (y.matrix_linear_eq_lem_3254.step a) := fun a => hy.2 (a - -y.integrable_integral_eq_of_tendsto_lem)
  obtain ⟨g, I, I', hN, hd, mv, log_eventually_lem_8⟩ :=
    disjoint_exists_lem_32 A.toConvexMeasureNs210 A.prod core_arithmetic_le_lem_5908 words' (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => convex_measure_prop_lem_880 hN mv E hE⟩
  have convex_measure_eq_lem_3866 : (A.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = A.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 := by
    show (A.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(A.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem) = A.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))
    rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6816, A.toConvexMeasureNs210.convex_measure_eq_lem_1200]
  show dist y (A.matrix_linear_eq_lem_120 g y) ^ 2 = 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2
  rw [FilteredRingGrading.convex_measure_le_lem_2794 hm, convex_measure_eq_lem_3866, A.toConvexMeasureNs210.convex_measure_eq_lem_6816, sub_self, zero_pow two_ne_zero, add_zero]
  exact log_eventually_lem_8

theorem core_arithmetic_eq_lem_1556 : IsCoreArithmeticEqPred590 := fun _ _ => core_arithmetic_eq_lem_24060

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.CoreArithmeticNs2236
