module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem val_ne_lem_10 {Γ Δ : Type} {W₀ : towerBound → Γ} {Z : towerBound → Δ} {I₀ J₀ : Finset CombinatoricsGraphNs16}
    (h_step_hyp_44304 : DependsOn W₀ (I₀ : Set CombinatoricsGraphNs16)) (h_step_hyp_49800 : DependsOn Z (J₀ : Set CombinatoricsGraphNs16)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : IsConvexMeasureExistsPred128 y) (hf : IsConvexMeasureExistsPred128 f) (hS : IsConvexMeasureExistsPred128 S) :
    ∃ (g g' : convexMeasureDef_312) (I J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ convex_measure_eq_lem_1760 g W₀ = W₀ ∧ convex_measure_eq_lem_1760 g' Z = Z ∧
      ConvexMeasureConeNs26 I (g • y) ∧ ConvexMeasureConeNs26 I (g • f) ∧ ConvexMeasureConeNs26 J (g' • S) := by
  classical
  obtain ⟨PolynomialRingsNs1468, h_step_hyp_10820⟩ := hy
  obtain ⟨MvpolyPolyStruct378, hKf⟩ := hf
  obtain ⟨CoreArithmeticNs1442, h_step_hyp_52528⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := disjoint_exists_lem_6 ((PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := disjoint_exists_lem_6 (CoreArithmeticNs1442 \ J₀) (J₀ ∪ ((PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) ∩ I₀ ∪ I₁))
  have hK : (PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) ∩ I₀ ∪ (PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) \ I₀ = PolynomialRingsNs1468 ∪ MvpolyPolyStruct378 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_eq_hyp_5440 : CoreArithmeticNs1442 ∩ J₀ ∪ CoreArithmeticNs1442 \ J₀ = CoreArithmeticNs1442 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) ∩ I₀) ((PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (CoreArithmeticNs1442 ∩ J₀) (CoreArithmeticNs1442 \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (PolynomialRingsNs1468 ∪ MvpolyPolyStruct378) ∩ I₀ ∪ I₁, CoreArithmeticNs1442 ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg.renaming.1 ?_ h_step_hyp_44304
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg'.renaming.1 ?_ h_step_hyp_49800
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (h_step_hyp_10820.mono (by rw [hK]; exact Finset.subset_union_left)).convex_measure_eq_lem_6174 hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).convex_measure_eq_lem_6174 hg hd
  · exact (h_step_hyp_52528.mono h_eq_hyp_5440.symm.le).convex_measure_eq_lem_6174 hg' hd'

theorem artin_galois_mem_lem_1204 {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : convexMeasureDef_312) : h.IsRat (g • y) R B := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact hy.matrix_linear_eq_lem_120 g

theorem artin_galois_eq_lem_9502 (ν : h.ConvexMeasureNs) (t : CoreArithmeticNs226 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.norm_iff_lem p).nu_2 (t p))
    (g : convexMeasureDef_312) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) :
    h.logSumDef_14 ν (g • y) = h.logSumDef_14 ν y := by
  have hs : ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.norm_iff_lem p).nu_2 (t p)) = (h.norm_iff_lem p).nu_2 (t p) := by
      rw [← ConvexMeasureReductionNs.artin_galois_eq_lem_2948, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hg p hp]
    have hb : (h.norm_iff_lem p).b (g • y) (ν.n p) = (h.norm_iff_lem p).b y (ν.n p) := by
      rw [ht p hp, ConvexMeasureNs210.convex_measure_eq_lem_14]
      conv_lhs => rw [← key]
      exact ConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 h p g y _
    rw [hb]
  have hh : h.height_2 (g • y) = h.height_2 y := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact h.toExt.convex_measure_eq_lem_6412 g hy
  unfold ConvexMeasureReductionNs.logSumDef_14
  rw [hh, hs]

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
