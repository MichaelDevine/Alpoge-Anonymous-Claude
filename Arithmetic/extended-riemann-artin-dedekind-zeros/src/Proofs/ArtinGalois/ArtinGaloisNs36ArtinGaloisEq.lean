module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
import Proofs.ArtinGalois.QuantitativeAbsEq290
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem artin_galois_eq_lem_2438 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : core_arithmetic_prop_lem_1546 Finset.univ (y ∘ e) = core_arithmetic_prop_lem_1546 Finset.univ y := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.core_arithmetic_eq_lem_5520 e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => h_step_hyp_17542 (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem sum_mem_lem_1902 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hy' : ∀ i, ConvexMeasureConeNs14 (y' i))
    (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) (hf' : ∀ i, ConvexMeasureConeNs2 (X i) (y' i)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ y') = ∑ i, tensorLiouvilleDef_126 (y i) (y' i) := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨-, -, hip, -⟩ := sum_eq_lem_2354 (W := w.W) (Z' := fun _ : towerBound => ()) hI
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hI.1)) (fun i => AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2466.abs_eq_lem_290 w.toConvexMeasureReductionNs (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)
  simpa [tensorLiouvilleDef_126] using hip


theorem sum_eq_lem_1434 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hy' : ∀ i, ConvexMeasureConeNs14 (y' i))
    (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) (hf' : ∀ i, ConvexMeasureConeNs2 (X i) (y' i)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  AnalyticZeroFree.Field.Quantitative.sum_eq_lem_2044 w.toConvexMeasureReductionNs (convex_measure_iff_lem_316.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end ArtinDedekindLSeries.ArtinGaloisNs36
