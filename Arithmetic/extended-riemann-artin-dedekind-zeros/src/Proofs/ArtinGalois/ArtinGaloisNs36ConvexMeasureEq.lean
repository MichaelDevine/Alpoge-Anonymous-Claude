module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
import Proofs.ArtinGalois.QuantitativeAbsEq290
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.CoreArithmetic.ConvexMeasureNs182SpaceCoreArithmeticMemPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem convex_measure_eq_lem_5106 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : core_arithmetic_prop_lem_1546 (insert i s) y = y i ⊞₂ core_arithmetic_prop_lem_1546 s y := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold core_arithmetic_prop_lem_1546
  rw [ConvexMeasureNs182.core_arithmetic_eq_lem_2768 hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact h_step_hyp_17542 j)]
  rfl

theorem artin_galois_eq_lem_3760 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i))
    (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    core_arithmetic_prop_lem_1546 Finset.univ y = y none ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => y (some i) := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, convex_measure_eq_lem_5106 hX y hy hf (by simp), CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hK Function.Embedding.some
    (fun i _ => h_step_hyp_17542 _)]
  rfl

theorem artin_galois_eq_lem_5210 {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    core_arithmetic_prop_lem_1546 Finset.univ y = (core_arithmetic_prop_lem_1546 Finset.univ fun i => y (Sum.inl i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => y (Sum.inr i) := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (h_step_hyp_17542 a) _ ih
  have h_step_hyp_26984 : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (CoreArithmeticNs3666.CoreArithmeticNs488.convex_measure_eq_lem_18 hK (h_step_hyp_17542 a) (hmem l) hB).symm
  have h_step_hyp_4030 : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold core_arithmetic_prop_lem_1546
  rw [ConvexMeasureNs182.core_arithmetic_eq_lem_2768 hK (List.Perm.map y h_step_hyp_4030)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact h_step_hyp_17542 j)]
  rw [List.map_append, List.foldr_append, h_step_hyp_26984 _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem artin_galois_prop_lem_1354 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ y) := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  haveI := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨hN, -, -, -⟩ := sum_eq_lem_2354 (W := w.W) (Z' := fun _ : towerBound => ()) hI
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hI.1)) (fun i => AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2466.abs_eq_lem_290 w.toConvexMeasureReductionNs (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)
  exact hN

theorem artin_galois_eq_lem_2052 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    ConvexMeasureConeNs2 (fun o i => X i o) (core_arithmetic_prop_lem_1546 Finset.univ y) := by
  intro g hg
  rw [abs_eq_lem_178]
  refine convex_measure_eq_lem_5068 fun i _ => ?_
  have key : convex_measure_eq_lem_1760 g (X i) = X i :=
    congrArg (fun W : towerBound → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end ArtinDedekindLSeries.ArtinGaloisNs36
