module

public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2950
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem artin_galois_prop_lem_1966 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (i : ν) : MatrixLinearNs1134 (X i) :=
  (convex_measure_iff_lem_316.mp hX).1 i

theorem artin_galois_eq_lem_3760 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i))
    (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    core_arithmetic_prop_lem_1546 Finset.univ y = y none ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun i => y (some i)) :=
  ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 hX y hy hf

theorem artin_galois_eq_zero_lem_572 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, ConvexMeasureConeNs14 (y i))
    (hy' : ∀ i, ConvexMeasureConeNs14 (y' i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) (hf' : ∀ i, ConvexMeasureConeNs2 (X i) (y' i)) :
    tensorLiouvilleDef_126 (y none) (core_arithmetic_prop_lem_1546 Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : ConvexMeasureConeNs14 (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have h_step_hyp_32366 : ∀ i, ConvexMeasureConeNs14 (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have h_eq_hyp_8940 : ∀ i, ConvexMeasureConeNs14 (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, ConvexMeasureConeNs2 (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => convex_measure_eq_zero_lem_972 g
  have h_step_hyp_55970 : ∀ i, ConvexMeasureConeNs2 (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => convex_measure_eq_zero_lem_972 g
    · exact hf' (some j)
  have hb : core_arithmetic_prop_lem_1546 Finset.univ u = y none :=
    ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : core_arithmetic_prop_lem_1546 Finset.univ u' = core_arithmetic_prop_lem_1546 Finset.univ fun i => y' (some i) := by
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 hX u' h_eq_hyp_8940 h_step_hyp_55970]
    show (0 : w.W.M.F) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun i => y' (some i)) = _
    simp
  have key := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX u u' h_step_hyp_32366 h_eq_hyp_8940 huf h_step_hyp_55970
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show tensorLiouvilleDef_126 (y none) 0 = 0
    simp
  · show tensorLiouvilleDef_126 0 (y' (some j)) = 0
    simp

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2950

end
