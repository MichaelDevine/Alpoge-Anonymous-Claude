module
public import Proofs.MatrixLinear.MatrixLinearNs370SeqConvexMeasureSeq
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Cone.CoreArithmeticNs1798
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_20714 {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) :
    ∃ artinGaloisDef_162 : ℕ → towerBound → Γ, artinGaloisDef_162 0 = E ∧ ConvexMeasureNs344.ConvexMeasureSeqNs artinGaloisDef_162 := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset CombinatoricsGraphNs16 => ConvexMeasureNs1308.disjoint_exists_lem_58 Γ I
  choose F J hdisj hunif h_lin_indep_not_hyp using fr
  let acc : ℕ → Finset CombinatoricsGraphNs16 := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let artinGaloisDef_162 : ℕ → towerBound → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset CombinatoricsGraphNs16 := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (artinGaloisDef_162 k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact h_lin_indep_not_hyp (acc k)
  have hu : ∀ k, MatrixLinearNs1134 (artinGaloisDef_162 k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨artinGaloisDef_162, rfl, ?_⟩
  intro σ _ _ i
  refine convex_measure_iff_lem_316.2 ⟨fun α => hu (i α),
    CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end AnalyticZeroFree.Cone.CoreArithmeticNs1798
