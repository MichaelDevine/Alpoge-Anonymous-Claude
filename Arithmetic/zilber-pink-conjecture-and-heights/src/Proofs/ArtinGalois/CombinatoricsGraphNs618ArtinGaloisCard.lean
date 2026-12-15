module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_of_card_lem_58 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs14 (w.artinGaloisDef_1486 injSumDef_2 J γ X) := by
  have hC := w.toConvexMeasureReductionNs.toExt.convex_measure_prop_lem_88
  have h0 : ConvexMeasureConeNs14 (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, ConvexMeasureConeNs14 x) → ConvexMeasureConeNs14 (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold CombinatoricsGraphNs232.artinGaloisDef_1486 core_arithmetic_prop_lem_1546
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).coreArithmeticDef_824 X hX
  next => exact h0

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
