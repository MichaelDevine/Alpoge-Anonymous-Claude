module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692

variable {I : Finset matrixDef_658} {j : ℕ} {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}

theorem combinatorics_graph_eq_lem_1986 (x : ConvexMeasureNs406 matrixDef_658) : matrix_linear_exists_lem_284 (x.move g) = matrix_linear_exists_lem_284 x := by
  have hi : Function.Injective (ConvexMeasureNs106.move g) := (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).injective
  have h : CombinatoricsGraphNs1042 (x.move g) = CombinatoricsGraphNs1042 x := funext fun E => by
    simp only [CombinatoricsGraphNs1042, ConvexMeasureNs406.move, hi.eq_iff]
  unfold matrix_linear_exists_lem_284; rw [h]

private theorem combinatorics_graph_eq_lem_5322 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : CMFieldProperties I j ≃ CMFieldProperties I j}
  (he : ∀ (Y : ConvexMeasureNs106 matrixDef_658) ω ω', (e ω).convexMeasureDef_462 (Y.move g) = (e ω').convexMeasureDef_462 (Y.move g) ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y)
include he

theorem combinatorics_graph_eq_lem_5924 (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 (Y.move g) I j = logDef_70 Y I j := by
  have h : univ.image (CMFieldProperties.convexMeasureDef_462 (Y.move g) ∘ e) = univ.image (CMFieldProperties.convexMeasureDef_462 (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [logDef_70, logDef_70, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (combinatorics_graph_eq_lem_5322 (he Y))

theorem combinatorics_graph_eq_lem_4052 (x : ConvexMeasureNs406 matrixDef_658) : ((tensorLiouvilleDef_174 I j (x.move g)).tensorLiouvilleDef_10 e).Eqv (tensorLiouvilleDef_174 I j x) := by
  have hw : integralDef_22 (x.move g) I j = integralDef_22 x I j := by simp only [integralDef_22, ConvexMeasureNs406.move, combinatorics_graph_eq_lem_5924 he]
  have hb := combinatorics_graph_eq_lem_1986 (g := g) x
  have d₁ := (TensorLiouvilleNs164.tensor_liouville_eq_lem_450 I j (x.move g) (matrix_linear_exists_lem_284 (x.move g))).tensorLiouvilleDef_10 e
  have d₂ := TensorLiouvilleNs164.tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)
  refine ⟨TensorLiouvilleNs164.core_arithmetic_prop_lem_2426 d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    TensorLiouvilleNs164.core_arithmetic_prop_lem_2426 d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692
