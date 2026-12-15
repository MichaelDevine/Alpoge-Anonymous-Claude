module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692

variable {I : Finset matrixDef_658} {j : ℕ} {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}

theorem combinatorics_graph_eq_lem_1986 (x : ConvexMeasureNs406 matrixDef_658) : matrix_linear_exists_lem_284 (x.move g) = matrix_linear_exists_lem_284 x := by
  have h : CombinatoricsGraphNs1042 (x.move g) = CombinatoricsGraphNs1042 x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).injective.eq_iff)
  rw [matrix_linear_exists_lem_284, matrix_linear_exists_lem_284, h]

private theorem combinatorics_graph_eq_lem_5322 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : CMFieldProperties I j ≃ CMFieldProperties I j}
  (he : ∀ (Y : ConvexMeasureNs106 matrixDef_658) ω ω', (e ω).convexMeasureDef_462 (Y.move g) = (e ω').convexMeasureDef_462 (Y.move g) ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y)
include he

theorem combinatorics_graph_eq_lem_5924 (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 (Y.move g) I j = logDef_70 Y I j := by
  rw [logDef_70, logDef_70, ← combinatorics_graph_eq_lem_5322 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem combinatorics_graph_eq_lem_4548 (x : ConvexMeasureNs406 matrixDef_658) : integralDef_22 (x.move g) I j = integralDef_22 x I j := by
  simp only [integralDef_22, ConvexMeasureNs406.move, combinatorics_graph_eq_lem_5924 he]

theorem combinatorics_graph_eq_lem_4052 (x : ConvexMeasureNs406 matrixDef_658) : ((tensorLiouvilleDef_174 I j (x.move g)).tensorLiouvilleDef_10 e).Eqv (tensorLiouvilleDef_174 I j x) := by
  have hw : ((tensorLiouvilleDef_180 I j (x.move g) (matrix_linear_exists_lem_284 x)).tensorLiouvilleDef_10 e).polynomial_rings_lt_lem_158 = (tensorLiouvilleDef_180 I j x (matrix_linear_exists_lem_284 x)).polynomial_rings_lt_lem_158 :=
    congrArg Neg.neg (combinatorics_graph_eq_lem_4548 he x)
  rw [tensorLiouvilleDef_174, tensorLiouvilleDef_174, combinatorics_graph_eq_lem_1986]
  refine ⟨TensorLiouvilleNs164.core_arithmetic_prop_lem_2426 ((TensorLiouvilleNs164.tensor_liouville_eq_lem_450 ..).tensorLiouvilleDef_10 e) (TensorLiouvilleNs164.tensor_liouville_eq_lem_450 ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    TensorLiouvilleNs164.core_arithmetic_prop_lem_2426 (TensorLiouvilleNs164.tensor_liouville_eq_lem_450 ..) ((TensorLiouvilleNs164.tensor_liouville_eq_lem_450 ..).tensorLiouvilleDef_10 e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692
