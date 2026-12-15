module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48
import Proofs.CoreArithmetic.ConvexMeasureNs30CoreArithmeticEq

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : LogPlacedTensorCost P} {O : TensorLiouvilleNs156} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem LogPlacedTensorCost.TensorLiouvilleNs16.sum_le_lem_474 (hF : F.TensorLiouvilleNs16 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.TensorLiouvilleNs16 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact CoreArithmeticNs1896.ConvexMeasureNs30.tensor_liouville_le_of_sum_lem_4 ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem LogPlacedTensorCost.sum_le_lem_630 {P Z Ω : Type} [Fintype Ω] (F : LogPlacedTensorCost P) (O : TensorLiouvilleNs156) (hF : F.TensorLiouvilleNs16 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.TensorLiouvilleNs16 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (CoreArithmeticNs144.tensor_liouville_le_of_sum_lem_2 F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : CoreArithmeticNs144.TensorLiouvilleFiniteNs w fun G => G.TensorLiouvilleNs16 O :=
    ⟨fun f h => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 h f, fun F σ h => LogPlacedTensorCost.TensorLiouvilleNs16.sum_le_lem_474 h hw hw1 σ⟩
  exact (fin.tensor_liouville_iff_of_ideal_lem F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end PlacedTensorLiouville
