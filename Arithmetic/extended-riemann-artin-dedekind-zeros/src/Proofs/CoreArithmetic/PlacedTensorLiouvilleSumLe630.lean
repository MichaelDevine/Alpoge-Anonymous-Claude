module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48Part2
import Proofs.CoreArithmetic.ConvexMeasureNs30CoreArithmeticNe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : LogPlacedTensorCost P} {O : TensorLiouvilleNs156} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem LogPlacedTensorCost.sum_le_lem_630 {P Z Ω : Type} [Fintype Ω] (F : LogPlacedTensorCost P) (O : TensorLiouvilleNs156)
    (hF : F.TensorLiouvilleNs16 O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.TensorLiouvilleNs16 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := CoreArithmeticNs144.tensor_liouville_le_of_sum_lem_2 F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : CoreArithmeticNs144.TensorLiouvilleFiniteNs w fun H => H.TensorLiouvilleNs16 O :=
      ⟨fun f h => h.tensorLiouvilleDef_10 f,
        fun F' σ' hF' => CoreArithmeticNs1896.ConvexMeasureNs30.tensor_liouville_le_of_sum_lem_4 ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.tensor_liouville_iff_of_ideal_lem F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end PlacedTensorLiouville
