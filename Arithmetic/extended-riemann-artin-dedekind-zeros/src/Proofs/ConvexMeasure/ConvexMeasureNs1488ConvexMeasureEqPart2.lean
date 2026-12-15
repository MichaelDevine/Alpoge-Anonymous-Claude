module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488Zmod216

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_of_card_zmod_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)} (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) (s : Node2) :
    ∃ u : ℕ → Node2,
      dist (zmodDef_202 S L r N ℓ (fun _ => 0) Z s)
          (zmodDef_216 S L B Z s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ^ 2 ≤ core_arithmetic_le_lem_5138 p r n ∧
      dist (zmodDef_202 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (zmodDef_216 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ^ 2 ≤ core_arithmetic_le_lem_5138 p r n := by
  obtain ⟨u, hu⟩ := zmod_le_of_card_lem_4 S hW hn hp hrp L hN ℓ hℓ hB s
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E := Z) (E' := Z₁) h_step_hyp_56712
  have h_le_hyp_12500 : MatrixLinearNs1134 (fun ω => Z ω + Z₁ ω) := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (E := Z) (E' := Z₁) h_step_hyp_56712 id)
  exact ⟨u, hu Z IsConvexMeasureExistsPred82, hu _ h_le_hyp_12500⟩

end ArtinDedekindLSeries.ConvexMeasureNs1488
