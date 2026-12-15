module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1894ConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_prop_of_card_zmod_lem_34 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)} (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {CoreArithmeticNs1920 : AbsAbsStruct r}
    (h_step_hyp_15548 : IsConvexMeasureEqPred56 n CoreArithmeticNs1920) (h_step_hyp_33158 : ∀ i j μ, μ ∈ IsAbsLePred30 L.a → convexMeasureDef_196 r L.a L.b L.c i j μ ≤ CoreArithmeticNs1920 i j μ)
    (h_ne_zero_hyp_806 : ∀ i j μ, μ ∉ IsAbsLePred30 L.a → CoreArithmeticNs1920 i j μ = CoreArithmeticNs1920 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_hyp_7346 : ∀ j μ, μ ∉ IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ CoreArithmeticNs1920 0 j μ) (s : Node2) :
    dist (zmodDef_202 S L r N ℓ (fun _ => 0) Z s ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s)
        (zmodDef_202 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s) ≤ 2 * √(core_arithmetic_le_lem_5138 p r n) := by
  obtain ⟨u, h₁, h₂⟩ := convex_measure_eq_of_card_zmod_lem_4 (S := S) hW hn hp hrp L hN ℓ hℓ h_step_hyp_56712 hB s
  have e := convex_measure_prop_of_zmod_lem_58 (S := S) (N := N) hW hn hp hrp L h_step_hyp_56712 hB h_step_hyp_15548 h_step_hyp_33158 h_ne_zero_hyp_806 hc₀ h_step_hyp_7346 s u
  have k₁ : dist (zmodDef_202 S L r N ℓ (fun _ => 0) Z s)
      (zmodDef_216 S L B Z s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ≤ √(core_arithmetic_le_lem_5138 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (zmodDef_202 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (zmodDef_216 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ≤ √(core_arithmetic_le_lem_5138 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have core_arithmetic_prop_lem_852 : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using convex_measure_eq_lem_7224 x y x' y
  calc _ ≤ dist (zmodDef_202 S L r N ℓ (fun _ => 0) Z s ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s)
          ((zmodDef_216 S L B Z s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s) +
        dist ((zmodDef_216 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ⊞₂
            IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s)
          (zmodDef_202 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(core_arithmetic_le_lem_5138 p r n) + √(core_arithmetic_le_lem_5138 p r n) := by
        gcongr
        · exact (core_arithmetic_prop_lem_852 _ _ _).trans k₁
        · exact (core_arithmetic_prop_lem_852 _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(core_arithmetic_le_lem_5138 p r n) := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1488
