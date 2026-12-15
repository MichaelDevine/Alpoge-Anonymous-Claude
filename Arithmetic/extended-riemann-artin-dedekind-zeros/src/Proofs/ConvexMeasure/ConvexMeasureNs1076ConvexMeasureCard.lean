module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ConvexMeasure842
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502
public import Proofs.ConvexMeasure.ConeSumLeZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_prop_of_card_zmod_lem_36 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Δ : Type} {Z' : towerBound → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (h_eq_hyp_5036 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ IsAbsLePred30 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : Node2) :
    primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂ zmodDef_6 p N y (s.IsSubmoduleIffPred p)) := by
  have hK : IsConvexMeasureEqPred56 n (convexMeasureDef_196 r L.a L.b L.c) := convex_measure_eq_lem_4230 L
  have hb : AnalyticZeroFree.ConvexMeasureNs1910 n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.val_fld_794
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.prop_fld_1900.trans hm')⟩
  have hc : AnalyticZeroFree.ConvexMeasureNs1910 n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.val_fld_3512
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.prop_fld_1900.trans hm')⟩
  have hX : IsConvexMeasureEqPred56 n (L.a • coreArithmeticDef_1914 r L.b L.c) := ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1502 L.a hb hc
  have h1 := ConvexMeasureNs1362.convex_measure_le_of_card_zmod_lem_6 S hW hn hp hrp L hN ℓ hℓ hy IsConvexMeasureExistsPred82 h_eq_hyp_5036 s
  have hT : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) ^ 2 =
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_1360 S hK hK IsConvexMeasureExistsPred82 s
  have h2 := AnalyticZeroFree.Cone.sum_le_of_zmod_lem_14 N y (fun v => IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v)) (s.IsSubmoduleIffPred p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (y w) (IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [convex_measure_eq_lem_500]
      exact convex_measure_eq_zero_lem_192 h_eq_hyp_5036 (abs_eq_lem_548 S hX IsConvexMeasureExistsPred82 (ℓ v)) (abs_eq_lem_228 S hX IsConvexMeasureExistsPred82 (ℓ v)) (hy w hw)
  have val_fld_5684 : (fun v => y v ⊞₂ IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v)) =
      fun v => IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => convex_measure_eq_lem_5090 _ _
  rw [h0, add_zero, val_fld_5684] at h2
  have h3 : tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ y Z s) (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) = tensorLiouvilleDef_126 (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) (zmodDef_202 S L r N ℓ y Z s) :=
    convex_measure_eq_lem_500 _ _
  have h4 := convex_measure_le_lem_3684 (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) (zmodDef_6 p N y (s.IsSubmoduleIffPred p))
  unfold zmodDef_202 at h1 h3 h4 ⊢
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076
