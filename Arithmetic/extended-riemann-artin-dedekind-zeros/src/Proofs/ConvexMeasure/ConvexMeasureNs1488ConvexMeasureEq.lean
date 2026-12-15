module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1076SumEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs1076ConvexMeasureCard
public import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmeticZmodPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_lem_2644 (L : ConvexMeasureStruct52 p n) :
    L.a • coreArithmeticDef_1914 r L.b L.c = primeZmodDef_50 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem convex_measure_prop_of_card_zmod_lem_28 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Δ : Type} {Z' : towerBound → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (h_eq_hyp_5036 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ IsAbsLePred30 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : Node2) :
    dist (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂ zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 ≤
      core_arithmetic_le_lem_5138 p r n := by
  have hK := ConvexMeasureNs1076.convex_measure_eq_lem_4230 (r := r) L
  have hnorm : norm_integral_eq_of_measurable_lem (zmodDef_202 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 := by
    have h := convex_measure_eq_of_zmod_lem_270 S hW hn IsConvexMeasureExistsPred82 h_eq_hyp_5036 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 L.val_fld_794 L.prop_fld_1900 L.a)
      (fun _ => ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 L.val_fld_3512 L.prop_fld_1900 L.a) ℓ hℓ hy (s.IsSubmoduleIffPred p)
    rw [zmodDef_202, convex_measure_eq_lem_2644]
    exact h
  have hfix : ConvexMeasureConeNs2 Z' (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) := PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_prop_of_zmod_lem_40 hy _
  have h0 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) = 0 :=
    convex_measure_eq_zero_lem_192 h_eq_hyp_5036 (abs_eq_lem_548 S hK IsConvexMeasureExistsPred82 s) (abs_eq_lem_228 S hK IsConvexMeasureExistsPred82 s) hfix
  have hT : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) ^ 2 =
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_1360 S hK hK IsConvexMeasureExistsPred82 s
  have prod_prop_lem : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂ zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 =
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 := by
    rw [convex_measure_le_lem_3988, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - 2 * tensorLiouvilleDef_126 x x' := by
    intro x x'
    unfold tensorLiouvilleDef_126
    ring
  have hsum := ConvexMeasureNs1076.sum_le_of_card_zmod_lem (r := r) hp L hN hhi
  have mvpoly_poly_tot_deg_le_lem_206 := ConvexMeasureNs1076.convex_measure_prop_of_card_zmod_lem_36 S hW hn hp hrp L hN ℓ hℓ hy IsConvexMeasureExistsPred82 h_eq_hyp_5036 hhi s
  rw [hd]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488
