module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1488CombinatoricsGraphZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasure38
public import Proofs.ConvexMeasure.ConvexMeasureNs1488SumLeCard
public import Proofs.ConvexMeasure.MatrixLinearNs760ConvexMeasureCoprime
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem zmod_mem_of_card_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B)
    {e : ℕ} (he : Odd e) (s : Node2) :
    ∃ u : Node2, ∀ (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : towerBound → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) → MatrixLinearNs1134 Z → Indep Z Z' →
      norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z u) ^ 2 ≤
        tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, coreArithmeticDef_2740⟩ := sum_zmod_ne_zero_of_coprime_card_lem N hN he
  obtain ⟨t, ht⟩ := coreArithmeticDef_2740 s
  refine ⟨t, fun Z Δ Z' y hy IsConvexMeasureExistsPred82 h_eq_hyp_5036 => ?_⟩
  have hK : IsConvexMeasureEqPred56 n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L hB.1 e
  have hKI : IsConvexMeasureLePred148 p (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := (convex_measure_eq_zero_lem_722 L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => convex_measure_eq_zero_lem_722 L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have h_supp_sum_mem_hyp_8 : ∀ v, ConvexMeasureNs956 (u v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ N
    · simp only [hu, if_pos core_arithmetic_eq_lem_15176]
      exact (hy v core_arithmetic_eq_lem_15176).convex_measure_eq_lem_7594 h_eq_hyp_5036.2.1
    · simp only [hu, if_neg core_arithmetic_eq_lem_15176]
      exact (PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 (X := W.M.F) Z').convex_measure_eq_lem_7594 h_eq_hyp_5036.2.1
  have key := MatrixLinearNs760.convex_measure_prop_of_coprime_zmod_lem S hW hn IsConvexMeasureExistsPred82 hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b) (fun v => IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u h_supp_sum_mem_hyp_8 s t ht
  have hsum := sum_le_of_card_lem_28 L hB hrp he N hN c (natDegDef_16 f g) hcd
  have hT : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z t) ^ 2 =
      primeSumPrimeDef p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_1360 S hK hK IsConvexMeasureExistsPred82 t
  have val_fld_5684 : zmodDef_202 S L r N ℓ y Z s = zmodDef_6 p N (fun v =>
      IsAbsZmodPropPred8 S n (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        IsAbsZmodPropPred8 S n (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.IsSubmoduleIffPred p) := by
    unfold zmodDef_202
    refine convex_measure_eq_lem_7684 (fun v core_arithmetic_eq_lem_15176 => ?_) _
    rw [← convex_measure_eq_lem_5826 S (hP v).1 (hP v).2.1 IsConvexMeasureExistsPred82, (hP v).2.2.2.2.1]
    simp only [hu, if_pos core_arithmetic_eq_lem_15176]
  rw [hT, val_fld_5684]
  exact le_trans hsum key

end ArtinDedekindLSeries.ConvexMeasureNs1488
