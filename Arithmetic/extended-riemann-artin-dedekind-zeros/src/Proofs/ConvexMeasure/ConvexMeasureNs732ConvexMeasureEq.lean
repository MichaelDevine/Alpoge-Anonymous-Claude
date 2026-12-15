module
public import Proofs.ConvexMeasure.ConvexMeasureNs732AbsSubset10
public import Proofs.ConvexMeasure.ConvexMeasureNs1488Zmod216
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs732

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_of_measurable_lem_120 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → Node2) (l : List ℕ) (hl : l.Nodup) :
    ConvexMeasureConeNs14 ((l.map fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine convex_measure_prop_of_measurable_lem_20 S hW IsConvexMeasureExistsPred82 (measurable_eq_lem_116 _ hB k)
      ⟨_, u k, ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L hB k, convex_measure_prop_lem_502 _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine convex_measure_eq_zero_lem_668 S _ (fun e => ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact convex_measure_eq_lem_4952 (disjoint_prop_lem_10 _ B hjk).subset_compl_right (convex_measure_prop_lem_502 _ _ _ _ j)

theorem convex_measure_prop_of_measurable_lem_6 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : Node2) (u : ℕ → Node2) : ConvexMeasureConeNs14 (zmodDef_216 S L B Z s u) ∧ ConvexMeasureConeNs2 Z (zmodDef_216 S L B Z s u) := by
  have h_step_hyp_49630 : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) :=
    convex_measure_eq_of_measurable_lem_120 S hW IsConvexMeasureExistsPred82 L hB u (convexMeasureDef_804 (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have h_step_hyp_38392 : ∀ J : Set ℝ, (∀ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, IsPrimePrimeLtPred6 L.a B e ⊆ J) →
      (core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) = 0 ∨
        AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) (core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) :=
    fun J matrix_eq_zero_lem_168 => convex_measure_eq_zero_lem_668 S _ (fun e => ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L hB e) u J (convexMeasureDef_804 (L.a : ℝ) L.lo).toList fun e he =>
      convex_measure_eq_lem_4952 (matrix_eq_zero_lem_168 e (Finset.mem_toList.1 he)) (convex_measure_prop_lem_502 _ _ _ _ e)
  have h_le_hyp_12520 : ∀ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, IsPrimePrimeLtPred6 L.a B e ⊆ (convexMeasureDef_88 L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [convexMeasureDef_88, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have h_mem_hyp_4030 : IsAbsLePred30 (L.a : ℝ) ⊆ (convexMeasureDef_88 L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [convexMeasureDef_88, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ∈ IsAbsZmodExistsPred2 S n Z (IsAbsLePred30 L.a) :=
    ⟨_, s, ConvexMeasureNs1362.measurable_eq_lem_96 L, convex_measure_eq_lem_3556 _ _ _, rfl⟩
  have hcst : IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s ∈ IsAbsZmodExistsPred2 S n Z (convexMeasureDef_88 L.a L.lo B) :=
    ⟨_, s, ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 L hB, convex_measure_eq_zero_lem_1054 _ _ _ _ _, rfl⟩
  have h1 := convex_measure_prop_of_measurable_lem_20 S hW IsConvexMeasureExistsPred82 (measurable_eq_lem_12 _) hhi
    (h_step_hyp_38392 _ fun e _ μ hμ => hμ.1.2) h_step_hyp_49630
  have hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z (convexMeasureDef_88 L.a L.lo B)ᶜ) (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂
      core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) := by
    have h_eq_hyp_8594 := convex_measure_mem_lem_226 S h_mem_hyp_4030 hhi
    rcases h_step_hyp_38392 _ h_le_hyp_12520 with h | h
    · rw [h, convex_measure_eq_lem_2852]
      exact AbsVariant4.pt h_eq_hyp_8594
    · exact AbsVariant4.box (AbsVariant4.pt h_eq_hyp_8594) h
  have h2 := convex_measure_prop_of_measurable_lem_20 S hW IsConvexMeasureExistsPred82 (measurable_prop_lem_10 _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold zmodDef_216
    rw [convex_measure_eq_lem_5090 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact convex_measure_mem_lem_420 (convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hy) (abs_eq_lem_228 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 L hB) IsConvexMeasureExistsPred82 s)

theorem convex_measure_eq_of_zmod_lem_294 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (g : convexMeasureDef_312) {E : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) (v : Node2) : g • IsAbsZmodPropPred8 S n a E v = IsAbsZmodPropPred8 S n a (convex_measure_eq_lem_1760 g E) v := by
  cases v with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun i => ha _)).eqv g E hE
  | some w => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 hE _)

theorem zmod_eq_of_measurable_lem_8 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B) (s : Node2) (u : ℕ → Node2) :
    Eqv fun Z : towerBound → Fin (r + 1) → ZMod (p ^ n) => zmodDef_216 S L B Z s u := by
  intro g E hE
  show g • zmodDef_216 S L B E s u = zmodDef_216 S L B (convex_measure_eq_lem_1760 g E) s u
  have hk : ∀ e v, g • IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) E v = IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (convex_measure_eq_lem_1760 g E) v :=
    fun e v => convex_measure_eq_of_zmod_lem_294 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L hB e) g hE v
  simp only [zmodDef_216, convex_measure_eq_lem_3814, abs_eq_lem_178, hk, convex_measure_eq_of_zmod_lem_294 S (ConvexMeasureNs1362.measurable_eq_lem_96 L) g hE,
    convex_measure_eq_of_zmod_lem_294 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 L hB) g hE]

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs732

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem zmod_eq_lem_1058 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) (s : Node2) (u : ℕ → Node2) :
    (∀ Z : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 Z → ConvexMeasureConeNs14 (zmodDef_216 S L B Z s u) ∧ ConvexMeasureConeNs2 Z (zmodDef_216 S L B Z s u)) ∧
      Eqv fun Z : towerBound → Fin (r + 1) → ZMod (p ^ n) => zmodDef_216 S L B Z s u :=
  ⟨fun _ IsConvexMeasureExistsPred82 => ConvexMeasureNs732.convex_measure_prop_of_measurable_lem_6 S hW IsConvexMeasureExistsPred82 L hB.1 s u, ConvexMeasureNs732.zmod_eq_of_measurable_lem_8 S L hB.1 s u⟩

end ArtinDedekindLSeries.ConvexMeasureNs1488
