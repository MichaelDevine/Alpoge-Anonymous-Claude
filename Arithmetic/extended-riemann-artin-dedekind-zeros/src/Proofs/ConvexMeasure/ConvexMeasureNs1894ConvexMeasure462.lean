module

public import Proofs.ConvexMeasure.ConvexMeasureNs1488Zmod216
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1588AbsSubset10
public import Proofs.ConvexMeasure.ConvexMeasureNs1894Measurable
public import Proofs.ConvexMeasure.ConvexMeasureNs1894ConvexMeasure1352
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

private theorem convex_measure_prop_lem_462 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨ham, ⟨MatrixLinearNs1932, h_step_hyp_42998⟩, matrix_linear_mem_lem_2736, hza⟩ := ha
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (artin_galois_exists_lem_376 m), ⟨MatrixLinearNs1932 + matrixDetMatrixDef_18, fun m μ => add_le_add (h_step_hyp_42998 m μ) (h_step_hyp_18248 m μ)⟩,
    fun m μ => add_le_add (matrix_linear_mem_lem_2736 m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem convex_measure_eq_lem_6598 : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem convex_measure_prop_lem_138 {κ : Type} (l : List κ) (m : κ → AbsAbsStruct r) (hm : ∀ k, IsConvexMeasureEqPred56 n (m k)) :
    IsConvexMeasureEqPred56 n (l.map m).sum := by
  induction l with
  | nil => exact convex_measure_eq_lem_6598
  | cons k l ih => exact fun i => convex_measure_prop_lem_462 (hm k i) (ih i)

private theorem convex_measure_eq_zero_of_zmod_lem_18 {Z' : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hZ' : MatrixLinearNs1134 Z') (v : Node2) :
    IsAbsZmodPropPred8 S n (0 : AbsAbsStruct r) Z' v = 0 := by
  have h0 : (0 : AbsAbsStruct r) = (0 : ℝ≥0) • (0 : AbsAbsStruct r) := (_root_.zero_smul ℝ≥0 (0 : AbsAbsStruct r)).symm
  rw [h0, convex_measure_eq_lem_6202 S convex_measure_eq_lem_6598 0 hZ' v, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

private theorem convex_measure_eq_of_zmod_lem_264 {Z' : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hZ' : MatrixLinearNs1134 Z') {κ : Type}
    (l : List κ) (m : κ → AbsAbsStruct r) (hm : ∀ k, IsConvexMeasureEqPred56 n (m k)) (hc : ∀ k i, m k i = m k 0) (v : Node2)
    (u : κ → Node2) :
    IsAbsZmodPropPred8 S n (l.map m).sum Z' v = (l.map fun k => IsAbsZmodPropPred8 S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using convex_measure_eq_zero_of_zmod_lem_18 S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [convex_measure_eq_lem_5826 S (hm k) (convex_measure_prop_lem_138 l m hm) hZ' v, ih, convex_measure_eq_lem_7518 S (hm k) (hc k) hZ' v,
      convex_measure_eq_lem_7518 S (hm k) (hc k) hZ' (u k)]

private theorem convex_measure_prop_of_zmod_lem_52 {Z' : towerBound → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : AbsVariant4 (IsAbsZmodExistsPred2 S n Z' I) x) : AbsVariant4 (IsAbsZmodExistsPred2 S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact AbsVariant4.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact AbsVariant4.box ihx ihy

private theorem convex_measure_prop_of_zmod_lem_316 {Z' : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hZ' : MatrixLinearNs1134 Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, AbsVariant4 (IsAbsZmodExistsPred2 S n Z' I) x) :
    AbsVariant4 (IsAbsZmodExistsPred2 S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact AbsVariant4.pt ⟨0, none, convex_measure_eq_lem_6598, fun _ _ _ _ => rfl, (convex_measure_eq_zero_of_zmod_lem_18 S hZ' none).symm⟩
  | cons x l ih =>
    exact AbsVariant4.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem convex_measure_prop_lem_238 {Γ : Type} {Z' : towerBound → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, ConvexMeasureConeNs2 Z' x) :
    ConvexMeasureConeNs2 Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Chain2.zmod_eventually_lem_12 Z'
  | cons x l ih =>
    exact ConvexMeasureNs1908.convex_measure_eq_lem_178 (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem disjoint_prop_lem_18 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (coeff_ne_zero_of_val_lem : e ≠ e') :
    Disjoint (IsPrimePrimeLtPred6 a B e) (IsPrimePrimeLtPred6 a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨h_ne_zero_hyp_236, h_le_hyp_7764⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem convex_measure_eq_of_zmod_lem_272 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B)
    {CoreArithmeticNs1920 : AbsAbsStruct r} (h_step_hyp_15548 : IsConvexMeasureEqPred56 n CoreArithmeticNs1920) (h_ne_zero_hyp_806 : ∀ i j μ, μ ∉ IsAbsLePred30 L.a → CoreArithmeticNs1920 i j μ = CoreArithmeticNs1920 0 j μ)
    {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)} (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω)) (s : Node2) (u : ℕ → Node2) :
    zmodDef_216 S L B Z s u ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s =
      ((IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s) ⊞₂
          core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) (fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e) ⊞₂
            IsAbsZmodPropPred8 S n (measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ (u e))) ⊞₂
        (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s) := by
  classical
  have val_fld_3706 : MeasurableSet B := hB.1
  have h_step_hyp_40950 : MatrixLinearNs1134 Z₁ := h_step_hyp_56712.snd
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := h_step_hyp_56712.computable_eq_lem_10
  have hI : Indep Z₁ Z := (MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_56712).symm
  set E := convexMeasureDef_804 L.a L.lo with hE
  have h_step_hyp_16730 : MeasurableSet (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurable_eq_lem_116 val_fld_3706 e
  have h_le_hyp_6318 : MeasurableSet (IsAbsLePred30 L.a) := measurable_eq_lem_12 _
  have h_le_hyp_14146 : MeasurableSet (convexMeasureDef_88 L.a L.lo B) := measurable_prop_lem_10 val_fld_3706
  have h_le_hyp_1604 : Disjoint (IsAbsLePred30 L.a) (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have h_step_hyp_33772 : IsConvexMeasureEqPred56 n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) := convex_measure_prop_of_measurable_lem_96 h_le_hyp_6318 h_step_hyp_15548
  have hMU : IsConvexMeasureEqPred56 n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) := convex_measure_prop_of_measurable_lem_96 h_step_hyp_16730 h_step_hyp_15548
  have h_exp_hyp_50 : ∀ e, IsConvexMeasureEqPred56 n (measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) := fun e => convex_measure_prop_of_measurable_lem_96 (measurable_eq_lem_116 val_fld_3706 e) h_step_hyp_15548
  have hMr : IsConvexMeasureEqPred56 n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) := convex_measure_prop_of_measurable_lem_96 h_le_hyp_14146 h_step_hyp_15548
  have h_step_hyp_28464 : IsConvexMeasureEqPred56 n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920 + measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) :=
    fun i => convex_measure_prop_lem_462 (h_step_hyp_33772 i) (hMU i)
  have h_step_hyp_20646 : ∀ e (i : Fin (r + 1)), measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 i = measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 0 := by
    intro e i
    funext j μ
    simp only [measurableDef]
    by_cases h : μ ∈ IsPrimePrimeLtPred6 L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact h_ne_zero_hyp_806 i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have core_arithmetic_le_lem_6836 : CoreArithmeticNs1920 = measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920 + measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 + measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920 := by
    funext i j μ
    simp only [Pi.add_apply, measurableDef]
    show CoreArithmeticNs1920 i j μ = (IsAbsLePred30 L.a).indicator (CoreArithmeticNs1920 i j) μ + (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e).indicator (CoreArithmeticNs1920 i j) μ +
      (IsAbsLePred30 L.a ∪ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e)ᶜ.indicator (CoreArithmeticNs1920 i j) μ
    by_cases h1 : μ ∈ IsAbsLePred30 L.a
    · have h2 : μ ∉ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e := fun h => Set.disjoint_left.mp h_le_hyp_1604 h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (IsAbsLePred30 L.a ∪ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (IsAbsLePred30 L.a ∪ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (IsAbsLePred30 L.a ∪ ⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have h_sum_mem_hyp_62 : measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 = (E.toList.map fun e => measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, measurableDef]
    exact Finset.indicator_biUnion_apply E (fun e => IsPrimePrimeLtPred6 L.a B e)
      (fun e _ e' _ coeff_ne_zero_of_val_lem => disjoint_prop_lem_18 L.a B coeff_ne_zero_of_val_lem) μ
  have hM : IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s = (IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s ⊞₂
      IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s) ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s := by
    calc IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s
        = IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920 + measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 + measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s :=
          congrArg (fun t : AbsAbsStruct r => IsAbsZmodPropPred8 S n t Z₁ s) core_arithmetic_le_lem_6836
      _ = _ := by rw [convex_measure_eq_lem_5826 S h_step_hyp_28464 hMr h_step_hyp_40950 s, convex_measure_eq_lem_5826 S h_step_hyp_33772 hMU h_step_hyp_40950 s]
  have h_step_hyp_50834 : IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s =
      IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920 + measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s :=
    (convex_measure_eq_lem_5826 S h_step_hyp_33772 hMU h_step_hyp_40950 s).symm
  have h_step_hyp_2074 : IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s =
      core_arithmetic_prop_lem_1546 E (fun e => IsAbsZmodPropPred8 S n (measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ (u e)) := by
    rw [h_sum_mem_hyp_62, convex_measure_eq_of_zmod_lem_264 S h_step_hyp_40950 _ _ h_exp_hyp_50 h_step_hyp_20646 s u]
    rfl
  have h_eq_hyp_198 : ConvexMeasureConeNs2 Z (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) := abs_eq_lem_228 S (ConvexMeasureNs1362.measurable_eq_lem_96 L) IsConvexMeasureExistsPred82 s
  have hFc : ConvexMeasureConeNs2 Z (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) := abs_eq_lem_228 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 L val_fld_3706) IsConvexMeasureExistsPred82 s
  have hFE : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 E fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) := by
    refine convex_measure_prop_lem_238 _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact abs_eq_lem_228 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L val_fld_3706 e) IsConvexMeasureExistsPred82 (u e)
  have h_eq_hyp_7904 := abs_eq_lem_548 S h_step_hyp_33772 h_step_hyp_40950 s
  have h_step_hyp_43338 := abs_eq_lem_548 S hMU h_step_hyp_40950 s
  have log_le_fld_16 := abs_eq_lem_548 S hMr h_step_hyp_40950 s
  have h_step_hyp_48234 : ConvexMeasureConeNs14 (IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s) := by
    rw [h_step_hyp_50834]; exact abs_eq_lem_548 S h_step_hyp_28464 h_step_hyp_40950 s
  have h_step_hyp_60282 : ConvexMeasureConeNs14 ((IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s) ⊞₂
      IsAbsZmodPropPred8 S n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s) := by
    rw [← hM]; exact abs_eq_lem_548 S h_step_hyp_15548 h_step_hyp_40950 s
  have h_step_hyp_25070 := abs_eq_lem_228 S h_step_hyp_33772 h_step_hyp_40950 s
  have h_le_hyp_10292 := abs_eq_lem_228 S hMU h_step_hyp_40950 s
  have h_step_hyp_62182 := abs_eq_lem_228 S hMr h_step_hyp_40950 s
  have h_eq_hyp_5526 := (convex_measure_eq_lem_7626 hI h_step_hyp_48234 log_le_fld_16 h_step_hyp_60282 (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_25070 h_le_hyp_10292) h_step_hyp_62182 (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_eq_hyp_198 hFE) hFc).2.2
  have h_lt_hyp_2028 := (convex_measure_eq_lem_7626 hI h_eq_hyp_7904 h_step_hyp_43338 h_step_hyp_48234 h_step_hyp_25070 h_le_hyp_10292 h_eq_hyp_198 hFE).2.2
  have h_norm_eq_hyp_12 := convex_measure_eq_of_measurable_disjoint_lem_4 S hW hn h_step_hyp_56712 E (fun e => IsPrimePrimeLtPred6 L.a B e) (fun e => measurable_eq_lem_116 val_fld_3706 e)
    (fun e _ e' _ coeff_ne_zero_of_val_lem => disjoint_prop_lem_18 L.a B coeff_ne_zero_of_val_lem) (fun e => IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e)
    (fun e => measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) (fun e => ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L val_fld_3706 e) h_exp_hyp_50
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [zmodDef_216]
  rw [hM, convex_measure_eq_lem_5090 _ (_ ⊞₂ IsAbsZmodPropPred8 S n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s), ← h_eq_hyp_5526, ← h_lt_hyp_2028,
    convex_measure_eq_lem_5090 (IsAbsZmodPropPred8 S n (measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920) Z₁ s), convex_measure_eq_lem_5090 (IsAbsZmodPropPred8 S n (measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920) Z₁ s),
    convex_measure_eq_lem_5090 (IsAbsZmodPropPred8 S n (measurableDef (⋃ e ∈ E, IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ s), h_step_hyp_2074, h_norm_eq_hyp_12]

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894
