module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1588AbsSubset10
public import Proofs.ConvexMeasure.ConvexMeasureNs1488ZmodMemCard
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ConvexMeasure842
public import Proofs.ConvexMeasure.ConvexMeasureNs1692SumLeCard
public import Proofs.ConvexMeasure.ConvexMeasureNs1362SumLeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

def zmodDef_216 (L : ConvexMeasureStruct52 p n) (B : Set ℝ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (s : Node2) (u : ℕ → Node2) :
    W.M.F :=
  IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s ⊞₂
    (core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) ⊞₂
    IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s

namespace ConvexMeasureNs1676

theorem convex_measure_le_lem_428 (z : W.M.F) (l : List W.M.F) :
    (l.map (tensorLiouvilleDef_126 z)).sum ≤ tensorLiouvilleDef_126 z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := convex_measure_le_lem_3684 z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem sum_le_lem_294 {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) := by
  have h := convex_measure_le_lem_428 z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem convex_measure_eq_zero_lem_382 {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ AbsVariant4 G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, convex_measure_eq_lem_2852]
      exact AbsVariant4.pt hx
    · exact AbsVariant4.box (AbsVariant4.pt hx) h

theorem convex_measure_eq_zero_lem_624 {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : core_arithmetic_prop_lem_1546 s u = 0 ∨ AbsVariant4 G (core_arithmetic_prop_lem_1546 s u) := by
  refine convex_measure_eq_zero_lem_382 (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_lem_4952 {I J : Set ℝ} (hIJ : I ⊆ J) {t : AbsAbsStruct r} (ht : IsZmodEqZeroPred I t) : IsZmodEqZeroPred J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem disjoint_eq_lem_46 (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => IsPrimePrimeLtPred6 a B e := by
  intro e _ e' _ coeff_ne_zero_of_val_lem
  show Disjoint (IsPrimePrimeLtPred6 a B e) (IsPrimePrimeLtPred6 a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have h_eq_hyp_8490 : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 h_eq_hyp_8490 with ⟨h_step_hyp_62540, h1b⟩
  rcases abs_lt.1 h2' with ⟨h_step_hyp_34306, h2b⟩
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end ConvexMeasureNs1676

theorem zmod_le_of_card_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B)
    (s : Node2) :
    ∃ u : ℕ → Node2, ∀ Z : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 Z →
      dist (zmodDef_202 S L r N ℓ (fun _ => 0) Z s)
        (zmodDef_216 S L B Z s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ^ 2 ≤ core_arithmetic_le_lem_5138 p r n := by
  classical
  have h_eq_hyp_1070 := ConvexMeasureNs1362.measurable_eq_lem_96 (r := r) L
  have h_mem_hyp_1354 := fun e => ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 (r := r) L hB.1 e
  have h_mem_hyp_1064 := ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 (r := r) L hB.1
  have coreArithmeticDef_2740 : ∀ e : ℕ, ∃ v : Node2, Odd e → ∀ Z : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 Z →
      norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z v) ^ 2 ≤
        tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ (fun _ => 0) Z s) (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => convex_measure_eq_zero_lem_972 g
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := zmod_mem_of_card_lem S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z IsConvexMeasureExistsPred82 => core_arithmetic_eq_lem_15176 Z hfix IsConvexMeasureExistsPred82 (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using coreArithmeticDef_2740
  refine ⟨u, fun Z IsConvexMeasureExistsPred82 => ?_⟩
  have hu : ∀ e : ℕ, Odd e → norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ (fun _ => 0) Z s) (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) :=
    fun e he => hu' e he Z IsConvexMeasureExistsPred82
  rw [zmodDef_216, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662 N (s.IsSubmoduleIffPred p), convex_measure_eq_lem_2852]
  have h_step_hyp_58324 : MeasurableSet (IsAbsLePred30 (L.a : ℝ)) := by
    unfold IsAbsLePred30
    exact measurableSet_le measurable_const measurable_id
  have h_le_hyp_4390 : ∀ e : ℕ, MeasurableSet (IsPrimePrimeLtPred6 (L.a : ℝ) B e) := fun e =>
    (hB.1.diff h_step_hyp_58324).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have h_log_hyp_24 : MeasurableSet (convexMeasureDef_88 (L.a : ℝ) L.lo B) :=
    (h_step_hyp_58324.union (Finset.measurableSet_biUnion _ fun e _ => h_le_hyp_4390 e)).compl
  have h_step_hyp_1210 : IsZmodEqZeroPred (IsAbsLePred30 (L.a : ℝ)) (convexMeasureDef_196 r L.a L.b L.c) := by
    intro i j μ hμ
    simp [convexMeasureDef_196, Set.indicator, hμ]
  have h_step_hyp_33444 : ∀ e, IsZmodEqZeroPred (IsPrimePrimeLtPred6 (L.a : ℝ) B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := by
    intro e i j μ hμ
    simp [IsConvexMeasureLtPred14, Set.indicator, hμ]
  have h_step_hyp_28462 : IsZmodEqZeroPred (convexMeasureDef_88 (L.a : ℝ) L.lo B) (convexMeasureDef_502 r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [convexMeasureDef_502, Set.indicator, hμ]
  have h_step_hyp_3400 : ∀ e, IsPrimePrimeLtPred6 (L.a : ℝ) B e ⊆ (IsAbsLePred30 (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have h_step_hyp_18372 : IsAbsLePred30 (L.a : ℝ) ⊆ (convexMeasureDef_88 (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have h_mem_hyp_2594 : ∀ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, IsPrimePrimeLtPred6 (L.a : ℝ) B e ⊆ (convexMeasureDef_88 (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : AbsAbsStruct r}, IsConvexMeasureEqPred56 n t → ∀ v : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n t Z v) ^ 2 = primeSumPrimeDef p n t t := by
    intro t ht v
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_1360 S ht ht IsConvexMeasureExistsPred82 v
  have hnorm := ConvexMeasureNs1362.convex_measure_le_of_card_zmod_lem S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : towerBound => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => convex_measure_eq_zero_lem_972 g) IsConvexMeasureExistsPred82 (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82.1) hB s
  have h0 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ^ 2 = 0 := by
    rw [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662 N (s.IsSubmoduleIffPred p), convex_measure_iff_lem_362]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq h_eq_hyp_1070 s, ← hsq h_mem_hyp_1064 s,
    Finset.sum_congr rfl fun e _ => (hsq (h_mem_hyp_1354 e) (u e)).symm] at hnorm
  have h_eq_hyp_726 := ConvexMeasureNs1362.convex_measure_le_of_card_zmod_lem_6 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : towerBound => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => convex_measure_eq_zero_lem_972 g) IsConvexMeasureExistsPred82 (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82.1) s
  have h_step_hyp_20768 := ConvexMeasureNs1362.convex_measure_le_of_card_zmod_lem_4 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : towerBound => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => convex_measure_eq_zero_lem_972 g) IsConvexMeasureExistsPred82 (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82.1) hB s
  set h := zmodDef_202 S L r N ℓ (fun _ => 0) Z s with hh
  set A := IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s with hA
  set X := core_arithmetic_prop_lem_1546 (convexMeasureDef_804 L.a L.lo) fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e) with hX
  set C := IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s with hC
  have h_mvpoly_poly_hyp_44 : X = 0 ∨ AbsVariant4 (IsAbsZmodExistsPred2 S n Z (IsAbsLePred30 (L.a : ℝ))ᶜ) X :=
    ConvexMeasureNs1676.convex_measure_eq_zero_lem_624 _ _ fun e _ =>
      ⟨_, u e, h_mem_hyp_1354 e, ConvexMeasureNs1676.convex_measure_eq_lem_4952 (h_step_hyp_3400 e) (h_step_hyp_33444 e), rfl⟩
  have h_log_hyp_334 : tensorLiouvilleDef_126 A X ≤ 0 := by
    rcases h_mvpoly_poly_hyp_44 with h0 | hw
    · rw [h0, convex_measure_eq_zero_lem_128]
    · exact convex_measure_le_of_measurable_lem_26 S hW hn IsConvexMeasureExistsPred82 h_step_hyp_58324 h_eq_hyp_1070 h_step_hyp_1210 s hw
  have h_step_hyp_32172 : AbsVariant4 (IsAbsZmodExistsPred2 S n Z (convexMeasureDef_88 (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have h_mem_hyp_360 : A ∈ IsAbsZmodExistsPred2 S n Z (convexMeasureDef_88 (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, h_eq_hyp_1070, ConvexMeasureNs1676.convex_measure_eq_lem_4952 h_step_hyp_18372 h_step_hyp_1210, rfl⟩
    rcases ConvexMeasureNs1676.convex_measure_eq_zero_lem_624 (G := IsAbsZmodExistsPred2 S n Z (convexMeasureDef_88 (L.a : ℝ) L.lo B)ᶜ)
        (convexMeasureDef_804 L.a L.lo) (fun e => IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e))
        (fun e he => ⟨_, u e, h_mem_hyp_1354 e, ConvexMeasureNs1676.convex_measure_eq_lem_4952 (h_mem_hyp_2594 e he) (h_step_hyp_33444 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, convex_measure_eq_lem_2852]
      exact AbsVariant4.pt h_mem_hyp_360
    · exact AbsVariant4.box (AbsVariant4.pt h_mem_hyp_360) hw
  have h_step_hyp_24024 : tensorLiouvilleDef_126 (A ⊞₂ X) C ≤ 0 := by
    rw [convex_measure_eq_lem_500]
    exact convex_measure_le_of_measurable_lem_26 S hW hn IsConvexMeasureExistsPred82 h_log_hyp_24 h_mem_hyp_1064 h_step_hyp_28462 s h_step_hyp_32172
  have h_le_hyp_13642 : norm_integral_eq_of_measurable_lem X ^ 2 = ∑ e ∈ convexMeasureDef_804 L.a L.lo, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) ^ 2 :=
    sum_mem_of_measurable_disjoint_lem_2 S hW hn IsConvexMeasureExistsPred82 (convexMeasureDef_804 L.a L.lo) (fun e => IsPrimePrimeLtPred6 (L.a : ℝ) B e) h_le_hyp_4390
      (ConvexMeasureNs1676.disjoint_eq_lem_46 _ _ _) (fun e => IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) h_mem_hyp_1354 h_step_hyp_33444 u
  have h_eq_hyp_5220 : norm_integral_eq_of_measurable_lem (A ⊞₂ X ⊞₂ C) ^ 2 ≤ norm_integral_eq_of_measurable_lem A ^ 2 +
      ∑ e ∈ convexMeasureDef_804 L.a L.lo, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) ^ 2 + norm_integral_eq_of_measurable_lem C ^ 2 := by
    rw [convex_measure_le_lem_3988 (A ⊞₂ X) C, convex_measure_le_lem_3988 A X, h_le_hyp_13642]
    linarith
  have h_sum_mem_hyp_70 : ∑ e ∈ convexMeasureDef_804 L.a L.lo, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e)) ^ 2 ≤ tensorLiouvilleDef_126 h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact ConvexMeasureNs1676.sum_le_lem_294 h _ _
  have h_eq_hyp_182 : tensorLiouvilleDef_126 h A + tensorLiouvilleDef_126 h X + tensorLiouvilleDef_126 h C ≤ tensorLiouvilleDef_126 h (A ⊞₂ X ⊞₂ C) := by
    have h1 := convex_measure_le_lem_3684 h (A ⊞₂ X) C
    have h2 := convex_measure_le_lem_3684 h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - 2 * tensorLiouvilleDef_126 x x' := by
    intro x x'
    unfold tensorLiouvilleDef_126
    ring
  rw [hd]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488
