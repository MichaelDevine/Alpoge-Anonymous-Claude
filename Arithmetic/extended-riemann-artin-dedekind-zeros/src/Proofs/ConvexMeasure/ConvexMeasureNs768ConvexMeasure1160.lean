module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureSurj
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs768

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

private theorem convex_measure_prop_lem_1160 {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, towerBound → Γ α}
    (hY : CombinatoricsGraphNs454 Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, towerBound → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : CombinatoricsGraphNs454 X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.disjoint_exists_lem_48
  let I' : κ → Finset CombinatoricsGraphNs16 := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : CombinatoricsGraphNs454 fun k => convex_measure_eq_lem_1760 g (X k) := by
    refine convex_measure_prop_of_disjoint_lem_26 (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Loc fun ω => ∀ k, X k ω = c k := (Loc.coreArithmeticDef_34 hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, convex_measure_eq_lem_1760 g (X k) ω = c k) = convex_measure_eq_lem_1760 g (fun ω => ∀ k, X k ω = c k) from rfl,
    convex_measure_eq_lem_3330 g matrix_linear_eq_of_mvpoly_poly_lem_12] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => convex_measure_eq_lem_1760 g (X k) ω = c k) = convex_measure_eq_lem_1760 g (fun ω => X k ω = c k) from rfl]
  exact convex_measure_eq_lem_3330 g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem sum_eq_of_zmod_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) (B' : towerBound → Box Q) (Z : towerBound → Box N) (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) :
    tensorLiouvilleDef_126 ((IsZmodZmodEqPred6 e J u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') =
      ∑ π, tensorLiouvilleDef_126 ((IsZmodZmodEqPred6 ConvexMeasureNs1312.abelianHeightsDef_530 (fun i => J (ConvexMeasureNs1312.injDef_22 e π i)) u).Y
          (fun o => IsZmodZmodEqPred20 (fun i => B' o (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => Z o (ConvexMeasureNs1312.injDef_22 e π i))))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o i => B' o (ConvexMeasureNs1312.injDef_22 e π i)) +
        ∑ i : h_step_hyp_49496, tensorLiouvilleDef_126 ((J (e (Sum.inr i))).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o) (e (Sum.inr i))))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : towerBound → Box Q := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_step_hyp_56340
  have hV : MatrixLinearNs1134 V := PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ h_step_hyp_11636
  have hS : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (V o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) _ hV
  set CombinatoricsGraphNs270 : ∀ α, towerBound → ZMod (Q α) := fun α o => e.wittSubspaceDef_454 u (V o) α with hXs
  have h_step_hyp_68 := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun ω α => CombinatoricsGraphNs270 α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (CombinatoricsGraphNs270 α) with h_step_hyp_6264
  have h_step_hyp_16150 : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (CombinatoricsGraphNs270 α) (x α) := fun α =>
    ⟨convex_measure_eq_lem_3976 ((J α).mean _ (h_step_hyp_68.1 α)), (J α).fix _ (h_step_hyp_68.1 α)⟩
  obtain ⟨𝒦, h_step_hyp_13302, h_step_hyp_41290, -⟩ := convex_measure_mem_lem_294 h_step_hyp_68.2 h_step_hyp_16150
  have h_eq_hyp_4374 : (IsZmodZmodEqPred6 e J u).Y V = core_arithmetic_prop_lem_1546 Finset.univ x := rfl
  let core_arithmetic_eq_lem_17920 : Pl ⊕ h_step_hyp_49496 → w.A.M.F := fun k =>
    Sum.elim (fun π => core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin 2 => x (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => x (e (Sum.inr i))) k
  have h_mem_hyp_1254 : ∀ k, core_arithmetic_eq_lem_17920 k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact h_step_hyp_13302.core_arithmetic_mem_lem_430 fun i _ => h_step_hyp_41290 _
    | inr i => exact h_step_hyp_41290 _
  have hreg : core_arithmetic_prop_lem_1546 Finset.univ x = core_arithmetic_prop_lem_1546 Finset.univ core_arithmetic_eq_lem_17920 := by
    refine h_step_hyp_13302.core_arithmetic_eq_of_sum_lem_12 (fun α _ => h_step_hyp_41290 α) (fun k _ => h_mem_hyp_1254 k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [core_arithmetic_eq_lem_17920, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [h_step_hyp_13302.abs_sum_le_lem_160 hz fun i _ => h_step_hyp_41290 _]
    rfl
  let h_step_hyp_20474 : Pl ⊕ h_step_hyp_49496 → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (ConvexMeasureNs1312.injDef_22 e π i))) ×
      (∀ i : Fin 2, ZMod (N (ConvexMeasureNs1312.injDef_22 e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let h_eq_hyp_9606 : ∀ k, towerBound → h_step_hyp_20474 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z o (ConvexMeasureNs1312.injDef_22 e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let h_step_hyp_45954 : Pl ⊕ h_step_hyp_49496 → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (ConvexMeasureNs1312.injDef_22 e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let MatrixLinearNs2220 : ∀ k, towerBound → h_step_hyp_45954 k := fun k => match k with
    | .inl π => fun o i => B' o (ConvexMeasureNs1312.injDef_22 e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have h_step_hyp_60064 : MatrixLinearNs1134 fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact convex_measure_eq_lem_4042 h_step_hyp_11636 f
  have hY := (convex_measure_iff_lem_316.1 h_step_hyp_60064).2
  have h_step_hyp_52250 : Loc (mvpoly_poly_eq_lem_28 B' Z) := h_step_hyp_11636.1
  have h_step_hyp_51552 : ∀ k, IsConvexMeasureEqPred184 (h_eq_hyp_9606 k) (mvpoly_poly_eq_lem_28 B' Z) := by
    intro k ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω (ConvexMeasureNs1312.injDef_22 e π i))) =
        ((fun i => B' ω' (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω' (ConvexMeasureNs1312.injDef_22 e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have h_step_hyp_61200 : ∀ k, Loc (h_eq_hyp_9606 k) := fun k => h_step_hyp_52250.convex_measure_eq_lem_7476 (h_step_hyp_51552 k)
  have h_step_hyp_7792 : CombinatoricsGraphNs454 h_eq_hyp_9606 := by
    refine convex_measure_prop_lem_1160 hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) h_eq_hyp_9606 h_step_hyp_61200 ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (ConvexMeasureNs1312.injDef_22 e π i) = B' ω' (ConvexMeasureNs1312.injDef_22 e π i) ∧
          Z ω (ConvexMeasureNs1312.injDef_22 e π i) = Z ω' (ConvexMeasureNs1312.injDef_22 e π i) := fun i => by
        have := h (ConvexMeasureNs1312.injDef_22 e π i) (by simp [ConvexMeasureNs1312.injDef_22])
        simpa using this
      show ((fun i => B' ω (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω (ConvexMeasureNs1312.injDef_22 e π i))) =
        ((fun i => B' ω' (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω' (ConvexMeasureNs1312.injDef_22 e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have h_step_hyp_51314 : ∀ k, IsConvexMeasureEqPred184 (MatrixLinearNs2220 k) (h_eq_hyp_9606 k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω (ConvexMeasureNs1312.injDef_22 e π i))) =
        ((fun i => B' ω' (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω' (ConvexMeasureNs1312.injDef_22 e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have h_sum_hyp_130 : CombinatoricsGraphNs454 MatrixLinearNs2220 := CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_step_hyp_7792 h_step_hyp_51314
  have h_step_hyp_18120 : ∀ k, Loc (MatrixLinearNs2220 k) := fun k => (h_step_hyp_61200 k).convex_measure_eq_lem_7476 (h_step_hyp_51314 k)
  have h_step_hyp_48964 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = core_arithmetic_prop_lem_1546 Finset.univ fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (MatrixLinearNs2220 k) := by
    rw [AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_sum_hyp_130 h_step_hyp_18120]
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have h_not_hyp_200 : ∀ π, ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_not_hyp_18 : ∀ i, ¬ e.IsSchemesCurvesEqPred360 (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_lt_hyp_1558 : ¬ ConvexMeasureNs1312.abelianHeightsDef_530.IsSchemesCurvesEqPred360 (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have h_step_hyp_52800 : ∀ π, (IsZmodZmodEqPred6 ConvexMeasureNs1312.abelianHeightsDef_530 (fun i => J (ConvexMeasureNs1312.injDef_22 e π i)) u).Y
      (fun o => IsZmodZmodEqPred20 (fun i => B' o (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => Z o (ConvexMeasureNs1312.injDef_22 e π i))) =
      core_arithmetic_eq_lem_17920 (Sum.inl π) := by
    intro π
    refine convex_measure_eq_lem_5068 fun i _ => ?_
    show (J (ConvexMeasureNs1312.injDef_22 e π i)).Y _ = (J (ConvexMeasureNs1312.injDef_22 e π i)).Y (CombinatoricsGraphNs270 (ConvexMeasureNs1312.injDef_22 e π i))
    congr 1
    funext o
    fin_cases i
    · exact (CombinatoricsGraphPairNs.zmod_eq_lem_522 ConvexMeasureNs1312.abelianHeightsDef_530 u _ ()).trans (CombinatoricsGraphPairNs.zmod_eq_lem_522 e u (V o) π).symm
    · exact (CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 ConvexMeasureNs1312.abelianHeightsDef_530 u _ 1 h_lt_hyp_1558).trans
        (CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 e u (V o) (e.lo π) (h_not_hyp_200 π)).symm
  have h_step_hyp_54020 : ∀ i, (J (e (Sum.inr i))).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o) (e (Sum.inr i))) = core_arithmetic_eq_lem_17920 (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (CombinatoricsGraphNs270 (e (Sum.inr i)))
    congr 1
    funext o
    exact (CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 e u (V o) (e (Sum.inr i)) (h_not_hyp_18 i)).symm
  have h_step_hyp_40604 : ∀ π, MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (fun i => B' o (ConvexMeasureNs1312.injDef_22 e π i))
      (fun i => Z o (ConvexMeasureNs1312.injDef_22 e π i)) := fun π =>
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := fun i => Q (ConvexMeasureNs1312.injDef_22 e π i))
      (N := fun i => N (ConvexMeasureNs1312.injDef_22 e π i))) _ (ConvexMeasureNs1312.matrix_linear_eq_lem_14012 e h_step_hyp_11636 π)
  have h_witt_ne_hyp := (convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun ω α => V ω α from hV)).1
  have hx : ∀ k, (core_arithmetic_eq_lem_17920 k).integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (core_arithmetic_eq_lem_17920 k) := by
    intro k
    cases k with
    | inl π =>
      rw [← h_step_hyp_52800 π]
      refine ⟨ConvexMeasureNs1988.mean _ _ (h_step_hyp_40604 π), (ConvexMeasureNs1988.fix _ _ (h_step_hyp_40604 π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω (ConvexMeasureNs1312.injDef_22 e π i))) =
        ((fun i => B' ω' (ConvexMeasureNs1312.injDef_22 e π i)), (fun i => Z ω' (ConvexMeasureNs1312.injDef_22 e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show IsZmodZmodEqPred20 _ _ = IsZmodZmodEqPred20 _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← h_step_hyp_54020 i]
      refine ⟨ConvexMeasureNs1988.mean _ _ (h_witt_ne_hyp _), (ConvexMeasureNs1988.fix _ _ (h_witt_ne_hyp _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show IsZmodZmodEqPred20 (B' ω) (Z ω) (e (Sum.inr i)) = IsZmodZmodEqPred20 (B' ω') (Z ω') (e (Sum.inr i))
      simp only [IsZmodZmodEqPred20, h'.1, h'.2]
  have hy : ∀ k, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (MatrixLinearNs2220 k)).integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (MatrixLinearNs2220 k)) :=
    fun k => ⟨(w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_step_hyp_18120 k))).1, (convex_measure_eq_lem_6708 (h_step_hyp_18120 k)).mono (h_step_hyp_51314 k)⟩
  obtain ⟨-, -, hip⟩ := AnalyticZeroFree.IsMvpolyPolyEqPred34 h_step_hyp_7792 hx hy
  rw [h_eq_hyp_4374, hreg, h_step_hyp_48964, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [h_step_hyp_52800 π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [h_step_hyp_54020 i]; rfl

end ArtinDedekindLSeries.ConvexMeasureNs768
