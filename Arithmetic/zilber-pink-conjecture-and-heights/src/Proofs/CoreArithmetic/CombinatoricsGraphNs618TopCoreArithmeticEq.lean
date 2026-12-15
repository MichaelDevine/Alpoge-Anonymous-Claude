module
public import Proofs.ConvexMeasure.WittSubspaceNs122FConvexMeasureNs1340
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370

section ConvexMeasureNs2000
variable {Γ Δ : Type}

private theorem core_arithmetic_eq_lem_22478 {Z : towerBound → Γ} {MatrixLinearNs2518 : ℕ → towerBound → Δ} {g : ℕ → convexMeasureDef_312} (h : TendstoStruct2 Z MatrixLinearNs2518 g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => MatrixLinearNs2518 l ω) Z := by
  induction N with
  | zero =>
    refine (CoreArithmeticNs3634.core_arithmetic_eq_lem_12518 (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).convex_measure_eq_lem_18 ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] [Fintype Δ]

theorem convex_measure_le_lem_3418 {Z : towerBound → Γ} {e : towerBound → Δ} (he : MatrixLinearNs1134 e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (h_step_hyp_60028 : ConvexMeasureConeNs2 Z Ξ) (hx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z e) x) (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 e a) (hb : ConvexMeasureConeNs2 Z b)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ x (a ⊞₂ b))
    (matrix_linear_eq_lem_3368 : ∀ {Θ : Type} (V : towerBound → Θ), Indep V Z →
      ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826 ∧ FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 b ∧ ∀ y, ConvexMeasureConeNs2 V y → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) :
    norm_integral_eq_of_measurable_lem (absDef_484 Z x) ≤ norm_integral_eq_of_measurable_lem b := by
  obtain ⟨MatrixLinearNs2518, g, rfl, h⟩ := ConvexMeasureNs1308.convex_measure_exists_lem_2 he ind
  have ly := (tendsto_le_lem_42 h (ConvexMeasureNs1308.convex_measure_eq_lem_178 (ha.mono (CoreArithmeticNs3634.inj_eq_lem_156 Z _))
    (hb.mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ (MatrixLinearNs2518 0))))).2
  rw [convex_measure_eq_lem_982 ind (fun _ _ e => e) hN ha hb, ConvexMeasureNs1308.convex_measure_eq_lem_4636 hb] at ly
  have bound := ConvexMeasureNs344.convex_measure_le_of_tendsto_lem_18 (Ξ := Ξ) (tendsto_le_lem_42 h hx).2 ly fun N => by
    obtain ⟨h_step_hyp_16826, o, coreArithmeticDef_352, matrix_linear_eventually_of_submodule_lem_4⟩ := matrix_linear_eq_lem_3368 _ (core_arithmetic_eq_lem_22478 h N)
    refine ⟨Ξ, h_step_hyp_16826, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [convex_measure_eq_lem_3814, hb _ (h.keep i)]
      refine (ConvexMeasureNs878.abs_prop_lem_42 o).box _ (matrix_linear_eventually_of_submodule_lem_4 _ ?_) _ coreArithmeticDef_352
      have artin_galois_mem_lem_526 : ConvexMeasureConeNs2 (MatrixLinearNs2518 i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact artin_galois_mem_lem_526.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [MatrixLinearExpansionNs, ← h_step_hyp_60028 _ (h.keep i), ConvexMeasureNs344.convex_measure_eq_lem_4702]
      exact sum_ne_zero_of_abs_lem
  nlinarith [convex_measure_eq_zero_lem_728 (absDef_484 Z x), convex_measure_eq_zero_lem_728 b, sq_nonneg (convexMeasureDef_746 Ξ (absDef_484 Z x) b)]

end ConvexMeasureNs2000

section Top
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))}

private theorem zmod_eq_of_inj_lem :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p j x, zmodZmodDef p j x) := fun x y e =>
  CombinatoricsGraphVarNs.zmod_iff_lem_80 fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (CombinatoricsGraphVarNs.combinatorics_graph_iff_of_zmod_lem_6 j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem zmod_eq_of_bij_lem_4 :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p j x, zmodZmodDef p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨zmod_eq_of_inj_lem, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem core_arithmetic_eq_lem_3522 (hL : MatrixLinearNs1134 L) : Indep (zmodZmodDef_58 p j ∘ L) (zmodZmodDef p j ∘ L) :=
  ConvexMeasureNs344.convex_measure_eq_lem_6820 (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hL zmod_eq_of_bij_lem_4)

theorem abs_eq_of_zmod_lem_12 (L : towerBound → ZMod (p ^ (j + 1))) :
    IsConvexMeasureEqPred184 L (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ L) (zmodZmodDef_58 p j ∘ L)) :=
  fun _ _ e => zmod_eq_of_inj_lem (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem core_arithmetic_eq_lem_7946 (hL : MatrixLinearNs1134 L) : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ L) (matrixDerivDef_4 W (j + 1) L) :=
  (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i hi => (convex_measure_eq_lem_6708 (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, zmod_iff_lem_56 hi j.le_succ] using congrArg (zmodZmodDef p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem core_arithmetic_eq_lem_21416 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) :
    convexMeasureDef_818 D (j + 1) γ L = D.zmod_eq_of_measurable_lem_2 (γ j) (zmodZmodDef_58 p j ∘ L) ⊞₂ convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (CombinatoricsGraphVarNs.combinatorics_graph_lt_lem_636 hL)
  unfold convexMeasureDef_818
  rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), convex_measure_eq_lem_5090]
  refine congrArg _ (ConvexMeasureNs878.convex_measure_eq_lem_5068 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (zmod_eq_lem_558 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem convex_measure_exists_lem_304 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) {Θ : Type} (V : towerBound → Θ)
    (hV : Indep V (zmodZmodDef p j ∘ L)) : ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 ∧
      FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 (convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L)) ∧
      ∀ y, ConvexMeasureConeNs2 V y → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 y := by
  obtain ⟨I, hI⟩ := hV.1.mvpoly_poly_eq_lem_28 hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := ConvexMeasureNs1308.disjoint_exists_lem_58 (ZMod p) I
  have h_eq_hyp_2102 := convex_measure_prop_of_disjoint_lem_2 dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (zmod_eq_of_bij_lem_4 (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, zmodZmodDef p j (L ω))
  have low : zmodZmodDef p j ∘ L' = zmodZmodDef p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : MatrixLinearNs1134 L' := ConvexMeasureNs344.convex_measure_eq_lem_4042
    (convex_measure_iff_lem_102.2 ⟨hd, hL.comp (inj_zmod_eq_lem_18 j.le_succ), CoreArithmeticNs3634.disjoint_exists_lem_4 h_eq_hyp_2102⟩) f
  have h_step_hyp_26888 : Indep L' V :=
    ((h_eq_hyp_2102.convex_measure_eq_lem_18 hV).2.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 V) (CoreArithmeticNs3634.convex_measure_exists_lem_434 f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.core_arithmetic_ne_zero_lem_424 h_step_hyp_26888
  obtain ⟨o, -, -, h_step_hyp_50836, h_step_hyp_32370⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hL' hB
  have IsMvpolyPolyMvpolyLePred2 : matrixDerivDef_4 W (j + 1) L' = matrixDerivDef_4 W (j + 1) L := by
    rw [(convex_measure_eq_of_zmod_lem_510 (W := W) hL').2, (convex_measure_eq_of_zmod_lem_510 (W := W) hL).2, low]
  rw [← IsMvpolyPolyMvpolyLePred2, ← low]
  refine ⟨_, o, ?_, fun y hy => h_step_hyp_32370 y (hy.IsTensorLiouvilleLtPred off)⟩
  rw [show convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L') = _ from convex_measure_lt_of_zmod_lem_18 j.le_succ hγ hL']
  exact h_step_hyp_50836 _ fun i => by split_ifs; exacts [hγ i, ConvexMeasureNs1140.const 0]

theorem core_arithmetic_le_lem_3904 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) {x : W.M.F} (hx : ConvexMeasureConeNs2 L x)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) x (convexMeasureDef_818 D (j + 1) γ L)) :
    norm_integral_eq_of_measurable_lem (absDef_484 (zmodZmodDef p j ∘ L) x) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L)) := by
  have he : MatrixLinearNs1134 (zmodZmodDef_58 p j ∘ L) := CombinatoricsGraphVarNs.combinatorics_graph_subset_lem_4 hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, coreArithmeticDef_824, -⟩ := D.flat (CombinatoricsGraphVarNs.combinatorics_graph_lt_lem_636 hL)
  rw [core_arithmetic_eq_lem_21416 hγ hL] at sum_ne_zero_of_abs_lem
  exact convex_measure_le_lem_3418 he (core_arithmetic_eq_lem_3522 hL) (core_arithmetic_eq_lem_7946 hL) (hx.mono (abs_eq_of_zmod_lem_12 L))
    (coreArithmeticDef_824 _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).polynomial_rings_exists_lem he)
    ((convex_measure_eq_lem_2480 hγ).eqv.polynomial_rings_exists_lem (hL.comp (inj_zmod_eq_lem_18 j.le_succ))) sum_ne_zero_of_abs_lem
    fun V hV => convex_measure_exists_lem_304 hγ hL V hV

end Top

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
