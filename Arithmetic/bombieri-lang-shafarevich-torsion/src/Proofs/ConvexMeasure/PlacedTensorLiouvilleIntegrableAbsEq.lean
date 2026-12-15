module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMem52
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1222MonoIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs1222MatrixMem52
import Proofs.CoreArithmetic.ConvexMeasureNs56CoreArithmeticEq
import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
open ConvexMeasureNs1222 Closed2

theorem ConvexMeasureNs1222.integrable_abs_eq_lem (d β : ℝ) :
    Integrable fun b => IsAbsLePred54 d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => mono_integral_le_lem zero_le_one (sub_le_sub_right h β))
      (mono_integral_le_lem zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_integral_eq_zero_lem d).comp_sub_right β).add steps

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N}

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q)
include hQ hf hp hs

theorem convex_measure_le_lem_1854 (b : ℝ) : R.primePrimeDef_28 s b ∈ R.T.C ρ := convex_measure_mem_of_matrix_lem_4 _ fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1.1

theorem convex_measure_le_lem_1110 (b : ℝ) : R.primePrimeDef_28 s b ≤ R.T.o.pow ρ := sum_le_lem_224 fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1

theorem convex_measure_lt_lem_342 : Antitone (R.primePrimeDef_28 s) := fun _ _ h =>
  ConvexMeasureNs266.matrix_linear_le_lem_10 _ fun i => R.exp_lt_lem_10 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem integrable_card_le_lem {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.primePrimeDef_28 (s.tensorLiouvilleDef_6 ξ) b = R.primePrimeDef_28 s (b / ξ) := by
  refine congrArg (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v) (funext fun i => ?_)
  rw [← R.log_eq_lem_204 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_card_lt_lem_4 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (mono_integral_le_lem (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_abs_eq_lem (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_abs_eq_lem (s.x i).norm (s.β i)).abs)
  · have h := (sum_le_lem_1384 (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (matrix_card_le_lem_14 (tendsto_le_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs b)
        (R.convex_measure_le_lem_1110 hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((sum_le_lem_908 fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem integrable_card_lt_lem_6 : Antitone fun b => R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b) := fun x y h =>
  core_arithmetic_subset_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs y) (R.convex_measure_le_lem_1854 hQ hf hp hs x) (R.convex_measure_le_lem_1110 hQ hf hp hs x)
    (R.convex_measure_lt_lem_342 hQ hf hp hs h)

theorem integrable_card_lt_lem :
    Integrable fun b => R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs
    (fun x _ h => ConvexMeasureNs56.core_arithmetic_le_lem_2394 (tendsto_le_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs x) (R.convex_measure_le_lem_1110 hQ hf hp hs x)).1.2.1
      (R.integrable_card_lt_lem_6 hQ hf hp hs h) zero_le_one) one_pos
    (fun b => convex_measure_le_lem_3724 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_card_lt_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (ConvexMeasureNs56.core_arithmetic_le_lem_2394 (R.convex_measure_le_lem_1110 hQ hf hp hs x) (R.convex_measure_lt_lem_342 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => convex_measure_le_lem_3724 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem card_integral_le_lem_6 : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v (fun i => R.T.tensorPower (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toConvexMeasureNs1682.abs_le_lem_318 (matrix_mem_lem_40 hs.2) fun i => tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hs.1 i))

theorem card_integral_le_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine card_integral_le_of_integrable_lem (R.card_integral_le_lem_6 hs) (R.convex_measure_le_lem_1854 hQ hf hp hs) (R.convex_measure_le_lem_1110 hQ hf hp hs)
    (R.convex_measure_lt_lem_342 hQ hf hp hs) (fun b => ?_) hφ (R.integrable_card_lt_lem_2 hQ hf hp hs hφ)
  have mem := fun i b => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) b).1.1
  rw [primePrimeDef_28, convex_measure_eq_of_matrix_lem_144 _ _ fun i => mem i _]
  refine ConvexMeasureNs266.matrix_linear_le_lem_10 _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, core_arithmetic_eq_lem_15122 _ _ (mem i _)]
  exact (submodule_abs_le_lem_32 _ (R.T.submodule_lt_lem_10 _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.convex_measure_eq_lem_6252 hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem card_integral_le_lem :
    f s ≤ ∫ b, (R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => tendsto_le_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b)
  have mem := fun i b => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, convex_measure_eq_lem_7024⟩ := card_integral_exists_of_integrable_lem (fun b => (sat b).1) (R.integrable_card_lt_lem_6 hQ hf hp hs)
    (R.integrable_card_lt_lem hQ hf hp hs)
  rw [← R.value s hs, ← convex_measure_eq_lem_7024]
  refine ConvexMeasureNs56.tendsto_mono_exists_lem_4 hn (R.card_integral_le_lem_6 hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.submodule_lt_lem_10 (s.β i) n sup.1
  have le : (R.U (s.x i)).suppSumDef (fun j => s.v j i) ≤ R.T.tensorPower (s.β i) n := by
    refine convex_measure_le_lem_1164 (mem i) (R.convex_measure_eq_lem_6252 hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.convex_measure_eq_lem_4730 (s.x i) b).suppSumDef (fun j => s.v j i) ≤ R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, primePrimeDef_28] using
        ConvexMeasureNs266.matrix_le_lem_164 s.v (fun i' => R.convex_measure_eq_lem_4730 (s.x i') (b + s.β i - s.β i')) i
    refine ((submodule_abs_le_lem_32 _ (R.T.matrix_mem_fld_2 _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, core_arithmetic_eq_lem_15122 _ _ (sat _).1.1]
    exact (submodule_abs_le_lem_32 _ (R.T.submodule_lt_lem_10 _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have IsIdealCardAbsExistsPred := (submodule_abs_le_lem_32 (-s.β i) (R.T.matrix_mem_fld_2 _ _ hU) hn').2 le
  rw [← core_arithmetic_eq_lem_15122 _ _ sup.1, neg_add_cancel, convex_measure_mem_lem_46 sup.1] at IsIdealCardAbsExistsPred
  exact (convex_measure_eq_lem_5858 _ _ hU).ge.trans IsIdealCardAbsExistsPred
end ConvexMeasureNs1674

end PlacedTensorLiouville
