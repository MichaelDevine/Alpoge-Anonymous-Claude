module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2066
public import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_eq_lem_23270 {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) :
    LipschitzWith (Real.toNNReal (norm_integral_eq_of_measurable_lem x)) fun y : FilteredRingGrading L => tensorLiouvilleDef_126 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (convex_measure_eq_zero_lem_728 x)]
  exact abs_le_lem_896 x y y'


theorem convex_measure_le_lem_3814 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ MatrixLinearNs1896.const (⊤ : M.Sub Unit) :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372 e]; exact le_top

theorem mono_eventually_lem_6 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_694 e]; exact bot_le

theorem convex_measure_ne_zero_lem_80 {K : Type} [Field K] (s : OnePoint K) : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem core_arithmetic_le_lem_2598 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end AnalyticZeroFree
