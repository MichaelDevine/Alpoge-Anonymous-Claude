module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMem52Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1222MonoIntegralLePart2
import Proofs.MatrixLinear.ConvexMeasureNs1222MatrixMem52
import Proofs.CoreArithmetic.ConvexMeasureNs56CoreArithmeticEqPart2
import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
open ConvexMeasureNs1222 Closed2

theorem ConvexMeasureNs1222.integrable_abs_eq_lem (d β : ℝ) :
    Integrable fun b => IsAbsLePred54 d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrable_integral_eq_zero_lem d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N}

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q)
include hQ hf hp hs

theorem convex_measure_le_lem_1854 (b : ℝ) : R.primePrimeDef_28 s b ∈ R.T.C ρ :=
  convex_measure_mem_of_matrix_lem_4 s.v fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1.1

theorem convex_measure_le_lem_1110 (b : ℝ) : R.primePrimeDef_28 s b ≤ R.T.o.pow ρ :=
  sum_le_lem_224 fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1

theorem convex_measure_lt_lem_342 : Antitone (R.primePrimeDef_28 s) := fun _ _ h =>
  ConvexMeasureNs266.matrix_linear_le_lem_10 s.v fun i => R.exp_lt_lem_10 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem integrable_card_le_lem {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.primePrimeDef_28 (s.tensorLiouvilleDef_6 ξ) b = R.primePrimeDef_28 s (b / ξ) := by
  refine congrArg (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v) (funext fun i => ?_)
  rw [← R.log_eq_lem_204 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrable_card_lt_lem_4 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => IsAbsLePred54 (s.x i).norm (b - s.β i)
  have h_step_hyp_47740 : ∀ i b, R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.ConvexMeasureNs26 (R.convex_measure_eq_lem_4730 (s.x i) (b - s.β i)) := fun b i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [h_step_hyp_47740] using (sum_le_lem_1384 (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [h_step_hyp_47740] using (high b).trans (sum_le_lem_908 (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [ConvexMeasureNs266.mono_card_le_lem_4] using ConvexMeasureNs266.matrix_linear_le_lem_2200 (R.convex_measure_le_lem_1854 hQ hf hp hs b) convex_measure_le_lem_3976 le_rfl
      (R.convex_measure_le_lem_1110 hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrable_abs_eq_lem _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrable_abs_eq_lem _ _).abs)
  refine bound.mono' ((anti.measurable.sub (mono_integral_le_lem (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem integrable_card_lt_lem_6 : Antitone fun b => R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b) := fun _ _ h =>
  core_arithmetic_subset_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs _) (R.convex_measure_le_lem_1854 hQ hf hp hs _) (R.convex_measure_le_lem_1110 hQ hf hp hs _) (R.convex_measure_lt_lem_342 hQ hf hp hs h)

theorem integrable_card_lt_lem :
    Integrable fun b => R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs (fun _ _ h => ConvexMeasureNs266.matrix_linear_le_lem_2200 (R.convex_measure_le_lem_1854 hQ hf hp hs _)
    (R.convex_measure_le_lem_1854 hQ hf hp hs _) (R.convex_measure_le_lem_1110 hQ hf hp hs _) (R.convex_measure_lt_lem_342 hQ hf hp hs h)) one_pos
    (fun b => convex_measure_le_lem_3724 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_card_lt_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_card_lt_lem_4 hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (ConvexMeasureNs266.core_arithmetic_le_lem_2394 (R.convex_measure_le_lem_1110 hQ hf hp hs _) (R.convex_measure_lt_lem_342 hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => convex_measure_le_lem_3724 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b) hφ

private theorem convex_measure_le_lem_1634 (b : ℝ) :
    R.T.tensorPower (-b) (R.primePrimeDef_28 s b) ≤ CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => R.T.tensorPower (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.convex_measure_eq_lem_4730 (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1.1
  rw [ConvexMeasureNs1674.primePrimeDef_28, convex_measure_eq_of_matrix_lem_144 _ _ mem]
  refine ConvexMeasureNs266.matrix_linear_le_lem_10 s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, core_arithmetic_eq_lem_15122 _ _ (mem i),
    submodule_abs_le_lem_32 _ (R.T.submodule_lt_lem_10 _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.convex_measure_eq_lem_6252 hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem card_integral_le_lem_6 : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v (fun i => R.T.tensorPower (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := convex_measure_mem_of_matrix_lem_4 s.v fun i => R.T.submodule_lt_lem_10 (-s.β i) _ (R.mem _ (hs.1 i))
  exact matrix_linear_mem_lem_2784 hC fun φ => card_integral_le_of_integrable_lem (core_arithmetic_le_lem_6302 φ hC) (R.convex_measure_le_lem_1854 hQ hf hp hs)
    (R.convex_measure_le_lem_1110 hQ hf hp hs) (R.convex_measure_lt_lem_342 hQ hf hp hs)
    (fun b => (R.convex_measure_le_lem_1634 hQ hf hp hs b).trans (core_arithmetic_le_lem_3282 φ _)) one_pos (R.integrable_card_lt_lem_2 hQ hf hp hs one_pos)

theorem card_integral_le_lem_2 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ card_integral_le_of_integrable_lem (R.card_integral_le_lem_6 hQ hf hp hs) (R.convex_measure_le_lem_1854 hQ hf hp hs) (R.convex_measure_le_lem_1110 hQ hf hp hs)
    (R.convex_measure_lt_lem_342 hQ hf hp hs) (R.convex_measure_le_lem_1634 hQ hf hp hs) hφ (R.integrable_card_lt_lem_2 hQ hf hp hs hφ)

theorem card_integral_le_lem :
    f s ≤ ∫ b, (R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => tendsto_le_lem_8 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b)
  obtain ⟨n, prop_fld_1452, hn, convex_measure_eq_lem_7024⟩ := Closed2.card_integral_exists_of_integrable_lem (fun b => (hS b).1) (R.integrable_card_lt_lem_6 hQ hf hp hs)
    (R.integrable_card_lt_lem hQ hf hp hs)
  have prop_fld_2238 : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.tensorPower (-t) X ≤ n ↔ X ≤ R.T.tensorPower t n := fun hX t => by
    rw [← submodule_abs_le_lem_32 (-t) hX (R.T.submodule_lt_lem_10 t n prop_fld_2238), ← core_arithmetic_eq_lem_15122 _ _ prop_fld_2238, neg_add_cancel, convex_measure_mem_lem_46 prop_fld_2238]
  rw [← R.value s hs, ← convex_measure_eq_lem_7024]
  refine ConvexMeasureNs56.tendsto_mono_exists_lem_4 prop_fld_1452 (R.card_integral_le_lem_6 hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have h_mem_hyp_3566 : ∀ b, R.convex_measure_eq_lem_4730 (s.x i) b ∈ R.T.C Unit := fun b => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) b).1.1
  have h_step_hyp_36488 : ∀ {V}, V ∈ R.T.C Unit → CoreArithmeticNs170.Sub.suppSumDef (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.matrix_mem_fld_2 _ _ h
  rw [← convex_measure_eq_lem_5858 _ _ (R.mem _ (hs.1 i))]
  refine (up (h_step_hyp_36488 (R.mem _ (hs.1 i))) _).2 (convex_measure_le_lem_1164 h_mem_hyp_3566 (R.convex_measure_eq_lem_6252 hQ hf hp (hs.1 i)) _
    (R.T.submodule_lt_lem_10 _ n prop_fld_2238) fun b => (up (R.T.submodule_lt_lem_10 _ _ (h_step_hyp_36488 (h_mem_hyp_3566 b))) _).1 ?_)
  rw [← core_arithmetic_eq_lem_15122 _ _ (h_step_hyp_36488 (h_mem_hyp_3566 b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((submodule_abs_le_lem_32 _ (h_step_hyp_36488 (h_mem_hyp_3566 b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := ConvexMeasureNs266.matrix_le_lem_164 s.v (fun k => R.convex_measure_eq_lem_4730 (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end ConvexMeasureNs1674

end PlacedTensorLiouville
