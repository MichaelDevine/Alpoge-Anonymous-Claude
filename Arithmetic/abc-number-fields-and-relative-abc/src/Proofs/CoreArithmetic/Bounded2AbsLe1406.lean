import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (IsZmodZmodExistsPred4)
open Arithmetic2.G (MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_exists_lem_324)

namespace CoreArithmeticNs3946
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}

theorem abs_le_lem_1406 (ops : IsCoreArithmeticLePred462) (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) {T : A.M.Sub Unit}
    {U : coreArithmeticDef_328 K dep} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (h : a.MatrixLinearNs310 T U ϱ c) (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) (hc : c ≤ c') :
    a.MatrixLinearNs310 T U h_step_hyp_29182 c' :=
  (ops a hN hS T T U U ϱ h_step_hyp_29182 c c' h).1 h_lt_hyp_82 hc

theorem core_arithmetic_eq_lem_23978 (ops : IsCoreArithmeticLePred462) (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → coreArithmeticDef_328 K dep) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 fun i => a.MatrixLinearNs310 (f i) (U i) ϱ c) (hc : absDef_456 x * (c + 1) ≤ K.Q ^ 9) :
    a.MatrixLinearNs310 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (absDef_456 x * ϱ + ((absDef_456 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (absDef_456 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact abs_le_lem_1406 ops hN hS hx (by simp [absDef_456]) (by simp [absDef_456])
  | sup x y ihx ihy =>
    have hw : absDef_456 (ArtinGaloisJoinNs.sup x y) = absDef_456 x + absDef_456 y := rfl
    have hpx : 0 < absDef_456 x * (c + 1) := Nat.mul_pos (abs_exists_lem_324 x) c.succ_pos
    have hpy : 0 < absDef_456 y * (c + 1) := Nat.mul_pos (abs_exists_lem_324 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine abs_le_lem_1406 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : absDef_456 (ArtinGaloisJoinNs.inf x y) = absDef_456 x + absDef_456 y := rfl
    have hpx : 0 < absDef_456 x * (c + 1) := Nat.mul_pos (abs_exists_lem_324 x) c.succ_pos
    have hpy : 0 < absDef_456 y * (c + 1) := Nat.mul_pos (abs_exists_lem_324 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine abs_le_lem_1406 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem core_arithmetic_le_lem_5294 (convexMeasureDef_102 : IsCoreArithmeticEqPred2042) (hR : IsCoreArithmeticEqPred2832) (box : CoreArithmeticNs1594) (ops : IsCoreArithmeticLePred462)
    (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) {T T' : A.M.Sub Unit} {U : coreArithmeticDef_328 K dep} {ϱ h_step_hyp_29182 : ℝ}
    {c c' : ℕ} (hT : a.MatrixLinearNs310 T U ϱ c) (hT' : a.MatrixLinearNs310 T' U h_step_hyp_29182 c') (hcc : c + c' ≤ K.Q ^ 9) :
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 2 * (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ h_step_hyp_29182 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have sumDef_588 : K.S.ConvexMeasureNs1988 a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.coreArithmeticDef_1400.1).trans hN.coreArithmeticDef_1400.2.1
  have h_le_hyp_2966 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_eq_hyp_32 : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.prop_fld_278; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.prop_fld_278; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_step_hyp_48220, hP₁, hP₂⟩ := (convexMeasureDef_102 K.S).card_exists_fld ((convexMeasureDef_102 K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right h_le_hyp_2966 hμ
    push_cast at hm ⊢
    linarith [hN.exp_eventually_lem_18])
  obtain ⟨E, hE⟩ := sumDef_588 P h_step_hyp_48220
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E h_exp_le_hyp_114
  have hd₂ := hP₂ E h_exp_le_hyp_114
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ConvexMeasureNs2062.abs_le_lem_772 (A.zmodZmodDef P (T ⊔ T')) (U P E)
  have v₂ := ConvexMeasureNs2062.abs_le_lem_772 (A.zmodZmodDef P (T ⊓ T')) (U P E)
  have r₁ : ConvexMeasureNs2062.val (A.zmodZmodDef P (T ⊔ T')) = ConvexMeasureNs2062.val (T ⊔ T') := A.convex_measure_eq_lem_6836 P _
  have r₂ : ConvexMeasureNs2062.val (A.zmodZmodDef P (T ⊓ T')) = ConvexMeasureNs2062.val (T ⊓ T') := A.convex_measure_eq_lem_6836 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change ConvexMeasureNs2062.val (T ⊔ T') - ConvexMeasureNs2062.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end CoreArithmeticNs3946

theorem core_arithmetic_le_lem_2734 : IsCoreArithmeticEqPred2956 := by
  intro convexMeasureDef_102 hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ h_step_hyp_29182 c c' hT hT' hcc =>
    CoreArithmeticNs3946.core_arithmetic_le_lem_5294 convexMeasureDef_102 hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine CoreArithmeticNs3946.abs_le_lem_1406 ops hN hS (CoreArithmeticNs3946.core_arithmetic_eq_lem_23978 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ absDef_456 x := by exact_mod_cast abs_exists_lem_324 x
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
