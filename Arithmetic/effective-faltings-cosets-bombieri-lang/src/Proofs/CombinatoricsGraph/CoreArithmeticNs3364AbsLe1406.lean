import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_exists_lem_324)

namespace CoreArithmeticLawsNs2
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}

theorem abs_le_lem_1406 (ops : IsCoreArithmeticLePred462) (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) {T : A.M.Sub Unit} {U : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)}
    {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ} (h : a.MatrixLinearNs310 T U ϱ c) (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) (hc : c ≤ c') : a.MatrixLinearNs310 T U h_step_hyp_29182 c' :=
  (ops a hN hS T T U U ϱ h_step_hyp_29182 c c' h).1 h_lt_hyp_82 hc

theorem core_arithmetic_eq_lem_23978 (ops : IsCoreArithmeticLePred462) (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α) (hx : x.CoreArithmeticNs186 fun i => a.MatrixLinearNs310 (f i) (U i) ϱ c)
    (hc : absDef_456 x * (c + 1) ≤ K.Q ^ 9) :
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
    refine abs_le_lem_1406 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : absDef_456 (ArtinGaloisJoinNs.inf x y) = absDef_456 x + absDef_456 y := rfl
    have hpx : 0 < absDef_456 x * (c + 1) := Nat.mul_pos (abs_exists_lem_324 x) c.succ_pos
    have hpy : 0 < absDef_456 y * (c + 1) := Nat.mul_pos (abs_exists_lem_324 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine abs_le_lem_1406 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem core_arithmetic_le_lem_5294 (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (hR : IsCoreArithmeticEqPred2832) (hF : IsCardLePred58) (ops : IsCoreArithmeticLePred462) (hN : K.CoreArithmeticNs1444)
    (hS : WittSubspaceNs8 K dep τ) {T T' : A.M.Sub Unit} {U : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)} {ϱ h_step_hyp_29182 : ℝ} {c c' : ℕ}
    (hT : a.MatrixLinearNs310 T U ϱ c) (hT' : a.MatrixLinearNs310 T' U h_step_hyp_29182 c') (hcc : c + c' ≤ K.Q ^ 9) :
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 2 * (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ h_step_hyp_29182 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, h_not_hyp_12, h₃⟩ :=
    (hF K hN a.F a.F a.IsMatrixLinearExistsPred640 1 a.val_fld_160 (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := core_arithmetic_prop_lem_3032.var
  have hμ : 0 ≤ K.μ := hN.coreArithmeticDef_1400.1.trans hN.coreArithmeticDef_1400.2.1
  have h_le_hyp_2966 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_le_hyp_11280 := hN.core_arithmetic_le_lem_4868 (i := 9) (j := 60) (by norm_num)
    have h1 := hN.core_arithmetic_le_lem_702 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_step_hyp_48220, h_le_hyp_15198⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => coeff_ne_zero_of_val_lem P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right h_le_hyp_2966 hμ
    linarith [hN.exp_eventually_lem_18]
  have hP₁ := h₁ P h_step_hyp_48220 fun h => h_le_hyp_15198 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P h_step_hyp_48220 fun h => h_le_hyp_15198 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P h_step_hyp_48220 fun h => h_le_hyp_15198 (Finset.mem_union_right _ h)
  have h_exp_le_hyp_114 := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.normDef_24.1])
  have hd₁ := hP₁.2 E h_exp_le_hyp_114
  have hd₂ := hP₂.2 E h_exp_le_hyp_114
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ConvexMeasureNs2062.abs_le_lem_772 (A.red P (T ⊔ T')) (U P E)
  have v₂ := ConvexMeasureNs2062.abs_le_lem_772 (A.red P (T ⊓ T')) (U P E)
  have r₁ : ConvexMeasureNs2062.val (A.red P (T ⊔ T')) = ConvexMeasureNs2062.val (T ⊔ T') := A.convex_measure_eq_lem_6836 P _
  have r₂ : ConvexMeasureNs2062.val (A.red P (T ⊓ T')) = ConvexMeasureNs2062.val (T ⊓ T') := A.convex_measure_eq_lem_6836 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show ConvexMeasureNs2062.val (T ⊔ T') - ConvexMeasureNs2062.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end CoreArithmeticLawsNs2

theorem core_arithmetic_le_lem_2734 : IsCoreArithmeticEqPred2956 := by
  intro core_arithmetic_prop_lem_3032 hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ h_step_hyp_29182 c c' hT hT' hcc =>
    CoreArithmeticLawsNs2.core_arithmetic_le_lem_5294 core_arithmetic_prop_lem_3032 hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine CoreArithmeticLawsNs2.abs_le_lem_1406 ops hN hS (CoreArithmeticLawsNs2.core_arithmetic_eq_lem_23978 ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ absDef_456 x := by exact_mod_cast abs_exists_lem_324 x
  nlinarith

end Arithmetic2.E.CoreArithmeticNs3364
