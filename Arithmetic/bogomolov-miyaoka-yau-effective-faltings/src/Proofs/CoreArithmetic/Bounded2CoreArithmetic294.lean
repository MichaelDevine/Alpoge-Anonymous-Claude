import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 CoreArithmeticNs822)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs1082

variable {𝒜 : Type}

def coreArithmeticDef_294 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem core_arithmetic_eq_lem_2514 (u : ℕ) : CoreArithmeticEvalNs (coreArithmeticDef_294 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [coreArithmeticDef_294, Pi.add_apply]
    ring
  · funext α
    simp [coreArithmeticDef_294]

theorem core_arithmetic_eq_lem_8212 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    IsCoreArithmeticPropPred62 (coreArithmeticDef_294 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨core_arithmetic_eq_lem_2514 u, fun _ v => ?_⟩
  simp only [sum_eq_lem_32, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_294,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

end CoreArithmeticNs1082

open CoreArithmeticNs1082 in
theorem core_arithmetic_eq_lem_19100 : IsCoreArithmeticEqPred200 := by
  intro val_fld_2900 val_fld_6316 val_fld_3296 val_fld_4566 finish A n L hL 𝒜 _ _ z z₁ w a u D c h_step_hyp_7150 hu hz hlift
    Z IsConvexMeasureExistsPred82
  obtain ⟨-, -, -, -, -, -, -, convex_measure_eq_lem_940, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    convex_measure_eq_lem_6766, -, -, -, convex_measure_eq_lem_704⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_step_hyp_7150.card
  have matrix_linear_eq_lem_5150 : Real.exp (-L.x) ≤ Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.normDef_24.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_eq_hyp_2926 := hL.normDef_24.2.2.1
  have h_step_hyp_8424 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have val_fld_4070 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.artinGaloisDef_1300 - L.x)).le
  have h_step_hyp_47216 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
          mul_le_mul h1 matrix_linear_eq_lem_5150 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_eq_hyp_2926
  have h_step_hyp_60350 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π := by
    refine le_trans ?_ h_eq_hyp_2926
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have matrix_eq_zero_lem_168 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold CoreArithmeticGeneratorsNs.h; positivity
  have hε : 0 ≤ L.ε := by unfold CoreArithmeticGeneratorsNs.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.coreArithmeticDef_1400.2.2.1
  obtain ⟨V, I, -, hV⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) z₂
  have hVc : ConvexMeasureNs2086 V z₂ 0 := core_arithmetic_prop_lem_1916 hV
  obtain ⟨y, hy, h_step_hyp_11284⟩ := hlift V hVc
  have prod_prop_lem := val_fld_4566 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
               (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : matrix_linear_exists_lem_20 (fun v α => v (.inl α) + u * v (.inr α)) V = matrix_linear_exists_lem_20 (coreArithmeticDef_294 u) V := rfl
  rw [happ] at prod_prop_lem
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_704 _ Z z _ 0 prod_prop_lem IsConvexMeasureExistsPred82
  have hoff : MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 (coreArithmeticDef_294 u) V)) Z L.π := by
    unfold MatrixLinearNs2764 at hg ⊢
    linarith
  have sumDef_588 : L.S.ConvexMeasureNs1988 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (val_fld_3296 V z₂ L.x hVc).1 L.S h_step_hyp_7150.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP
    exact ⟨E, convex_measure_eq_lem_6766 _ V E _ _ hE h_step_hyp_60350⟩
  have hrep : L.S.MatrixLinearCommNs V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (val_fld_2900 L.S).mono h_step_hyp_11284 le_rfl fun P hP hq => ?_
    exact (val_fld_6316 L.S P V _ a y _ _ hP hq).sum_ne_zero_of_abs_lem y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.normDef_24.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_step_hyp_13158⟩ :=
    finish L hL V Z (coreArithmeticDef_294 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep sumDef_588 (fun α => hVc.1 α) hoff (core_arithmetic_eq_lem_8212 u w)
    (by have := h_step_hyp_7150.card; rw [Fintype.card_sum] at this; omega) h_step_hyp_7150.sum
  refine ⟨y', hy', (val_fld_2900 L.S).mono h_step_hyp_13158 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (val_fld_6316 L.S P Z _ a y' _ _ hP hq).sum_ne_zero_of_abs_lem y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
