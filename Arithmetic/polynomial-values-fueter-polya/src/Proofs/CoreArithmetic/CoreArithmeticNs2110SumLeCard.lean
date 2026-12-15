module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

open Classical in
private theorem sum_le_of_card_lem_32 {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem norm_sum_mem_lem_2 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ coreArithmeticDef_496 d n ×ˢ coreArithmeticDef_496 d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = normSumDef_2 d n a ^ 2 := by
  rw [Finset.sum_product, normSumDef_2, sq (∑ x ∈ coreArithmeticDef_496 d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem card_ncard_abs_mem_lem (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {matrixLinearDef_666 : (Fin d → ℤ) × (Fin d → ℤ) | matrixLinearDef_666.1 ∈ coreArithmeticDef_496 d n ∧ matrixLinearDef_666.2 ∈ coreArithmeticDef_496 d n ∧ Q matrixLinearDef_666}.ncard =
      ((coreArithmeticDef_496 d n ×ˢ coreArithmeticDef_496 d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext matrixLinearDef_666
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem norm_sum_mem_lem_8 (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    coreArithmeticDef_2580 d n R a = ∑ x ∈ coreArithmeticDef_496 d n ×ˢ coreArithmeticDef_496 d n, ∑ y ∈ coreArithmeticDef_496 d n ×ˢ coreArithmeticDef_496 d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [coreArithmeticDef_2580, Finset.sum_product]

theorem matrix_det_eq_lem_316 : CoreArithmeticNs110 := by
  classical
  intro d n R K a h₁ h₂
  set T := coreArithmeticDef_496 d n ×ˢ coreArithmeticDef_496 d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = normSumDef_2 d n a ^ 2 := norm_sum_mem_lem_2 d n a
  have h_eq_hyp_6100 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * normSumDef_2 d n a ^ 2 := by
    rw [← hsum]
    refine sum_le_of_card_lem_32 T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [card_ncard_abs_mem_lem] using hx'
  have h_mem_hyp_2252 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * normSumDef_2 d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine sum_le_of_card_lem_32 T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [card_ncard_abs_mem_lem] using hy'
  rw [norm_sum_mem_lem_8]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * normSumDef_2 d n a ^ 2) + 2⁻¹ * (K * normSumDef_2 d n a ^ 2) := by gcongr
    _ = K * normSumDef_2 d n a ^ 2 := by ring

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
