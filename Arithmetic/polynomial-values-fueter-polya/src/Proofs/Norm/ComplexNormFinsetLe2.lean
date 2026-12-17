module
public import Proofs.Complex.ComplexMod12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

open Classical in
private theorem sum_le_of_finset_card_lem_7 {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem norm_sum_eq_of_complex_lem_3 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ finsetDef_77 d n ×ˢ finsetDef_77 d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = complexNormSumDef_2 d n a ^ 2 := by
  rw [Finset.sum_product, complexNormSumDef_2, sq (∑ x ∈ finsetDef_77 d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem card_mem_lem_3 (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {aux_sym_4713 : (Fin d → ℤ) × (Fin d → ℤ) | aux_sym_4713.1 ∈ finsetDef_77 d n ∧ aux_sym_4713.2 ∈ finsetDef_77 d n ∧ Q aux_sym_4713}.ncard =
      ((finsetDef_77 d n ×ˢ finsetDef_77 d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext aux_sym_4713
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem norm_sum_eq_of_complex_lem_10 (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    complexNormSumDef_9 d n R a = ∑ x ∈ finsetDef_77 d n ×ˢ finsetDef_77 d n, ∑ y ∈ finsetDef_77 d n ×ˢ finsetDef_77 d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [complexNormSumDef_9, Finset.sum_product]

theorem aux_sym_9457 : AuxNs226 := by
  classical
  intro d n R K a h₁ h₂
  set T := finsetDef_77 d n ×ˢ finsetDef_77 d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = complexNormSumDef_2 d n a ^ 2 := norm_sum_eq_of_complex_lem_3 d n a
  have h_step_35130 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * complexNormSumDef_2 d n a ^ 2 := by
    rw [← hsum]
    refine sum_le_of_finset_card_lem_7 T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [card_mem_lem_3] using hx'
  have h_step_29447 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * complexNormSumDef_2 d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine sum_le_of_finset_card_lem_7 T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [card_mem_lem_3] using hy'
  rw [norm_sum_eq_of_complex_lem_10]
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
    _ ≤ 2⁻¹ * (K * complexNormSumDef_2 d n a ^ 2) + 2⁻¹ * (K * complexNormSumDef_2 d n a ^ 2) := by gcongr
    _ = K * complexNormSumDef_2 d n a ^ 2 := by ring

end aux_sym_5167.AuxNs6785.aux_sym_5642
