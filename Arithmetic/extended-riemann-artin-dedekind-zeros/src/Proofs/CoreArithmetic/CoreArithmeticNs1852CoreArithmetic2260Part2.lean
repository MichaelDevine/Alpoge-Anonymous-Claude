module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs1004Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
open CoreArithmeticNs552

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev coreArithmeticDef_2260 (pos : Λ → EuclideanPlaneR2) (u : ℕ) :=
  expDef_2 (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def IsInjSumExistsPred8 (pos : Λ → EuclideanPlaneR2) (hm : TensorLiouvilleTellNs κ → Λ) (h : ℕ) : Prop :=
  ∀ load : ConvexMeasureIncNs (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : ConvexMeasureIndexNs2 (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false)))) (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (coreArithmeticDef_58 e))) (pos (hm (matrix_linear_exists_lem_612 e))) ≤ 3

theorem core_arithmetic_prop_of_log_inj_lem_4 [Nontrivial Λ] {pos : Λ → EuclideanPlaneR2} (hpos : Function.Injective pos)
    {hm : TensorLiouvilleTellNs κ → Λ} (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : ConvexMeasureIncNs (κ * h) → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs (κ * h) → Fin 4 → ℕ) (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, CoreArithmeticNs2092 H (R s) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    CoreArithmeticNs2092 (H ^ (κ * h) ^ 2) (push (hm ∘ matrix_linear_exists_lem_612) (sum_prod_eq_of_mvpoly_poly_lem R)) (tensorPower m (coreArithmeticDef_2260 pos u)) := by
  obtain ⟨π, hπ, h_val_hyp_198⟩ := matrix_linear_eq_lem_10524 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  have : ∀ w : ConvexMeasureIncNs (κ * h) × Fin 4 ⊕ TensorLiouvilleTellNs (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, log_height_finrank_log_le_lem_8 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  have hab (a b : Λ) : a = b ∨ (a, b) ∈ (univ : Finset Λ).offDiag ∧
      dist (pos (a, b).1) (pos (a, b).2) ≤ dist (pos a) (pos b) :=
    (eq_or_ne a b).imp_right fun h => ⟨by simpa using h, le_rfl⟩
  refine (core_arithmetic_prop_lem_1464 R sz log_height_finrank_log_le_lem_8 hR π (hm ∘ matrix_linear_exists_lem_612)).core_arithmetic_eq_lem_3610 (core_arithmetic_prop_of_log_card_lem_10 _ _
    (Sum.elim (fun w => dist (pos (π (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 false))))
      (pos (π (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 true)))))
      fun e => dist (pos (π (coreArithmeticDef_58 e))) (pos (hm (matrix_linear_exists_lem_612 e))))
    ?_ (by exact_mod_cast hu) ?_ (by rintro (w | e) <;> exact dist_nonneg)
    (by rintro (w | e) <;> exact hab _ _) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by simpa using hab⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by simpa using he))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ => sum_le_sum fun i _ => ?_).trans hπ) ?_
    · show dist (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false)))) (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h_val_hyp_198 e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : TensorLiouvilleTellNs (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp only [Fintype.card_fin, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring

theorem sum_le_lem_454 {g J : ℕ} (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → CoreArithmeticNs2632 g k} (hτ : τ ∈ abs_le_lem_984 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : ConvexMeasureIncNs g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  simp only [abs_le_lem_984, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ' : Real.log J ≤ u / 100 * Real.log 2 := by
    refine (Real.log_le_log (by exact_mod_cast h_lt_hyp_1466) matrix_eq_zero_lem_168).trans_eq ?_
    rw [Real.log_rpow two_pos]; ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    have : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by
      rw [sum_add_distrib]; generalize k * g ^ 2 = a at *; omega
    exact_mod_cast this
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * Real.log 2 + 3 * k * Real.log J +
        2 * u * Real.log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ => (hx s).trans_eq ?_
        have := hs 0 s
        simp only [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * Real.log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * Real.log 2)]

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
