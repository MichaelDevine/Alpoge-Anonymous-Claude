module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs1004
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
open CoreArithmeticNs552

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev coreArithmeticDef_2260 (pos : Λ → EuclideanPlaneR2) (u : ℕ) :=
  expDef_2 (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def IsInjSumExistsPred8 (pos : Λ → EuclideanPlaneR2) (hm : TensorLiouvilleTellNs κ → Λ) (h : ℕ) : Prop :=
  ∀ load : ConvexMeasureIncNs (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : ConvexMeasureIndexNs2 (κ * h) → Λ,
    ∑ s, ∑ i, load s i * dist (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false)))) (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (coreArithmeticDef_58 e))) (pos (hm (matrix_linear_exists_lem_612 e))) ≤ 3

theorem core_arithmetic_prop_of_log_inj_lem_4 [Nontrivial Λ] {pos : Λ → EuclideanPlaneR2} (hpos : Function.Injective pos) {hm : TensorLiouvilleTellNs κ → Λ}
    (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : ConvexMeasureIncNs (κ * h) → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs (κ * h) → Fin 4 → ℕ) (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, CoreArithmeticNs2092 H (R s) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    CoreArithmeticNs2092 (H ^ (κ * h) ^ 2) (push (hm ∘ matrix_linear_exists_lem_612) (sum_prod_eq_of_mvpoly_poly_lem R)) (tensorPower m (coreArithmeticDef_2260 pos u)) := by
  obtain ⟨π, core_arithmetic_prop_lem_2620, IsTensorLiouvillePropPred10⟩ := matrix_linear_eq_lem_10524 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (core_arithmetic_prop_lem_1464 R sz log_height_finrank_log_le_lem_8 hR π (hm ∘ matrix_linear_exists_lem_612)).core_arithmetic_eq_lem_3610 ?_
  have coeff_ne_zero_of_val_lem : ∀ w : ConvexMeasureIncNs (κ * h) × Fin 4 ⊕ TensorLiouvilleTellNs (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, log_height_finrank_log_le_lem_8 _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : ConvexMeasureIncNs (κ * h) × Fin 4 ⊕ TensorLiouvilleTellNs (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 b))) fun e b => cond b ((hm ∘ matrix_linear_exists_lem_612) e) (π (coreArithmeticDef_58 e)) with abs_exists_lem_488
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine core_arithmetic_prop_of_log_card_lem_10 en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [abs_exists_lem_488, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using core_arithmetic_prop_lem_2620
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : TensorLiouvilleTellNs (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (IsTensorLiouvillePropPred10 e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (TensorLiouvilleTellNs (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem sum_le_lem_454 {g J : ℕ} (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → CoreArithmeticNs2632 g k} (hτ : τ ∈ abs_le_lem_984 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : ConvexMeasureIncNs g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [abs_le_lem_984, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have diff_on_diff_exists_lem_8 : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast h_lt_hyp_1466) matrix_eq_zero_lem_168
  have h_prod_mem_hyp_4 : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
