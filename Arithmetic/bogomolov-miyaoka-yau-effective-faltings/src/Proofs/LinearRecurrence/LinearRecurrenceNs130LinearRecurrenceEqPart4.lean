import Proofs.CoreArithmetic.LinearRecurrenceNs130Sum462

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {k d : ℕ} {κ : ℂ}

theorem linear_recurrence_eq_lem_768 (κ : ℂ) (u : Plane k d) : coeff_le_lem_2 (u.tensorLiouvilleDef_6 κ).2 = (coeff_le_lem_2 u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, coeff_nat_deg_lt_lem]
  simp only [coeff_le_lem_2, Plane.tensorLiouvilleDef_6, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, add_mul, Finset.sum_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, pow_mul, mul_comm]
  · simp

theorem convex_measure_eq_lem_3224 (κ : ℂ) (u : Plane k d) (T : ℂ) (hk : 0 < k) :
    (u.tensorLiouvilleDef_6 κ).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, nat_deg_eq_lem_136 hk]
  simp only [Plane.F, Plane.tensorLiouvilleDef_6, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have matrix_linear_eq_lem_5150 : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, matrix_linear_eq_lem_5150]
    ring
  · simp

theorem separable_iff_lem_4 {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) : (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem card_norm_eq_lem_2 (hκ : κ ≠ 0) (hk : 0 < k) (u : Plane k d) (β : ℂ) (r : ℝ) :
    Nat.card (ConnectedComponents ((u.tensorLiouvilleDef_6 κ).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))) := by
  have hk₁ := pow_ne_zero k hκ
  have hk₂ := pow_ne_zero (k + 1) hκ
  have e : u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) ≃ₜ (u.tensorLiouvilleDef_6 κ).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}) := by
    refine ((Homeomorph.mulLeft₀ _ hk₁).prodCongr (Homeomorph.mulLeft₀ _ hk₂)).subtype fun z => ?_
    change _ ∧ _ ∧ _ ↔ (κ ^ k * z.1 ∈ _) ∧ ((u.tensorLiouvilleDef_6 κ).F (κ ^ k * z.1)).Separable ∧
      ((u.tensorLiouvilleDef_6 κ).F (κ ^ k * z.1)).IsRoot (κ ^ (k + 1) * z.2)
    rw [convex_measure_eq_lem_3224 κ u _ hk, separable_iff_lem_4 hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
      mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]
    simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, dist_eq_norm, ← mul_sub, norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.2 hk₁), mul_right_inj' hk₁]
  refine (Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => ?_).toEquiv).symm
  exact e.isConnected_preimage.2 isConnected_singleton

theorem linear_recurrence_iff_lem_110 (hκ : κ ≠ 0) (hk : 0 < k) (u : Plane k d) (β : ℂ) (n : ℕ) :
    (u.tensorLiouvilleDef_6 κ).IsCardEventuallyPred2 (κ ^ k * β) n ↔ u.IsCardEventuallyPred2 β n := by
  have hc : 0 < ‖κ ^ k‖ := norm_pos_iff.2 (pow_ne_zero k hκ)
  refine ⟨fun h => (eventually_nhdsGT_zero_mul_left hc h).mono fun r hr => ?_,
    fun h => (eventually_nhdsGT_zero_mul_left (inv_pos.2 hc) h).mono fun r hr => ?_⟩
  · rw [← card_norm_eq_lem_2 hκ hk, hr]
  · rw [← card_norm_eq_lem_2 hκ hk, mul_inv_cancel_left₀ hc.ne'] at hr
    exact hr

theorem linear_recurrence_iff_lem_96 (hκ : κ ≠ 0) (hk : 0 < k) (u : Plane k d) : (u.tensorLiouvilleDef_6 κ).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74 := by
  have hk' := pow_ne_zero k hκ
  refine (mul_left_surjective₀ hk').forall.trans (forall_congr' fun β => exists_congr fun n => ?_)
  rw [linear_recurrence_iff_lem_110 hκ hk, linear_recurrence_eq_lem_768, rootMultiplicity_scaleRoots _ hk'.isUnit.isRegular.left]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
