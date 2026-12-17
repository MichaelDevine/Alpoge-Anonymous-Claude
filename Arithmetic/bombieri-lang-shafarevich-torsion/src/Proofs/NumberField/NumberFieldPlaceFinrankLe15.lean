import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

namespace AuxNs4350

theorem aux_sym_10893 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem ideal_exp_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (h_step_28077 : AuxNs1937) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_step_28077 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem aux_lem_1573 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_step_28077 : AuxNs1937) (h_step_33053 : AuxNs707) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_step_8840, -, h_step_23624⟩ := h_step_33053 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with h_step_50861
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_step_23624
  set E : ℝ := Real.exp (e P * Real.log N) with h_step_41183
  have h_step_36039 : P (algebraMap k F π) * E = 1 := by
    rw [h_step_41183, ← he]; exact ideal_exp_eq_of_number_field_lem h_step_28077 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_step_36039, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have h_step_49406 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have aux_sym_8200 : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (aux_sym_10893 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq h_step_49406 h_step_8840
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have aux_sym_5024 : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_step_28077 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at aux_sym_5024
      have h_step_19785 : Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) = E * N⁻¹ := by
        simp only [numberFieldPlaceIdealDef_7, h, hc, and_self, ite_true]
        rw [← h_step_50861, h_step_41183, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_step_19785, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right aux_sym_5024 (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_step_19785 : numberFieldPlaceIdealDef_7 d x₀ e P = e P * Real.log N := by
        simp only [numberFieldPlaceIdealDef_7, h, hc, ite_true, ite_false]; ring
      rw [h_step_19785, ← h_step_41183, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (aux_sym_10893 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_step_51935 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_step_19785 : Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [numberFieldPlaceIdealDef_7, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_step_51935,
        Real.exp_log hpos, ← h_step_50861, h_step_41183]
      ring
    rw [hmax] at hA
    rw [h_step_19785, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end AuxNs4350

open AuxNs4350 in
theorem aux_lem_20069 : AuxNs4350 := by
  intro h_step_55255 h_step_28077 h_step_33053 h_step_43850 h_step_18403 hTS h_step_8232 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (h_step_55255 k F (algebraMap k F)).1
  choose π hπ using (h_step_55255 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : numberFieldPlaceAlgHomDef_3 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_step_8232 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, numberFieldPlaceIdealDef_7 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_step_18403 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' h_step_46242 h_step_38998 hc hsym
    have hw' : w' = w P := (h_step_55255 k F (algebraMap k F)).2.1 P w' (w P) h_step_46242 (hw P)
    subst hw'
    have aux_sym_5293 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_step_43850 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) h_step_38998 hc hsym
    exact aux_lem_1573 h_step_28077 h_step_33053 d x₀ (AuxNs336 x₀ u) e P (π (w P)) ((map_ne_zero _).2 aux_sym_5293) rfl hA hB

end aux_sym_5167.AuxNs108
