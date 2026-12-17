module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra aux_sym_7787 F]

private lemma iff_of_valuation_nnreal_lem_3 {s : aux_sym_3292} {v : Valuation F ℝ≥0} (aux_sym_6589 : AuxNs3083 s v) (x : F) :
    ∃ a : aux_sym_7787, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, aux_sym_5293, -, hK⟩ := aux_sym_6589.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n aux_sym_5293), fun h => absurd h hx⟩⟩

private lemma aux_le_lem_6381 {s : aux_sym_3292} {v : Valuation F ℝ≥0} (aux_sym_6589 : AuxNs3083 s v) {c e : aux_sym_7787} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap aux_sym_7787 F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap aux_sym_7787 F e) + algebraMap aux_sym_7787 F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [aux_sym_6589.const]; exact he))

private lemma aux_eq_lem_12369 {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem aux_lem_10637 : valuationAlgHomNnrealDef_26 := by
  classical
  intro h_step_43326 _ h_step_49945 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have h_step_37854 : ∀ x : aux_sym_7787, x ≠ 0 → algebraMap aux_sym_7787 F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap aux_sym_7787 F)).2 hx
  obtain ⟨a, ha, ha0⟩ := iff_of_valuation_nnreal_lem_3 hP ψ
  have h_step_27332 : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, aux_sym_989⟩ := iff_of_valuation_nnreal_lem_3 hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap aux_sym_7787 F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [aux_sym_989.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap aux_sym_7787 F b, by rw [mul_div_cancel₀ _ (h_step_37854 b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have h_step_16479 : v (ψ / algebraMap aux_sym_7787 F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have h_step_55045 : v (algebraMap aux_sym_7787 F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := h_step_49945 F s v g T {u, ψ / algebraMap aux_sym_7787 F a, algebraMap aux_sym_7787 F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨aux_sym_1524, h_step_29424, hau⟩ := hS u (by simp)
  obtain ⟨a1, h_step_12662, aux_sym_4153⟩ := hS (ψ / algebraMap aux_sym_7787 F a) (by simp)
  obtain ⟨a2, h_step_30021, aux_sym_2090⟩ := hS (algebraMap aux_sym_7787 F a / ψ) (by simp)
  have h1 := aux_le_lem_6381 hv' hc1.le h_step_12662 aux_sym_4153
  have h2 := aux_le_lem_6381 hv' hc1.le h_step_30021 aux_sym_2090
  have aux_sym_8200 : v' (ψ / algebraMap aux_sym_7787 F a) * v' (algebraMap aux_sym_7787 F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap aux_sym_7787 F a * (algebraMap aux_sym_7787 F a / ψ) = 1 by
      field_simp [h_step_37854 a h_step_27332, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := aux_eq_lem_12369 h1 h2 aux_sym_8200
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h_step_27332)] at h3
    rw [h3, ha]
  have h_step_46487 : s.v (b * aux_sym_1524) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) h_step_29424 : v (f - 1) * s.v aux_sym_1524 ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * aux_sym_1524) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact h_step_46487.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * aux_sym_1524) s.prime.pos
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * aux_sym_1524) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ aux_sym_6142
  refine ⟨v', _, k, hv', hfr, ?_, hψ', aux_sym_6142, ?_⟩
  · have key := (h_step_43326 aux_sym_7787 F g (fun i => (T i - algebraMap aux_sym_7787 F (t i)) / algebraMap aux_sym_7787 F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap aux_sym_7787 F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap aux_sym_7787 F (t i)) / algebraMap aux_sym_7787 F c) + algebraMap aux_sym_7787 F (t i) := by
          rw [Algebra.smul_def]; field_simp [h_step_37854 c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap aux_sym_7787 F b * u := by linear_combination hwu
    have h_step_19372 : algebraMap aux_sym_7787 F k ^ s.p = algebraMap aux_sym_7787 F (1 + b * aux_sym_1524) := by rw [← map_pow, hk]
    have hK : algebraMap aux_sym_7787 F (1 + b * aux_sym_1524) ≠ 0 := h_step_37854 _ hK0
    have : f / algebraMap aux_sym_7787 F k ^ s.p - 1 =
        algebraMap aux_sym_7787 F b * (u - algebraMap aux_sym_7787 F aux_sym_1524) / algebraMap aux_sym_7787 F (1 + b * aux_sym_1524) := by
      rw [h_step_19372, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end aux_sym_5167.aux_sym_6953.Dual.Lift
