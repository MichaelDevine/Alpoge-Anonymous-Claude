import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aux_le_lem_4252 {L : Type} [Field L] (O : ValuationSubring L) {x y u c w : L}
    (hy : y ≠ 0) (hu : u ≠ 0)
    (h : O.valuation x * O.valuation u ≤ O.valuation c * O.valuation y) :
    O.valuation (x / y * w) ≤ O.valuation (c * w / u) := by
  have e1 : x / y * w = (x * u) * (w / (y * u)) := by field_simp
  have e2 : c * w / u = (c * y) * (w / (y * u)) := by field_simp
  rw [e1, e2, map_mul, map_mul O.valuation (c * y), map_mul, map_mul]
  exact mul_le_mul_left h _

theorem eq_zero_of_derivation_lem_33 {L : Type} [Field L] (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : L) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast D n

theorem aux_lem_23199 : AuxNs3719 := by
  intro L _ D O t x y hy0 hy aux_sym_10106 ht hx
  have aux_sym_9871 : y ^ 2 = (4 * x ^ 2 - 4 * x + 3) * ((t : L) * (x - 1) ^ 2 + x * (x + 2)) *
      ((t : L) * ((x - 1) * (x - 3)) + x ^ 2) := by
    rw [hy]; simp [aux_sym_104, map_ofNat]
  set v := O.valuation with aux_sym_6589
  set aux_sym_1323 : L := 4 * x ^ 2 - 4 * x + 3 with aux_sym_1386
  set aux_sym_1492 : L := (t : L) * (x - 1) ^ 2 + x * (x + 2) with aux_sym_5010
  set aux_sym_4257 : L := (t : L) * ((x - 1) * (x - 3)) + x ^ 2 with hq3
  have h_step_30374 : x ∈ O := O.mem_of_valuation_le_one _ hx.le
  have h_step_38711 : (t : L) ∈ O := intCast_mem O t
  have hle : ∀ a ∈ O, v a ≤ 1 := fun a ha => (O.valuation_le_one_iff a).2 ha
  have h23 : v 2 * v 3 = 1 := by
    rw [← map_mul]; norm_num; exact aux_sym_10106
  have h_step_31538 : v 2 ≤ 1 := hle _ (ofNat_mem O 2)
  have h_step_43518 : v 3 ≤ 1 := hle _ (ofNat_mem O 3)
  have h2 : v 2 = 1 := le_antisymm h_step_31538 (h23 ▸ mul_le_of_le_one_right' h_step_43518)
  have h3 : v 3 = 1 := by rw [h2, one_mul] at h23; exact h23
  have h_step_31113 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have h_step_3105 : v aux_sym_1323 = 1 := by
    have e : aux_sym_1323 = 3 + x * (4 * x - 4) := by rw [aux_sym_1386]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h3]
    rw [h3, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _ (by
      exact sub_mem (mul_mem (ofNat_mem O 4) h_step_30374) (ofNat_mem O 4)))) hx
  have aux_sym_8036 : ∀ a, y ^ 2 = a → a ≠ 0 := fun a ha h0 => hy0 (by rw [h0] at ha; simpa using ha)
  have h_step_19644 : aux_sym_1492 ≠ 0 := fun h0 => aux_sym_8036 _ aux_sym_9871 (by rw [h0]; ring)
  have h_step_13283 : aux_sym_4257 ≠ 0 := fun h0 => aux_sym_8036 _ aux_sym_9871 (by rw [h0]; ring)
  have hyv : v y ^ 2 = v aux_sym_1492 * v aux_sym_4257 := by
    rw [← map_pow, aux_sym_9871, map_mul, map_mul, h_step_3105, one_mul]
  rcases le_or_gt (v x ^ 2) (v aux_sym_4257) with hA | hB
  ·
    refine ⟨aux_sym_1492, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t) (pow_mem (sub_mem h_step_31113 (one_mem _)) 2))
        (mul_mem h_step_31113 (add_mem h_step_31113 (ofNat_mem _ 2)))
    have hD : D aux_sym_1492 = (2 * (t : L) * (x - 1) + 2 * x + 2) * D x := by
      rw [aux_sym_5010]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, eq_zero_of_derivation_lem_33 D 2]
      push_cast; ring
    rw [hD]
    apply aux_le_lem_4252 O hy0 h_step_19644
    have hc : v (2 * (t : L) * (x - 1) + 2 * x + 2) = 1 := by
      have e : 2 * (t : L) * (x - 1) + 2 * x + 2 = 2 + (x * 2 + (t : L) * (2 * (x - 1))) := by
        ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h2]
      rw [h2]
      apply Valuation.map_add_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_31538) hx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (mul_mem (ofNat_mem O 2) (sub_mem h_step_30374 (one_mem O))))) ht
    rw [hc, one_mul]
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [mul_pow, hyv]
    have h_step_33094 : v aux_sym_1492 ≤ 1 := hle _ (add_mem (mul_mem h_step_38711 (pow_mem (sub_mem h_step_30374 (one_mem O)) 2))
      (mul_mem h_step_30374 (add_mem h_step_30374 (ofNat_mem O 2))))
    calc v x ^ 2 * v aux_sym_1492 ^ 2 = v aux_sym_1492 * (v x ^ 2 * v aux_sym_1492) := by rw [sq (v aux_sym_1492), mul_left_comm]
      _ ≤ v aux_sym_1492 * v aux_sym_4257 := mul_le_mul_right (le_trans (mul_le_of_le_one_right' h_step_33094) hA) _
  ·
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_pow two_ne_zero] at hB; exact not_lt_zero hB
    have hvx : 0 < v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    have hxx : v x ^ 2 < v x := pow_lt_self_of_lt_one₀ hvx hx one_lt_two
    have htx : v (t : L) < v x := by
      by_contra hc'
      have hc : v x ≤ v (t : L) := not_lt.mp hc'
      have hvt : 0 < v (t : L) := lt_of_lt_of_le hvx hc
      have e : aux_sym_4257 = 3 * (t : L) + (x ^ 2 + (t : L) * (x * (x - 4))) := by rw [hq3]; ring
      have hs : v (x ^ 2 + (t : L) * (x * (x - 4))) < v (3 * (t : L)) := by
        rw [map_mul, h3, one_mul]
        apply Valuation.map_add_lt
        · rw [map_pow]; exact lt_of_lt_of_le hxx hc
        · rw [map_mul]
          refine lt_of_le_of_lt (mul_le_mul_right (?_ : v (x * (x - 4)) ≤ v x) _)
            (mul_lt_of_lt_one_right hvt hx)
          rw [map_mul]; exact mul_le_of_le_one_right' (hle _ (sub_mem h_step_30374 (ofNat_mem O 4)))
      have h_step_17687 : v aux_sym_4257 = v (t : L) := by
        rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_mul, h3, one_mul]
      have hlt := lt_of_lt_of_le (lt_trans hB hxx) hc
      rw [← h_step_17687] at hlt
      exact lt_irrefl _ hlt
    have hc : v (2 * x + (t : L) * (2 * x - 4)) = v x := by
      rw [Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, map_mul, h2, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        (hle _ (sub_mem (mul_mem (ofNat_mem O 2) h_step_30374) (ofNat_mem O 4)))) htx
    have h_step_18122 : v aux_sym_1492 = v x := by
      have e : aux_sym_1492 = 2 * x + (x ^ 2 + (t : L) * (x - 1) ^ 2) := by rw [aux_sym_5010]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, h2, one_mul]
      apply Valuation.map_add_lt
      · rw [map_pow]; exact hxx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (pow_mem (sub_mem h_step_30374 (one_mem O)) 2))) htx
    refine ⟨aux_sym_4257, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t)
        (mul_mem (sub_mem h_step_31113 (one_mem _)) (sub_mem h_step_31113 (ofNat_mem _ 3)))) (pow_mem h_step_31113 2)
    have hD : D aux_sym_4257 = (2 * x + (t : L) * (2 * x - 4)) * D x := by
      rw [hq3]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, eq_zero_of_derivation_lem_33 D 3]
      push_cast; ring
    rw [hD]
    apply aux_le_lem_4252 O hy0 h_step_13283
    rw [hc]
    refine mul_le_mul_right ?_ _
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [hyv, h_step_18122, sq]
    exact mul_le_mul_left (le_of_lt (lt_trans hB hxx)) _

end aux_sym_5167.aux_sym_7962.AuxNs1254
