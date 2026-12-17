import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs6513

open scoped ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547)

theorem aux_le_lem_449 (X U V t : ℝ) (ht : 0 < t) (h_step_45682 : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem aux_eq_lem_14094 {n : ℕ} (v a : AuxStruct22 n) (r : ℝ) :
    aux_sym_352 v (r • a) = (r : ℂ) * aux_sym_352 v a := by
  unfold aux_sym_352
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem aux_sym_6697 {n : ℕ} (v : AuxStruct22 n) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_le_lem_225 {n : ℕ} (v a : AuxStruct22 n) : ‖aux_sym_352 v a‖ ^ 2 ≤ aux_sym_1914 v * aux_sym_1914 a := by
  have h1 : ‖aux_sym_352 v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold aux_sym_352
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖aux_sym_352 v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ aux_sym_1914 v * aux_sym_1914 a := h2

theorem norm_le_of_complex_lem_78 (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end AuxNs6513

theorem AuxNs6513 : AuxNs4835 := by
  intro h_step_24383 n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open AuxNs6513 in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have h_step_42583 : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have aux_sym_4200 : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h_step_16059 : ‖aux_sym_352 v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖aux_sym_352 v a‖ := by
    rw [aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.aux_eq_lem_14094, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * AuxNs5459.aux_sym_3547 ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with h_step_41183
  set Λ := AuxNs5459.aux_sym_3547 ψ y a
  set lt := AuxNs5459.aux_sym_3547 τ y a
  set r := complexDef_197 τ y a
  set P := aux_sym_352 v a
  refine ⟨fun hA hQ hP => ?_, fun hlt h_step_7187 => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with h_step_49587
    have aux_sym_8919 := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.norm_le_of_complex_lem_78 b r
    have h_step_9400 : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : aux_sym_3781 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold aux_sym_3781
      rw [aux_sym_4200]
      ring
    have hD : Q * E ≤ aux_sym_3781 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [h_step_49587]; ring
      rw [e1]
      nlinarith
    have h_step_7463 : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left h_step_42583 (mul_nonneg h_step_7463 hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.aux_le_lem_449
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [h_step_16059]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (aux_sym_3781 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : aux_sym_3781 τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold aux_sym_3781
      simp
      rfl
    have ha := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.aux_sym_6697 a
    have aux_sym_6589 := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.aux_sym_6697 v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * AuxNs5459.aux_sym_1914 a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * AuxNs5459.aux_sym_1914 a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * AuxNs5459.aux_sym_1914 a * E) * (ε * AuxNs5459.aux_sym_1914 v * Real.exp (-f)) := by
      have hcs := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.norm_le_lem_225 v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (AuxNs5459.aux_sym_1914 v * AuxNs5459.aux_sym_1914 a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (AuxNs5459.aux_sym_1914 a * AuxNs5459.aux_sym_1914 v * E) * E := by ring
        _ ≤ (AuxNs5459.aux_sym_1914 a * AuxNs5459.aux_sym_1914 v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left h_step_7187 (by positivity)
        _ = (ε * AuxNs5459.aux_sym_1914 a * E) * (ε * AuxNs5459.aux_sym_1914 v * Real.exp (-f)) := by ring
    have h2 := aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6513.aux_le_lem_449
      (E * ‖P‖) (ε * AuxNs5459.aux_sym_1914 a * E) (ε * AuxNs5459.aux_sym_1914 v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [h_step_16059, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * AuxNs5459.aux_sym_1914 a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (AuxNs5459.aux_sym_1914 a * E) +
        ε * (AuxNs5459.aux_sym_1914 v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * AuxNs5459.aux_sym_1914 a * E) +
        ε * AuxNs5459.aux_sym_1914 a * E + ε * AuxNs5459.aux_sym_1914 v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs289
