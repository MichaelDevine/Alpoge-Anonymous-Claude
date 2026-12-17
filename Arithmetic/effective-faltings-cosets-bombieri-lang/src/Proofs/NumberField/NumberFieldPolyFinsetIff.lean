module
public import Proofs.NumberField.NumberFieldValuationPoly14

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private theorem poly_coeff_iff_lem_5 {P : ℚ[X]} {e H : ℕ} :
    AuxNs1823 P e H ↔ P.natDegree ≤ e ∧ (∃ f : ℤ[X], f.map (Int.castRingHom ℚ) = P) ∧
      ∀ i, |P.coeff i| ≤ (H : ℚ) := by
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, ?_, fun i => ?_⟩
    · have hl : P ∈ lifts (Int.castRingHom ℚ) := by
        rw [lifts_iff_coeff_lifts]
        intro n
        obtain ⟨z, -, hz⟩ := hc n
        exact ⟨z, by simpa using hz⟩
      exact (mem_lifts P).1 hl
    · obtain ⟨z, hz, hz'⟩ := hc i
      rw [← hz']
      exact_mod_cast hz
  · rintro ⟨hd, ⟨f, rfl⟩, hb⟩
    refine ⟨hd, fun i => ⟨f.coeff i, ?_, by simp⟩⟩
    have h := hb i
    simp only [coeff_map, eq_intCast] at h
    exact_mod_cast h

private theorem aux_lem_14595 : AuxNs1823 (1 : ℚ[X]) 0 1 := by
  refine poly_coeff_iff_lem_5.2 ⟨by simp, ⟨1, Polynomial.map_one _⟩, fun i => ?_⟩
  rw [coeff_one]
  split_ifs <;> simp

private theorem coeff_le_lem_44 {P Q : ℚ[X]} {e H H' : ℕ} (hd : P.natDegree ≤ e)
    (hP : ∀ i, |P.coeff i| ≤ (H : ℚ)) (hQ : ∀ i, |Q.coeff i| ≤ (H' : ℚ)) (k : ℕ) :
    |(P * Q).coeff k| ≤ (((e + 1) * H * H' : ℕ) : ℚ) := by
  rw [as_sum_range' P (e + 1) (Nat.lt_succ_of_le hd), Finset.sum_mul, finsetSum_coeff]
  calc |∑ i ∈ Finset.range (e + 1), (monomial i (P.coeff i) * Q).coeff k|
      ≤ ∑ i ∈ Finset.range (e + 1), |(monomial i (P.coeff i) * Q).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (e + 1), (H : ℚ) * H' := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
        split_ifs
        · exact mul_le_mul (hP i) (hQ _) (abs_nonneg _) (Nat.cast_nonneg _)
        · simp only [abs_zero, mul_zero]
          positivity
    _ = (((e + 1) * H * H' : ℕ) : ℚ) := by simp; ring

theorem AuxNs1823.add {P Q : ℚ[X]} {e H H' : ℕ} (hP : AuxNs1823 P e H) (hQ : AuxNs1823 Q e H') :
    AuxNs1823 (P + Q) e (H + H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := poly_coeff_iff_lem_5.1 hQ
  refine poly_coeff_iff_lem_5.2 ⟨(natDegree_add_le _ _).trans (max_le hd hd'), ⟨f + g, by rw [Polynomial.map_add, hf, hg]⟩,
    fun i => ?_⟩
  rw [coeff_add]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))

theorem AuxNs1823.aux_sym_60 {P Q : ℚ[X]} {e H H' : ℕ} (hP : AuxNs1823 P e H) (hQ : AuxNs1823 Q e H') :
    AuxNs1823 (P - Q) e (H + H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := poly_coeff_iff_lem_5.1 hQ
  refine poly_coeff_iff_lem_5.2 ⟨(natDegree_sub_le _ _).trans (max_le hd hd'), ⟨f - g, by rw [Polynomial.map_sub, hf, hg]⟩,
    fun i => ?_⟩
  rw [coeff_sub]
  push_cast
  exact (abs_sub _ _).trans (add_le_add (hb i) (hb' i))

theorem AuxNs1823.aux_lem_207 {P : ℚ[X]} {e H : ℕ} (hP : AuxNs1823 P e H) (c : ℤ) :
    AuxNs1823 (Polynomial.C (c : ℚ) * P) e (c.natAbs * H) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  refine poly_coeff_iff_lem_5.2 ⟨(natDegree_C_mul_le _ _).trans hd,
    ⟨Polynomial.C c * f, by rw [Polynomial.map_mul, map_C, hf]; simp⟩, fun i => ?_⟩
  rw [coeff_C_mul, abs_mul]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

theorem AuxNs1823.mul {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : AuxNs1823 P e H) (hQ : AuxNs1823 Q e' H') :
    AuxNs1823 (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := poly_coeff_iff_lem_5.1 hQ
  exact poly_coeff_iff_lem_5.2 ⟨natDegree_mul_le.trans (add_le_add hd hd'),
    ⟨f * g, by rw [Polynomial.map_mul, hf, hg]⟩, coeff_le_lem_44 hd hb hb'⟩

theorem AuxNs1823.pow {P : ℚ[X]} {e H : ℕ} (hP : AuxNs1823 P e H) (k : ℕ) :
    AuxNs1823 (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  induction k with
  | zero => simpa using aux_lem_14595
  | succ k ih =>
    rw [pow_succ']
    convert hP.mul ih using 2 <;> ring

theorem AuxNs1823.comp {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : AuxNs1823 P e H) (hQ : AuxNs1823 Q e' H') :
    AuxNs1823 (P.comp Q) (e * e') ((e + 1) * H * ((e' + 1) * H' + 1) ^ e) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  obtain ⟨hd', ⟨g, hg⟩, -⟩ := poly_coeff_iff_lem_5.1 hQ
  refine poly_coeff_iff_lem_5.2 ⟨natDegree_comp_le.trans (Nat.mul_le_mul hd hd'),
    ⟨f.comp g, by rw [Polynomial.map_comp, hf, hg]⟩, fun k => ?_⟩
  have hc : P.comp Q = ∑ i ∈ Finset.range (e + 1), Polynomial.C (P.coeff i) * Q ^ i :=
    eval₂_eq_sum_range' Polynomial.C (Nat.lt_succ_of_le hd) Q
  rw [hc, finsetSum_coeff]
  calc |∑ i ∈ Finset.range (e + 1), (Polynomial.C (P.coeff i) * Q ^ i).coeff k|
      ≤ ∑ i ∈ Finset.range (e + 1), |(Polynomial.C (P.coeff i) * Q ^ i).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (e + 1), (H : ℚ) * (((e' + 1) * H' + 1) ^ e : ℕ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [coeff_C_mul, abs_mul]
        refine mul_le_mul (hb i) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
        refine ((poly_coeff_iff_lem_5.1 (hQ.pow i)).2.2 k).trans ?_
        exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (((e + 1) * H * ((e' + 1) * H' + 1) ^ e : ℕ) : ℚ) := by simp; ring

theorem AuxNs1823.aux_lem_224 {P : ℚ[X]} {e H : ℕ} (hP : AuxNs1823 P e H) :
    AuxNs1823 (Polynomial.derivative P) e (e * H) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := poly_coeff_iff_lem_5.1 hP
  refine poly_coeff_iff_lem_5.2 ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hd),
    ⟨Polynomial.derivative f, by rw [← derivative_map, hf]⟩, fun i => ?_⟩
  rw [coeff_derivative, abs_mul]
  by_cases hi : i + 1 ≤ e
  · have h1 : |(i : ℚ) + 1| = ((i + 1 : ℕ) : ℚ) := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [h1]
    calc |P.coeff (i + 1)| * ((i + 1 : ℕ) : ℚ) ≤ (H : ℚ) * (e : ℚ) :=
          mul_le_mul (hb _) (by exact_mod_cast hi) (by positivity) (Nat.cast_nonneg _)
      _ = ((e * H : ℕ) : ℚ) := by push_cast; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [abs_zero, zero_mul]
    positivity

end AuxNs3019
