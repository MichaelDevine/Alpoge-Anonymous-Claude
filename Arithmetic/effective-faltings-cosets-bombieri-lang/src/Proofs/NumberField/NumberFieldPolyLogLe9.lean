module
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.NumberField.NumberFieldPolyFinrank6
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private theorem aux_lem_24161 (m : ℕ) : aux_sym_9553 m ≤ 4 ^ aux_sym_4087 m := by
  have hdvd : aux_sym_9553 m ∣ primorial (aux_sym_4087 m) := by
    unfold aux_sym_9553 primorial aux_sym_4087
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.le_sup (f := id) hp, Nat.prime_of_mem_primeFactors hp⟩
  refine (Nat.le_of_dvd (primorial_pos _) hdvd).trans ?_
  rcases Nat.eq_zero_or_pos (aux_sym_4087 m) with h | h
  · rw [h]
    simp
  · exact (primorial_lt_four_pow _ h.ne').le

private theorem le_of_poly_coeff_lem_9 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {n : ℤ} (hn : n ≠ 0) (aux_sym_5102 : f.eval n = 0) : n.natAbs ≤ H := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr aux_sym_5102
  have aux_sym_8385 : trailingCoeff (X - C n) = -n := by
    rw [trailingCoeff_eq_coeff_zero] <;> simp [hn]
  have hdvd : n ∣ f.trailingCoeff := by
    rw [hq, trailingCoeff_mul, aux_sym_8385]
    exact (dvd_neg.mpr (dvd_refl n)).mul_right _
  have h1 := Int.natAbs_le_of_dvd_ne_zero hdvd (trailingCoeff_nonzero_iff_nonzero.mpr hf)
  have h2 := hH f.natTrailingDegree
  rw [Int.abs_eq_natAbs] at h2
  have h3 : f.trailingCoeff.natAbs ≤ H := by exact_mod_cast h2
  omega

def polyLogCoeffDef_2 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, (N f.natDegree H : ℤ) ≤ |n| → log |(n : ℝ)| ≤ 6 * (aux_sym_4087 (f.eval n).natAbs : ℝ)

def auxDef_10776 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ := H + 2 + K e H 1 ^ 4

theorem aux_lem_27329 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffEvalDef_5 K) :
    polyLogCoeffDef_2 (auxDef_10776 K) := by
  intro f hsep aux_sym_8921 H hH n hn
  have hf : f ≠ 0 := by
    rintro rfl
    simp at aux_sym_8921
  set P := aux_sym_4087 (f.eval n).natAbs with h_step_45036
  set k : ℕ := K f.natDegree H 1 with h_step_4589
  have hn' : H + 2 + k ^ 4 ≤ n.natAbs := by
    have h0 : ((H + 2 + k ^ 4 : ℕ) : ℤ) ≤ |n| := hn
    rw [Int.abs_eq_natAbs] at h0
    exact_mod_cast h0
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    simp at hn'
  have aux_sym_5102 : f.eval n ≠ 0 := fun h0 => by
    have := le_of_poly_coeff_lem_9 hf hH aux_sym_1930 h0
    omega
  have hb := h f hsep H 1 hH n aux_sym_1930 aux_sym_5102
  have hx : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hxpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr aux_sym_1930)
  have hx1 : 1 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show 1 ≤ n.natAbs by omega)
  have he : (1 / 2 : ℝ) ≤ (f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1) := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast aux_sym_8921
    norm_num
    linarith
  have hR : (aux_sym_9553 (f.eval n).natAbs : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast aux_lem_24161 _
  have h_step_6520 : |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ (k : ℝ) * 4 ^ P :=
    calc |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 he
      _ ≤ (k : ℝ) * (aux_sym_9553 (f.eval n).natAbs : ℝ) := hb
      _ ≤ (k : ℝ) * 4 ^ P := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hk : 0 < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : 0 < |(n : ℝ)| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
      rw [h0] at h_step_6520
      simp at h_step_6520
      linarith
    · exact_mod_cast h0
  have h_step_54209 : (k : ℝ) ^ 4 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show k ^ 4 ≤ n.natAbs by omega)
  have h_step_50216 : 4 * log (k : ℝ) ≤ log |(n : ℝ)| := by
    have := Real.log_le_log (by positivity) h_step_54209
    rw [Real.log_pow] at this
    exact_mod_cast this
  have aux_sym_5417 : 1 / 2 * log |(n : ℝ)| ≤ log (k : ℝ) + P * log 4 := by
    have := Real.log_le_log (by positivity) h_step_6520
    rwa [Real.log_rpow hxpos, Real.log_mul hk.ne' (by positivity), Real.log_pow] at this
  have h_step_20334 : 4 * log (4 : ℝ) ≤ 6 := by
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h_step_7688 : log |(n : ℝ)| ≤ 4 * log 4 * P := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h_step_20334) hP]

theorem aux_lem_31736 {N : ℕ → ℕ → ℕ} (h : polyLogCoeffDef_2 N) :
    polyLogEvalDef := by
  intro f hsep aux_sym_8921
  set H := f.support.sup fun i => (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : f.coeff i = 0
    · simp [hi]
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) (mem_support_iff.mpr hi)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
  refine ⟨1 / 6, by norm_num, N f.natDegree H, fun n hn => ?_⟩
  have := h f hsep aux_sym_8921 H hH n hn
  linarith

theorem computable_lem_115 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (auxDef_10776 K) := by
  have hk : Computable fun p : ℕ × ℕ => K p.1 p.2 1 :=
    hK.comp (Computable.fst.pair (Computable.snd.pair (Computable.const 1)))
  have hmul := Primrec.nat_mul.to_comp
  have aux_sym_1264 := Primrec.nat_add.to_comp
  have h4 : Computable fun p : ℕ × ℕ => K p.1 p.2 1 ^ 4 := by
    refine (hmul.comp (hmul.comp (hmul.comp hk hk) hk) hk).of_eq fun p => ?_
    ring
  exact aux_sym_1264.comp (aux_sym_1264.comp Computable.snd (Computable.const 2)) h4

end AuxNs3019
