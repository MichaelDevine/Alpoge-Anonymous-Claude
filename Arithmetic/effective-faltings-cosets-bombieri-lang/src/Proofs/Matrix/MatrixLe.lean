import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282

namespace AuxNs2593

theorem aux_le_lem_954 {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem aux_le_lem_5445 {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (auxDef_7239 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ auxDef_7239 n := by
    have : 1 ≤ auxDef_7239 n := by
      unfold auxDef_7239
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end AuxNs2593

open AuxNs2593 in
theorem aux_lem_19902 : AuxNs2593 := by
  intro h_step_31680 h_step_44920 h_step_6451 F _ v r n f j B hn hB aux_sym_8921 hcoeff m aux_sym_6674 aux_sym_3327 hm
  have hA : (1 : ℝ) ≤ (auxDef_7239 n : ℝ) * B ^ n := aux_le_lem_5445 hn hB
  refine ⟨?_, fun hna h_step_12391 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((auxDef_7239 n : ℝ) * B ^ n)) ^ (r * auxDef_2815 r n) with h_step_5469
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have h_step_1308 : ∀ i k, v ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327 i k) ≤ x :=
      fun i k => h_step_31680 F v r n f j _ hA aux_sym_8921 hcoeff _ _
    have aux_sym_6395 := Matrix.det_le h_step_1308
    rw [Fintype.card_fin] at aux_sym_6395
    refine aux_sym_6395.trans ((aux_le_lem_954 hx hm).trans (le_of_eq ?_))
    simp only [h_step_5469, auxDef_1556, auxDef_9623]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * auxDef_2815 r n) with h_step_11123
    have h_step_6099 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ h_step_6099
    have h_step_1308 : ∀ i k, v ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327 i k) ≤ y :=
      fun i k => h_step_44920 F v r n f j _ hna h_step_6099 h_step_12391 _ _
    refine (h_step_6451 F v m _ y hna hy h_step_1308).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [h_step_11123, auxDef_9623, ← pow_mul]
    ring_nf

end aux_sym_5167.AuxNs409.AuxNs3282
