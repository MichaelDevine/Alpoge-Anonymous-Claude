import Mathlib

set_option autoImplicit false
namespace aux_sym_9017.AuxNs5970
open Submodule
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem aux_sym_4696 {t₁ t₂ t₃ d sz aux_sym_2220 aux_sym_4919 aux_sym_5634 xl xA xM aux_sym_1504 eB aux_sym_8790 P G H v o ω : R} (d0 : d ≠ 0) (s0 : aux_sym_4919 ≠ 0) (aux_sym_6713 : G ≠ 0) (aux_sym_543 : o ≠ 0) (aux_sym_6643 : ω ≠ 0) (e : aux_sym_4919 * (H * G) = eB * aux_sym_8790 * o) :
    t₁ * t₂ * t₃ * (sz * aux_sym_2220) * (aux_sym_5634 * xl * xA * xM * aux_sym_1504) * v / (o * ω) * (P * H * ω) = t₁ * (sz * (t₂ * (aux_sym_5634 * aux_sym_2220 / aux_sym_4919 * (xl * aux_sym_8790) * (xA * eB * (xM * P / (d * G))) * v * aux_sym_1504))) * (t₃ * d) := by
  have a : (o * ω)⁻¹ * (H * ω) = aux_sym_4919⁻¹ * (eB * aux_sym_8790) * ((d * G)⁻¹ * d) := by
    field_simp
    linear_combination e
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  generalize (o * ω)⁻¹ = i₁, aux_sym_4919⁻¹ = i₂, (d * G)⁻¹ = i₃ at a ⊢
  linear_combination (t₁ * t₂ * t₃ * sz * aux_sym_2220 * aux_sym_5634 * xl * xA * xM * aux_sym_1504 * v * P) * a

theorem aux_decl_730 {S V : Submodule Ω R} {θ d s aux_sym_4919 X E v P G H Y ω : R} {l N m c a q j J A B Q : ℕ} (tr : span Ω {θ} * V ≤ S ^ c) (d0 : d ≠ 0) (m0 : 0 < m) (ha : a = l + 2 + N)
    (hQ : Q = m * (c * a + 1) * j) (aux_sym_5952 : J + m * c * q = (m * (c * a + 1) - 1) * j + 1) (hq : m * q ≤ a * j) (hB : B ≤ j) (hA : A + m * (c * a + 1) * q ≤ Q + 1)
    (ms : s ∈ S) (aux_sym_1718 : X ∈ V) (aux_sym_6829 : X ^ l * E ∈ V ^ l) (aux_sym_1403 : X * s / aux_sym_4919 ∈ V) (mv : v ∈ V ^ N) (s0 : aux_sym_4919 ≠ 0) (aux_sym_5086 : aux_sym_4919 = E * (ω / Y) ^ m) (aux_sym_2954 : H * G = Y ^ Q)
    (aux_sym_8069 : X ^ A * E ^ B * (X ^ (m * (c * a + 1) * q) * P / (d * G)) ∈ V ^ A) :
    (θ ^ a * s * X ^ (l + 2) * v / ω) ^ (Q + 1) * (P * H * ω) ∈ (span Ω {θ ^ a} * S * V ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d} := by
  obtain ⟨aux_sym_6643, aux_sym_3129⟩ := div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (aux_sym_5086.symm.trans_ne s0)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w', hw⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.le_mul_of_pos_left j (c * a).succ_pos))
  rw [show (m + 1) * (c * a + 1) - 1 = m * (c * a + 1) + c * a from Nat.sub_eq_of_eq_add (by ring)] at aux_sym_5952
  rw [Nat.succ_eq_add_one] at hw
  generalize hM : (m + 1) * (c * a + 1) * q = M at *
  have aux_sym_1855 : Q = (m + 1) * (B + w') := by rw [hQ, mul_assoc, hw]
  have h_step_38518 : J = m * (B + w') + 1 + c * r := by
    zify at aux_sym_5952 hr hw ⊢
    linear_combination aux_sym_5952 + m * hw + c * hr
  have aux_sym_2 : Q + 1 = m * (B + w') + 1 + (B + w') := by rw [aux_sym_1855]; ring
  have aux_sym_7857 : a * (Q + 1) = a * J + r + M := by
    zify at h_step_38518 aux_sym_2 hr hw hM ⊢
    linear_combination a * aux_sym_2 - a * h_step_38518 - a * hw + (c * a + 1) * hr + hM
  obtain ⟨n, hn⟩ : ∃ n, (l + 2) * (Q + 1) = B + w' + l * w' + A + M + n := Nat.exists_eq_add_of_le (by
    have : w' ≤ Q + 1 := by omega
    nlinarith [Nat.mul_le_mul_left l this, Nat.zero_le (m * (B + w'))])
  have aux_sym_10544 : r + a * J = B + w' + l * w' + A + N * (Q + 1) + n := by
    zify at aux_sym_7857 hn ha ⊢
    linear_combination hn - aux_sym_7857 + (Q + 1) * ha
  have e₁ : (θ ^ a) ^ (Q + 1) = (θ ^ a) ^ J * θ ^ r * θ ^ M := by rw [← pow_mul, aux_sym_7857, pow_add, pow_add, pow_mul]
  have e₃ : (X ^ (l + 2)) ^ (Q + 1) = X ^ (B + w') * (X ^ l) ^ w' * X ^ A * X ^ M * X ^ n := by rw [← pow_mul, hn, pow_add, pow_add, pow_add, pow_add _ (B + w'), pow_mul]
  have e₅ : aux_sym_4919 ^ (B + w') * (H * G) = E ^ B * E ^ w' * ω ^ Q := by
    rw [aux_sym_2954, aux_sym_5086, mul_pow, ← pow_mul, ← aux_sym_1855, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero Q aux_sym_3129), pow_add]
  have h_step_15094 : (X * s / aux_sym_4919) ^ (B + w') * (X ^ l * E) ^ w' * (X ^ A * E ^ B * (X ^ M * P / (d * G))) * v ^ (Q + 1) * X ^ n ∈ V ^ (r + a * J) := by
    rw [aux_sym_10544, pow_add V, pow_add V, pow_add V, pow_add V (B + w'), pow_mul V, pow_mul V]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (pow_mem_pow _ aux_sym_1403 _) (pow_mem_pow _ aux_sym_6829 _)) aux_sym_8069) (pow_mem_pow _ mv _)) (pow_mem_pow _ aux_sym_1718 _)
  have le : span Ω {θ} ^ r * V ^ (r + a * J) ≤ (S ^ c) ^ r * V ^ (a * J) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' tr r) le_rfl
  have eT : (span Ω {θ ^ a} * S * V ^ a) ^ J = span Ω {θ ^ a} ^ J * (S ^ (m * (B + w') + 1) * ((S ^ c) ^ r * V ^ (a * J))) := by
    rw [mul_pow, mul_pow, ← pow_mul V, ← pow_mul S, ← mul_assoc (S ^ _), ← pow_add, ← h_step_38518, mul_assoc]
  rw [div_pow, mul_pow, mul_pow] at h_step_15094
  rw [eT, div_pow, mul_pow, mul_pow, mul_pow, e₁, e₃, pow_succ ω, show s ^ (Q + 1) = s ^ (m * (B + w') + 1) * s ^ (B + w') by rw [aux_sym_2, pow_add],
    aux_sym_4696 d0 (pow_ne_zero _ s0) (right_ne_zero_of_mul (aux_sym_2954.trans_ne (pow_ne_zero Q aux_sym_3129))) (pow_ne_zero Q aux_sym_6643) aux_sym_6643 e₅]
  exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul (pow_mem_pow _ ms _)
    (le (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) h_step_15094)))) (mem_span_singleton_self _)
theorem aux_sym_5441 {κ : Type} {P : MvPolynomial κ Ω} {q : ℕ} (l : P.totalDegree < q + 1) {γ : κ →₀ ℕ} (m : γ ∈ P.support) (i : κ) : γ i ≤ q :=
  Nat.lt_succ_iff.1 (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans_lt l)
theorem aux_sym_2579 {κ : Type} [Fintype κ] (P : MvPolynomial κ Ω) (u : κ → R) (n : κ → ℕ) (c : Ω) :
    c • (MvPolynomial.aeval u P * ∏ b, u b ^ n b) = ∑ γ ∈ P.support, (c * P.coeff γ) • ∏ b, u b ^ (γ b + n b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring
theorem aux_lem_11675 {a b q : ℕ} (ha : a ≤ q) (hb : b ≤ q) (n : a ≠ b) : (a + (q - b)) % (q + 1) ≠ q := by
  rcases lt_or_gt_of_ne n with r | r
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
end aux_sym_9017.AuxNs5970
