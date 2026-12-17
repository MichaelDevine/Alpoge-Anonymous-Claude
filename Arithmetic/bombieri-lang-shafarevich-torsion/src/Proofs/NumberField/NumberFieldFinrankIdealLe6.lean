import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace9
set_option autoImplicit false
namespace aux_sym_7646.B.aux_sym_4603
open NumberField IsDedekindDomain Module aux_sym_4033 Height
open Real (log)
theorem aux_decl_53 (sh : numberFieldFinrankAlgHomDef_4) {L : Type} [Field L] [NumberField L] {x : L} {H : ℝ} : AuxNs32 H x → logHeight₁ x ≤ finrank ℚ L * (3 * log H) := fun ⟨⟨b, aux_sym_3389, l, i⟩, k⟩ => by
  have o : 1 ≤ H := le_trans (Nat.one_le_cast.2 aux_sym_3389) l
  have n : ∀ ι : L →+* ℂ, ‖ι b‖ ≤ H := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have p := (sh L (b * x)).2.1 (H * H) (one_le_mul_of_one_le_of_one_le o o) ⟨i, fun ι => by
    rw [map_mul, norm_mul]; exact mul_le_mul (n ι) (k ι) (norm_nonneg _) (zero_le_one.trans o)⟩
  have q := (sh L b).2.1 H o ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (b : ℤ)), n⟩
  have r := logHeight₁_mul_le (b : L)⁻¹ (b * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 aux_sym_3389.ne'), logHeight₁_inv] at r
  rw [Real.log_mul (one_pos.trans_le o).ne' (one_pos.trans_le o).ne'] at p
  linarith
theorem aux_sym_233 {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
theorem aux_sym_373 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {t a c r : ℕ} (t0 : 0 < t) (aux_sym_6612 : 0 < r) (l : r ≤ c) (h : (t : ℝ) ≤ a * |(discr K : ℝ)| ^ a) :
    r * (3 * log (c * (((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : ℝ) * |(discr K : ℝ)|) ^ c)) ≤ (c + c * (3 * (c * (a + 1))) : ℕ) * AuxNs954.aux_decl_449 S := by
  have d1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have p0 : ∀ w ∈ S, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ≠ 0 := fun w _ => Nat.cast_ne_zero.2 (aux_sym_233 w).ne'
  have p1 := Finset.prod_ne_zero_iff.2 p0
  have t1 : (0 : ℝ) < t := Nat.cast_pos.2 t0
  have c0 : (0 : ℝ) < c := Nat.cast_pos.2 (aux_sym_6612.trans_le l)
  have a0 : (a : ℝ) ≠ 0 := left_ne_zero_of_mul (t1.trans_le h).ne'
  have u := Real.log_le_log t1 h
  rw [Real.log_mul a0 (by positivity), Real.log_pow] at u
  have s0 : 0 ≤ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have e0 := Real.log_nonneg d1
  have k : log (c * (((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : ℝ) * |(discr K : ℝ)|) ^ c) ≤ c * (a + 1) * AuxNs954.aux_decl_449 S := by
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul c0.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul t1.ne' p1, Real.log_prod p0, AuxNs954.aux_decl_449]
    nlinarith [Real.log_le_self c0.le, mul_le_mul_of_nonneg_left (u.trans (add_le_add_left (Real.log_le_self a.cast_nonneg) _)) c0.le, mul_nonneg (mul_nonneg c0.le a.cast_nonneg) s0]
  have m : 0 ≤ AuxNs954.aux_decl_449 S := by rw [AuxNs954.aux_decl_449]; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k three_pos.le) r.cast_nonneg).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity)).trans ?_)
  push_cast
  nlinarith [mul_nonneg c0.le m]
end aux_sym_7646.B.aux_sym_4603
