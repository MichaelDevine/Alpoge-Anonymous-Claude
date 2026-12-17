module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_12706 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {δ : ℕ} (c : aux_sym_7328 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem aux_sym_3774 : Prime (X 0 : aux_sym_7579 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (aux_sym_7328 p))
  rw [← finSuccEquiv_X_zero (R := aux_sym_7328 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (aux_sym_7328 p) 1).toMulEquiv).mp h

theorem aux_lem_30156 (h_step_6227 : mvpolyPolyZmodDef_3) : primeCoprimeDef_3 := by
  intro p _ a b x ha hb _ h_step_45953 hx
  haveI : DecompositionMonoid (aux_sym_7579 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (aux_sym_7579 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (aux_sym_7579 p); exact inferInstance)
  have h_step_44602 : (b : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (aux_sym_7328 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_step_38497 : ((x 0 : ℤ) : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_step_46933 : ((x 1 : ℤ) : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_step_26440 : mvpolyDef_159 p (aux_sym_7392 a b x) =
      C (((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : aux_sym_7328 p) ^ b) * X 1 ^ a := by
    simp [mvpolyDef_159, aux_sym_7392]
  have hpd : pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) = C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_step_26440, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a ≠ 0 := mul_ne_zero h_step_44602 (pow_ne_zero _ h_step_46933)
  have hX : ¬ (X 0 : aux_sym_7579 p) ∣ mvpolyDef_159 p (aux_sym_7392 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → aux_sym_7328 p)) he
    rw [h_step_26440] at h
    simp [zero_pow hb.ne', h_step_38497] at h
  have h_step_43061 : IsRelPrime (X 0 : aux_sym_7579 p) (mvpolyDef_159 p (aux_sym_7392 a b x)) := by
    intro d h_step_17414 h_step_53698
    obtain ⟨e, he⟩ := h_step_17414
    rcases aux_sym_3774.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ h_step_53698) hX
  have h_step_16815 : IsRelPrime (C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) : aux_sym_7579 p) (mvpolyDef_159 p (aux_sym_7392 a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p (aux_sym_7392 a b x),
    -(C (b : aux_sym_7328 p) * X 1 ^ p * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x))), p • ((b - 1) • aux_sym_5167.AuxNs191.wt a b 0), ?_,
    (aux_lem_12706 _ ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 0).pow (b - 1))).pow p,
    (h_step_16815.mul_left h_step_43061.pow_left).pow_left, ?_⟩
  · rw [mvpolyPolyDef_21, hpd]
  · rw [(h_step_6227 p a b 0 (aux_sym_7392 a b x)).1, ← map_neg]
    congr 1
    ring

end aux_sym_5167.AuxNs191.aux_sym_9507
