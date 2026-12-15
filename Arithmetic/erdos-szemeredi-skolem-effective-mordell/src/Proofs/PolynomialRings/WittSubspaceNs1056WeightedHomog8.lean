module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem weighted_homog_prop_lem_8 {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {δ : ℕ} (c : CoreArithmeticNs2718 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem prime_eq_lem_98 : Prime (X 0 : MatrixLinearNs1918 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (CoreArithmeticNs2718 p))
  rw [← finSuccEquiv_X_zero (R := CoreArithmeticNs2718 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (CoreArithmeticNs2718 p) 1).toMulEquiv).mp h

theorem polynomial_rings_eq_lem_6726 (h_step_hyp_7112 : IsMvpolyPolyWeightedHomogExistsPred32) : IsPrimeCoprimeLtPred := by
  intro p _ a b x ha hb _ h_lt_hyp_1898 hx
  haveI : DecompositionMonoid (MatrixLinearNs1918 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
  have h_step_hyp_50392 : (b : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_ne_zero_hyp_1380 : ((x 0 : ℤ) : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_ne_zero_hyp_1748 : ((x 1 : ℤ) : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_step_hyp_29950 : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) =
      C (((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : CoreArithmeticNs2718 p) ^ b) * X 1 ^ a := by
    simp [mvpolyPolyMvpolyDef_204, mvpolyPolyDef_976]
  have hpd : pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) = C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_step_hyp_29950, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a ≠ 0 := mul_ne_zero h_step_hyp_50392 (pow_ne_zero _ h_ne_zero_hyp_1748)
  have hX : ¬ (X 0 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → CoreArithmeticNs2718 p)) he
    rw [h_step_hyp_29950] at h
    simp [zero_pow hb.ne', h_ne_zero_hyp_1380] at h
  have h_prime_hyp_18 : IsRelPrime (X 0 : MatrixLinearNs1918 p) (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) := by
    intro d h_step_hyp_19662 h_step_hyp_60666
    obtain ⟨e, he⟩ := h_step_hyp_19662
    rcases prime_eq_lem_98.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ h_step_hyp_60666) hX
  have h_prime_hyp_6 : IsRelPrime (C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) : MatrixLinearNs1918 p) (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p (mvpolyPolyDef_976 a b x),
    -(C (b : CoreArithmeticNs2718 p) * X 1 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x))), p • ((b - 1) • Arithmetic2.Roth.wt a b 0), ?_,
    (weighted_homog_prop_lem_8 _ ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 0).pow (b - 1))).pow p,
    (h_prime_hyp_6.mul_left h_prime_hyp_18.pow_left).pow_left, ?_⟩
  · rw [mvpolyPolyDerivDef_54, hpd]
  · rw [(h_step_hyp_7112 p a b 0 (mvpolyPolyDef_976 a b x)).1, ← map_neg]
    congr 1
    ring

end Arithmetic2.Roth.WittSubspaceNs1056
