module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart3

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_1374 (P : CoreArithmeticNs226 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem mvpoly_poly_prime_spectrum_le_lem {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem artin_galois_eq_lem_1666 (P : CoreArithmeticNs226 k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0) (hM : 1 ≤ M)
    (a : k) :
    matrixLinearDef_196 k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have coeff_ne_zero_of_val_lem : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P), smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
    ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ coeff_ne_zero_of_val_lem]
  congr 2
  ring

private theorem artin_galois_le_lem_3670 (P : CoreArithmeticNs226 k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - matrixLinearDef_196 k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.artin_galois_ne_zero_lem_570.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, artin_galois_eq_lem_1374]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - matrixLinearDef_196 k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - matrixLinearDef_196 k P.u (G - T) := by
    rw [map_sub, hT, artin_galois_eq_lem_1666 P hk (by omega) a, sub_mul, mul_assoc, zpow_neg,
      ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, artin_galois_eq_lem_1374, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (mvpoly_poly_prime_spectrum_le_lem (P.schemes_curves_le_lem_178 hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have coeff_ne_zero_of_val_lem : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have h_step_hyp_30152 : P.nat_deg_exists_lem (G - T) = 2 - (M : ℤ) := by
      rw [CoreArithmeticNs226.nat_deg_exists_lem, hG, WithZero.log_exp]
      ring
    refine (artin_galois_le_lem_3214 P coeff_ne_zero_of_val_lem).trans (WithZero.exp_le_exp.2 ?_)
    rw [h_step_hyp_30152]
    omega

theorem artin_galois_le_lem_2528 {w : F} (hw : IsDerivCoeffExistsPred2 k w) (S : Finset (CoreArithmeticNs226 k F)) {M : ℕ}
    (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * matrixLinearDef_196 k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S, Q.1 ((h - matrixLinearDef_196 k w G) * matrixLinearDef_196 k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * matrixLinearDef_196 k Q.u w * Q.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      Q.u ^ (1 - (M : ℤ))) fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (matrixLinearDef_196 k w G), ← artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 Q) hw G]
  exact artin_galois_le_lem_3670 Q hM hk (hh Q hQ) (hG Q hQ)

end ArtinGaloisNs2170
