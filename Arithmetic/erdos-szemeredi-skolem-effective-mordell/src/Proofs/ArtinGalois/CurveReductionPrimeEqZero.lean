module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart8

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem prime_eq_zero_lem_38 (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_le_lem_3548 (P : CoreArithmeticNs226 k F) {f : F} (core_arithmetic_eq_zero_lem_46 : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.nat_deg_exists_lem f ≤ n := by
  rwa [CoreArithmeticNs226.sum_eq_zero_lem_206 P core_arithmetic_eq_zero_lem_46, WithZero.exp_le_exp] at hf

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F)
include hx

theorem artin_galois_eq_lem_3804 (f : F) :
    P.1 (matrixLinearDef_196 k x f) = P.1 (matrixLinearDef_196 k P.u f) * WithZero.exp (submoduleSuppDef k x P) := by
  have hu := artin_galois_exists_lem_894 P
  have coeff_ne_zero_of_val_lem : matrixLinearDef_196 k P.u x ≠ 0 := (artin_galois_iff_lem_552 hu).1 hx
  rw [artin_galois_eq_lem_5720 hu hx f, map_mul, CoreArithmeticNs226.sum_eq_zero_lem_206 P coeff_ne_zero_of_val_lem, artin_galois_ne_zero_lem_34 hx, artinGaloisDef_216, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem artin_galois_le_lem_3422 {f : F} (hf : P.1 f ≤ 1) :
    P.1 (matrixLinearDef_196 k x f) ≤ WithZero.exp (submoduleSuppDef k x P) := by
  rw [artin_galois_eq_lem_3804 hx P]
  simpa using mul_le_mul_left (artin_galois_le_lem_686 P hf) (WithZero.exp (submoduleSuppDef k x P))

theorem artin_galois_le_lem_796 {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (matrixLinearDef_196 k x f) ≤ WithZero.exp (n + 1 + submoduleSuppDef k x P) := by
  rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
  · simp
  have h1 := artin_galois_le_lem_3548 P core_arithmetic_eq_zero_lem_46 hf
  rw [artin_galois_eq_lem_3804 hx P, WithZero.exp_add]
  gcongr
  exact (artin_galois_le_lem_3214 P core_arithmetic_eq_zero_lem_46).trans (WithZero.exp_le_exp.2 (by omega))

theorem artin_galois_eq_lem_382 {f : F} (hf : ((P.nat_deg_exists_lem f : ℤ) : k) ≠ 0) :
    P.1 (matrixLinearDef_196 k x f) = P.1 f * WithZero.exp (1 + submoduleSuppDef k x P) := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hf
  obtain ⟨hd, h_step_hyp_30152⟩ := artin_galois_ne_zero_lem_544 P core_arithmetic_eq_zero_lem_46 hf
  rw [artin_galois_eq_lem_3804 hx P, CoreArithmeticNs226.sum_eq_zero_lem_206 P hd, CoreArithmeticNs226.sum_eq_zero_lem_206 P core_arithmetic_eq_zero_lem_46, h_step_hyp_30152, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem artin_galois_le_of_prime_lem_74 (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (matrixLinearDef_196 k x f) ≤ WithZero.exp ((p : ℤ) * a + submoduleSuppDef k x P) := by
  rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
  · simp
  have h1 := artin_galois_le_lem_3548 P core_arithmetic_eq_zero_lem_46 hf
  obtain ⟨-, hu1, hu0⟩ := CoreArithmeticNs226.artin_galois_ne_zero_lem_570 P
  set v := f * P.u ^ ((p : ℤ) * a) with h_step_hyp_56988
  have abs_sum_le_lem_246 : v ≠ 0 := mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, h_step_hyp_56988, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← CoreArithmeticNs226.val_eq_zero_lem_16, h_step_hyp_56988, CoreArithmeticNs226.artin_galois_ne_zero_lem_4 P core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ hu0), CoreArithmeticNs226.artin_galois_eq_zero_lem_668, hu1]
    omega
  have hD : matrixLinearDef_196 k P.u f = (P.u ^ (-a)) ^ p * matrixLinearDef_196 k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, prime_eq_zero_lem_38 p, smul_zero, add_zero, smul_eq_mul]
  rw [artin_galois_eq_lem_3804 hx P, hD, map_mul, hcp, CoreArithmeticNs226.sum_eq_zero_lem_206 P (zpow_ne_zero _ hu0), CoreArithmeticNs226.artin_galois_eq_zero_lem_668,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (artin_galois_le_lem_686 P hv1) (WithZero.exp ((p : ℤ) * a))

end Arithmetic2.CurveReduction
