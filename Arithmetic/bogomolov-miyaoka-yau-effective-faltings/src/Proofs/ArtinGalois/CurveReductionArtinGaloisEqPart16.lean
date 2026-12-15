module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart8

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L]

theorem artin_galois_eq_lem_4702 {z : L} (hz : IsDerivCoeffExistsPred2 k z) (P : CoreArithmeticNs226 k L) :
    matrixLinearDef_196 k z P.u * matrixLinearDef_196 k P.u z = 1 := by
  have h := artin_galois_eq_lem_5720 hz (artin_galois_exists_lem_894 P) z
  rwa [artin_galois_eq_lem_9070 hz, eq_comm] at h

theorem artin_galois_eq_lem_2132 {z : L} (hz : IsDerivCoeffExistsPred2 k z) (P : CoreArithmeticNs226 k L) :
    P.1 (matrixLinearDef_196 k z P.u) = WithZero.exp (submoduleSuppDef k z P) := by
  have h := artin_galois_eq_lem_4702 hz P
  have h2 : matrixLinearDef_196 k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.sum_eq_zero_lem_206 h2, artin_galois_ne_zero_lem_34 hz, artinGaloisDef_216, WithZero.exp_neg,
    inv_inv]

theorem artin_galois_mem_lem_532 {z : L} (hz : IsDerivCoeffExistsPred2 k z) {E : CoreArithmeticNs1746 k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ matrixDef_200 E) :
    matrixLinearDef_196 k z f ∈ matrixDef_200 (submoduleSuppDef k z + 2 • E) := by
  rw [artin_galois_iff_lem_392]
  intro P
  rw [artin_galois_eq_lem_5720 hz (artin_galois_exists_lem_894 P) f, map_mul, artin_galois_eq_lem_2132 hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have h_step_hyp_4904 : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (artin_galois_le_lem_686 P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (artin_galois_le_lem_3214 P core_arithmetic_eq_zero_lem_46).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (artin_galois_iff_lem_798 core_arithmetic_eq_zero_lem_46).1 hf P
    have h3 : P.nat_deg_exists_lem f < 0 := by
      rw [← not_le, CoreArithmeticNs226.val_eq_zero_lem_16]
      exact h1
    omega

theorem artin_galois_ne_zero_lem_504 {z : L} (hz : IsDerivCoeffExistsPred2 k z) {P : CoreArithmeticNs226 k L} {f : L} (hf : P.nat_deg_exists_lem f = 1) :
    matrixLinearDef_196 k z f ≠ 0 ∧ P.nat_deg_exists_lem (matrixLinearDef_196 k z f) = -submoduleSuppDef k z P := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hf
  obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := artin_galois_ne_zero_lem_544 P core_arithmetic_eq_zero_lem_46 (by rw [hf]; simp)
  have hu0 : matrixLinearDef_196 k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (artin_galois_eq_lem_4702 hz P)
  rw [artin_galois_eq_lem_5720 hz (artin_galois_exists_lem_894 P) f]
  refine ⟨mul_ne_zero hu0 coeff_ne_zero_of_val_lem, ?_⟩
  rw [P.artin_galois_ne_zero_lem_4 hu0 coeff_ne_zero_of_val_lem, h_step_hyp_30152, hf, sub_self, add_zero, CoreArithmeticNs226.nat_deg_exists_lem, artin_galois_eq_lem_2132 hz P,
    WithZero.log_exp]

theorem artin_galois_iff_lem_534 {x z : L} (hx : IsDerivCoeffExistsPred2 k x) (hz : IsDerivCoeffExistsPred2 k z) (n : ℕ) (h : L) :
    h ∈ submoduleDef_316 k x n ↔ h / matrixLinearDef_196 k x z ^ n ∈ submoduleDef_316 k z n := by
  have hw : matrixLinearDef_196 k x z ≠ 0 := (artin_galois_iff_lem_552 hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (matrixLinearDef_196 k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / matrixLinearDef_196 k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have h_step_hyp_42908 : val_iff_lem_160 k (h / matrixLinearDef_196 k x z ^ n) = val_iff_lem_160 k h - (n : ℤ) • val_iff_lem_160 k (matrixLinearDef_196 k x z) := by
    rw [div_eq_mul_inv, witt_subspace_ne_zero_lem_262 hh hn, ← zpow_natCast, ← zpow_neg, artin_galois_iff_lem_230, neg_smul,
      ← sub_eq_add_neg]
  rw [submoduleDef_316, submoduleDef_316, artin_galois_iff_lem_658 hh, artin_galois_iff_lem_658 hq, artin_galois_eq_lem_1198 hx hz, h_step_hyp_42908, smul_add]
  have e : val_iff_lem_160 k h - (n : ℤ) • val_iff_lem_160 k (matrixLinearDef_196 k x z) + ((n : ℤ) • submoduleSuppDef k x + (n : ℤ) • val_iff_lem_160 k (matrixLinearDef_196 k x z)) =
      val_iff_lem_160 k h + (n : ℤ) • submoduleSuppDef k x := by abel
  rw [e]

end Arithmetic2.CurveReduction
