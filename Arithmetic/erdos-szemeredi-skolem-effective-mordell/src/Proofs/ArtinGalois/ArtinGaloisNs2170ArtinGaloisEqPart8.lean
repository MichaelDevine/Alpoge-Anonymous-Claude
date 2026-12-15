module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart9

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_218 (P : CoreArithmeticNs226 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem artin_galois_eq_lem_4702 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) :
    matrixLinearDef_196 k P.u x * matrixLinearDef_196 k x P.u = 1 := by
  rw [← artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hx, artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P)]

private theorem artin_galois_eq_lem_7492 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) :
    artinGaloisDef_216 k x P = -P.nat_deg_exists_lem (matrixLinearDef_196 k x P.u) := by
  have h := artin_galois_eq_lem_4702 hx P
  have h1 : matrixLinearDef_196 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : matrixLinearDef_196 k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.artin_galois_ne_zero_lem_4 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.artin_galois_ne_zero_lem_566] at this
  rw [artinGaloisDef_216]
  omega

theorem artin_galois_ne_zero_lem_34 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) : submoduleSuppDef k x P = artinGaloisDef_216 k x P := by
  have hd : matrixLinearDef_196 k x ≠ 0 := fun e => by
    simpa [e] using artin_galois_eq_lem_9070 hx
  obtain ⟨W, hW⟩ := schemes_curves_exists_lem_208 hd
  have hfin : (Function.support fun P : CoreArithmeticNs226 k F => artinGaloisDef_216 k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, artin_galois_eq_lem_7492 hx Q] using hQ
  simp only [submoduleSuppDef, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem artin_galois_eq_lem_1198 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) :
    submoduleSuppDef k t = submoduleSuppDef k x + val_iff_lem_160 k (matrixLinearDef_196 k x t) := by
  ext P
  have h1 : matrixLinearDef_196 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (artin_galois_eq_lem_4702 hx P)
  have h2 : matrixLinearDef_196 k x t ≠ 0 := (artin_galois_iff_lem_552 hx).1 ht
  rw [Finsupp.add_apply, artin_galois_ne_zero_lem_34 hx, artin_galois_ne_zero_lem_34 ht, supp_eq_lem_4, artinGaloisDef_216, artinGaloisDef_216,
    artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hx, P.artin_galois_ne_zero_lem_4 h1 h2]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_7738 (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.nat_deg_exists_lem f := by
  refine ⟨f * P.u ^ (-P.nat_deg_exists_lem f), ?_, ?_⟩
  · rw [map_mul, artin_galois_eq_lem_218, P.sum_eq_zero_lem_206 hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.artin_galois_ne_zero_lem_570.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem artin_galois_le_lem_686 (P : CoreArithmeticNs226 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (matrixLinearDef_196 k P.u f) ≤ 1 := by
  have := schemes_curves_le_lem_428 (matrixLinearDef_196 k P.u) P hf
  rwa [artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P), map_one] at this

private theorem artin_galois_eq_lem_1572 (P : CoreArithmeticNs226 k F) (w : F) (n : ℤ) :
    matrixLinearDef_196 k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * matrixLinearDef_196 k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem artin_galois_le_lem_3214 (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) :
    P.1 (matrixLinearDef_196 k P.u f) ≤ WithZero.exp (1 - P.nat_deg_exists_lem f) := by
  obtain ⟨w, hw, hfw⟩ := artin_galois_eq_lem_7738 P hf
  conv_lhs => rw [hfw]
  rw [artin_galois_eq_lem_1572]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, artin_galois_eq_lem_218, neg_sub]
    exact mul_le_of_le_one_left' (abs_le_lem_1042 P _)
  · rw [map_mul, artin_galois_eq_lem_218]
    exact (mul_le_of_le_one_right' (artin_galois_le_lem_686 P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem artin_galois_ne_zero_lem_544 (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) (hn : (P.nat_deg_exists_lem f : k) ≠ 0) :
    matrixLinearDef_196 k P.u f ≠ 0 ∧ P.nat_deg_exists_lem (matrixLinearDef_196 k P.u f) = P.nat_deg_exists_lem f - 1 := by
  obtain ⟨w, hw, hfw⟩ := artin_galois_eq_lem_7738 P hf
  have h1 : P.1 (algebraMap k F (P.nat_deg_exists_lem f : k) * w * P.u ^ (P.nat_deg_exists_lem f - 1)) =
      WithZero.exp (1 - P.nat_deg_exists_lem f) := by
    rw [map_mul, map_mul, hw, mul_one, artin_galois_eq_lem_218, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.nat_deg_exists_lem f * matrixLinearDef_196 k P.u w) < WithZero.exp (1 - P.nat_deg_exists_lem f) := by
    rw [map_mul, artin_galois_eq_lem_218]
    exact (mul_le_of_le_one_right' (artin_galois_le_lem_686 P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have core_arithmetic_eq_lem_15176 : P.1 (matrixLinearDef_196 k P.u f) = WithZero.exp (1 - P.nat_deg_exists_lem f) := by
    conv_lhs => rw [hfw]
    rw [artin_galois_eq_lem_1572, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : matrixLinearDef_196 k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at core_arithmetic_eq_lem_15176
    exact WithZero.exp_ne_zero core_arithmetic_eq_lem_15176.symm
  refine ⟨h0, ?_⟩
  rw [CoreArithmeticNs226.nat_deg_exists_lem, core_arithmetic_eq_lem_15176, WithZero.log_exp]
  omega

end ArtinGaloisNs2170
