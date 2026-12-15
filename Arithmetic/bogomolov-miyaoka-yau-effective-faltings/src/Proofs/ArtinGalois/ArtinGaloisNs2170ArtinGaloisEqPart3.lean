module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisLePart3

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_eq_lem_4010 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) (P : CoreArithmeticNs226 k F)
    (h : F) : combinatoricsGraphDef_30 k t P h = combinatoricsGraphDef_30 k x P (h * matrixLinearDef_196 k x t) := by
  unfold combinatoricsGraphDef_30
  rw [artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hx t]
  congr 1
  ring

private theorem artin_galois_eq_lem_958 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) (h : F) :
    combinatoricsGraphDef_30 k x P h = combinatoricsGraphDef_30 k P.u P (h * matrixLinearDef_196 k P.u x) :=
  artin_galois_eq_lem_4010 (artin_galois_exists_lem_894 P) hx P h

private theorem artin_galois_eq_zero_lem_264 (P : CoreArithmeticNs226 k F) {g : F} (hg : P.1 g ≤ 1) :
    combinatoricsGraphDef_30 k P.u P g = 0 :=
  artin_galois_eq_zero_lem_690 (artin_galois_exists_lem_894 P) P (by
    rw [artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P), mul_one]
    exact hg)

private theorem artin_galois_eq_zero_lem_624 (P : CoreArithmeticNs226 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    combinatoricsGraphDef_30 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [artin_galois_mem_lem_782 (artin_galois_exists_lem_894 P), artin_galois_eq_lem_1112]
  simp [hn]

private theorem artin_galois_eq_zero_lem_610 (P : CoreArithmeticNs226 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → combinatoricsGraphDef_30 k P.u P (matrixLinearDef_196 k P.u f) = 0 := by
  have hsep := artin_galois_exists_lem_894 P
  have hu0 : P.u ≠ 0 := P.artin_galois_ne_zero_lem_570.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact artin_galois_eq_zero_lem_264 P (artin_galois_le_lem_686 P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have h_step_hyp_41612 : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [h_step_hyp_41612, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.schemes_curves_le_lem_178 hf
        rw [← P.val_lt_lem_2 (mul_ne_zero h0 hu0), P.artin_galois_ne_zero_lem_4 h0 hu0, P.artin_galois_ne_zero_lem_570.2.1] at hlt
        exact (P.val_eq_zero_lem_16 _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : matrixLinearDef_196 k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, artin_galois_eq_lem_9070 hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, polynomial_rings_eq_lem_3710 hsep, ih g hreg, hd,
      artin_galois_eq_zero_lem_624 P _ (by omega), add_zero]

private theorem artin_galois_eq_zero_lem_466 (P : CoreArithmeticNs226 k F) (f : F) :
    combinatoricsGraphDef_30 k P.u P (matrixLinearDef_196 k P.u f) = 0 := by
  refine artin_galois_eq_zero_lem_610 P (-P.nat_deg_exists_lem f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.val_eq_zero_lem_16, P.artin_galois_ne_zero_lem_4 hf (pow_ne_zero _ P.artin_galois_ne_zero_lem_570.2.2), ← zpow_natCast, P.artin_galois_eq_zero_lem_668,
      P.artin_galois_ne_zero_lem_570.2.1]
    omega

theorem artin_galois_eq_lem_4556 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) :
    combinatoricsGraphDef_30 k x P (matrixLinearDef_196 k x f / f) = (P.nat_deg_exists_lem f : k) := by
  have hsep := artin_galois_exists_lem_894 P
  have hu0 : P.u ≠ 0 := P.artin_galois_ne_zero_lem_570.2.2
  set m := P.nat_deg_exists_lem f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.sum_eq_zero_lem_206 hw0, hw, P.artin_galois_ne_zero_lem_4 hf (zpow_ne_zero _ hu0), P.artin_galois_eq_zero_lem_668, P.artin_galois_ne_zero_lem_570.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have diff_on_diff_exists_lem_8 : matrixLinearDef_196 k P.u f / f =
      matrixLinearDef_196 k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, artin_galois_eq_lem_9070 hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [artin_galois_eq_lem_958 hx, ← mul_div_right_comm, mul_comm,
    ← artin_galois_eq_lem_5720 hsep hx f, diff_on_diff_exists_lem_8, polynomial_rings_eq_lem_3710 hsep, artin_galois_mem_lem_782 hsep, artin_galois_eq_lem_1112,
    artin_galois_eq_zero_lem_264 P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact artin_galois_le_lem_686 P hwv.le

theorem artin_galois_eq_zero_lem_186 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) (f : F) :
    combinatoricsGraphDef_30 k x P (matrixLinearDef_196 k x f) = 0 := by
  rw [artin_galois_eq_lem_958 hx, mul_comm, ← artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hx f]
  exact artin_galois_eq_zero_lem_466 P f

end ArtinGaloisNs2170
