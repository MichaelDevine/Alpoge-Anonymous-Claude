import Mathlib
import Proofs.AbelianHeights.VAbs186
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero
import Proofs.LinearRecurrence.LinearRecurrenceNs170DerivEq98
import Proofs.CoreArithmetic.CoreArithmeticNs3510CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3510CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.CoreArithmeticNs3510

open Polynomial

noncomputable section

theorem polynomial_rings_ne_zero_lem_458 (h2b : AbelianHeightsNs446.V.IsAbelianHeightsNeZeroPred18) (h5 : AbelianHeightsNs446.V.MatrixLinearNs848) : AbelianHeightsNs446.V.IsMvpolyPolyNeZeroPred48 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _ δ hδ
  have h_le_hyp_9356 : l - 1 ≠ 0 := sub_ne_zero.mpr val_fld_1682
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have val_fld_5152 : AbelianHeightsNs446.Q l C ^ 3 - AbelianHeightsNs446.R l C ^ 2 ≠ 0 := by
    have h := h5 towerBound l h_ne_zero_hyp_608 val_fld_1682 C
    simpa [AbelianHeightsNs446.MatrixLinearNs90, AbelianHeightsNs446.abelianHeightsDef_854, AbelianHeightsNs446.abelianHeightsDef_766, AbelianHeightsNs446.derivCoeffSumDef] using h
  have val_fld_3994 : AbelianHeightsNs446.R l C ^ 2 - AbelianHeightsNs446.Q l C ^ 3 ≠ 0 := by
    intro h; apply val_fld_5152; linear_combination -h
  have h_step_hyp_17840 : 2 * AbelianHeightsNs446.a l * l * (l - 1) = 1 := by
    rw [AbelianHeightsNs446.a]; field_simp
  set linear_recurrence_eq_lem_486 : towerBound := (2 * AbelianHeightsNs446.R l C * δ (AbelianHeightsNs446.R l C) - 3 * AbelianHeightsNs446.Q l C ^ 2 * δ (AbelianHeightsNs446.Q l C)) /
    (6 * (AbelianHeightsNs446.R l C ^ 2 - AbelianHeightsNs446.Q l C ^ 3)) with h_step_hyp_10784
  set linear_recurrence_eq_lem_500 : towerBound := (2 * AbelianHeightsNs446.Q l C * δ (AbelianHeightsNs446.R l C) - 3 * AbelianHeightsNs446.R l C * δ (AbelianHeightsNs446.Q l C)) /
    (6 * (AbelianHeightsNs446.R l C ^ 2 - AbelianHeightsNs446.Q l C ^ 3)) with h_step_hyp_15814
  have h_log_le_hyp_818 : δ (AbelianHeightsNs446.Q l C) = 2 * AbelianHeightsNs446.Q l C * linear_recurrence_eq_lem_486 - 2 * AbelianHeightsNs446.R l C * linear_recurrence_eq_lem_500 := by
    rw [h_step_hyp_10784, h_step_hyp_15814]; field_simp; ring
  have h_le_hyp_14672 : δ (AbelianHeightsNs446.R l C) = 3 * AbelianHeightsNs446.R l C * linear_recurrence_eq_lem_486 - 3 * AbelianHeightsNs446.Q l C ^ 2 * linear_recurrence_eq_lem_500 := by
    rw [h_step_hyp_10784, h_step_hyp_15814]; field_simp; ring
  set ι := algebraMap towerBound (RatFunc towerBound) with hι
  have h_inj_hyp_116 : Function.Injective ι := (algebraMap towerBound (RatFunc towerBound)).injective
  set x : RatFunc towerBound := RatFunc.X with h_step_hyp_6264
  set F := algebraMap towerBound[X] (RatFunc towerBound) (AbelianHeightsNs446.f l) with h_step_hyp_33128
  set PolynomialRingsNs1186 := algebraMap towerBound[X] (RatFunc towerBound) (derivative (AbelianHeightsNs446.f l)) with h_step_hyp_63308
  set X := AbelianHeightsNs446.V.abelianHeightsDef_156 l C with h_step_hyp_53260
  set MatrixLinearNs596 := AbelianHeightsNs446.MatrixLinearNs596 l C with h_step_hyp_18254
  set combinatorics_graph_mem_lem_360 : RatFunc towerBound := ((AbelianHeightsNs446.nat_deg_exists_lem l C : ℕ) : RatFunc towerBound) with h_step_hyp_6952
  have h_step_hyp_29042 : derivDef_58 x = 1 := deriv_eq_zero_lem_62
  have h_step_hyp_41614 : deriv_eq_zero_lem δ x = 0 := core_arithmetic_eq_zero_lem_690 δ
  have hdc : ∀ c : towerBound, derivDef_58 (ι c) = 0 := deriv_eq_zero_lem_24
  have artin_galois_eq_lem_7246 : ∀ c : towerBound, deriv_eq_zero_lem δ (ι c) = ι (δ c) := core_arithmetic_eq_lem_16474 δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [h_step_hyp_33128, AbelianHeightsNs446.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, poly_eq_lem_210]
  have val_fld_1424 : PolynomialRingsNs1186 = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [h_step_hyp_63308, ← deriv_eq_lem_412, ← h_step_hyp_33128, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, h_step_hyp_29042, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [AbelianHeightsNs446.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : towerBound)
  have hM : ∀ z, AbelianHeightsNs446.M l z = PolynomialRingsNs1186 * z + 2 * F * derivDef_58 z := by
    intro z; rw [AbelianHeightsNs446.M, core_arithmetic_ne_zero_lem_56]
  have hV1 : X = x + ι (AbelianHeightsNs446.p l C) - (PolynomialRingsNs1186 * MatrixLinearNs596 + 2 * F * derivDef_58 MatrixLinearNs596) := by
    rw [← hM]; exact AbelianHeightsNs446.V.abelian_heights_eq_lem_2598 towerBound l C
  have hV2 : F * derivDef_58 X ^ 2 = combinatorics_graph_mem_lem_360 * (X ^ 3 - 3 * ι (AbelianHeightsNs446.Q l C) * X + 2 * ι (AbelianHeightsNs446.R l C)) := by
    have h := h2b towerBound l h_ne_zero_hyp_608 val_fld_1682 C
    rw [AbelianHeightsNs446.poly_eq_lem_358 l C hn, core_arithmetic_ne_zero_lem_56] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have h_eq_hyp_2362 : combinatorics_graph_mem_lem_360 = ι (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound) := by rw [h_step_hyp_6952, map_natCast]
  have h_ne_zero_hyp_114 : combinatorics_graph_mem_lem_360 ≠ 0 := by
    rw [h_eq_hyp_2362]; exact (map_ne_zero ι).mpr hn
  have hdn : derivDef_58 combinatorics_graph_mem_lem_360 = 0 := by rw [h_eq_hyp_2362]; exact hdc _
  have abs_exists_lem_488 : deriv_eq_zero_lem δ combinatorics_graph_mem_lem_360 = 0 := by rw [h_eq_hyp_2362, artin_galois_eq_lem_7246, Derivation.map_natCast, map_zero]
  have h_le_hyp_4608 : deriv_eq_zero_lem δ (ι l) = 1 := by rw [artin_galois_eq_lem_7246, hδ, map_one]
  have ha : 2 * ι (AbelianHeightsNs446.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι h_step_hyp_17840
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : derivDef_58 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_18710 X h0
    have h_step_hyp_8770 : AbelianHeightsNs446.M l MatrixLinearNs596 = ι (AbelianHeightsNs446.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (AbelianHeightsNs446.V.coprime_exists_lem_28 towerBound l h_ne_zero_hyp_608 val_fld_1682 MatrixLinearNs596 _ _ h_step_hyp_8770).2.2
    exact one_ne_zero this
  have heq' : deriv_eq_zero_lem δ (ι (AbelianHeightsNs446.Q l C)) = 2 * ι (AbelianHeightsNs446.Q l C) * ι linear_recurrence_eq_lem_486 - 2 * ι (AbelianHeightsNs446.R l C) * ι linear_recurrence_eq_lem_500 := by
    rw [artin_galois_eq_lem_7246, h_log_le_hyp_818]; simp only [map_sub, map_mul, map_ofNat]
  have h_step_hyp_47744 : deriv_eq_zero_lem δ (ι (AbelianHeightsNs446.R l C)) = 3 * ι (AbelianHeightsNs446.R l C) * ι linear_recurrence_eq_lem_486 - 3 * ι (AbelianHeightsNs446.Q l C) ^ 2 * ι linear_recurrence_eq_lem_500 := by
    rw [artin_galois_eq_lem_7246, h_le_hyp_14672]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := core_arithmetic_prop_lem_2390 derivDef_58 (deriv_eq_zero_lem δ) x (ι l) (ι (AbelianHeightsNs446.p l C)) (ι (AbelianHeightsNs446.Q l C)) (ι (AbelianHeightsNs446.R l C)) combinatorics_graph_mem_lem_360
    (ι (AbelianHeightsNs446.a l)) (ι linear_recurrence_eq_lem_486) (ι linear_recurrence_eq_lem_500) MatrixLinearNs596 X F PolynomialRingsNs1186 deriv_eq_zero_lem_62 (core_arithmetic_eq_zero_lem_690 δ) (hdc _) h_le_hyp_4608 (hdc _)
    heq' (hdc _) h_step_hyp_47744 hdn abs_exists_lem_488 (hdc _) (hdc _) (hdc _)
    (matrix_linear_mem_lem_14 δ) hF val_fld_1424 hV1 hV2 hX1 hF0 ha
  obtain ⟨z, h_step_hyp_5108⟩ : ∃ z, z = (deriv_eq_zero_lem δ X - (ι linear_recurrence_eq_lem_500 * X ^ 2 + ι linear_recurrence_eq_lem_486 * X - 2 * ι (AbelianHeightsNs446.Q l C) * ι linear_recurrence_eq_lem_500) +
      2 * ι (AbelianHeightsNs446.a l) * x * (x - 1) * derivDef_58 X - ι linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * derivDef_58 X) / (derivDef_58 X * F) := ⟨_, rfl⟩
  rw [← h_step_hyp_5108] at hs1
  have h_ne_zero_hyp_434 : AbelianHeightsNs446.M l z = ι (linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500 * AbelianHeightsNs446.p l C - 2 * AbelianHeightsNs446.a l * l) + ι (2 * AbelianHeightsNs446.a l - linear_recurrence_eq_lem_500) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨h_step_hyp_21172, hα, hβ⟩ := AbelianHeightsNs446.V.coprime_exists_lem_28 towerBound l h_ne_zero_hyp_608 val_fld_1682 z _ _ h_ne_zero_hyp_434
  have core_arithmetic_eq_lem_1694 : linear_recurrence_eq_lem_500 = 2 * AbelianHeightsNs446.a l := by linear_combination -hβ
  have schemes_curves_mem_lem_272 : linear_recurrence_eq_lem_486 = 2 * AbelianHeightsNs446.a l * (AbelianHeightsNs446.p l C + l) := by linear_combination hα + AbelianHeightsNs446.p l C * core_arithmetic_eq_lem_1694
  have hη : deriv_eq_zero_lem δ X = (2 * ι (AbelianHeightsNs446.a l) * X ^ 2 + 2 * ι (AbelianHeightsNs446.a l) * (ι (AbelianHeightsNs446.p l C) + ι l) * X -
      2 * ι (AbelianHeightsNs446.Q l C) * (2 * ι (AbelianHeightsNs446.a l))) - 2 * ι (AbelianHeightsNs446.a l) * x * (x - 1) * derivDef_58 X +
      2 * ι (AbelianHeightsNs446.a l) * F * MatrixLinearNs596 * derivDef_58 X := by
    have h_le_hyp_6212 : ι linear_recurrence_eq_lem_500 = 2 * ι (AbelianHeightsNs446.a l) := by rw [core_arithmetic_eq_lem_1694, map_mul, map_ofNat]
    have h_le_hyp_3308 : ι linear_recurrence_eq_lem_486 = 2 * ι (AbelianHeightsNs446.a l) * (ι (AbelianHeightsNs446.p l C) + ι l) := by
      rw [schemes_curves_mem_lem_272, map_mul, map_mul, map_add, map_ofNat]
    rw [h_step_hyp_21172, eq_comm, div_eq_zero_iff] at h_step_hyp_5108
    rcases h_step_hyp_5108 with h | h
    · rw [h_le_hyp_3308, h_le_hyp_6212] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have val_fld_5182 := zmod_eq_lem_808 derivDef_58 (ι (AbelianHeightsNs446.Q l C)) (ι (AbelianHeightsNs446.R l C)) combinatorics_graph_mem_lem_360 X F PolynomialRingsNs1186
    (by rw [h_step_hyp_33128, h_step_hyp_63308, deriv_eq_lem_412]) (hdc _) (hdc _) hdn hV2 hX1
  have det_eq_lem_132 := core_arithmetic_prop_lem_2588 derivDef_58 (deriv_eq_zero_lem δ) x (ι l) (ι (AbelianHeightsNs446.p l C)) (ι (AbelianHeightsNs446.Q l C)) combinatorics_graph_mem_lem_360 (ι (AbelianHeightsNs446.a l)) MatrixLinearNs596 X F PolynomialRingsNs1186
    deriv_eq_zero_lem_62 (core_arithmetic_eq_zero_lem_690 δ) (hdc _) h_le_hyp_4608 hdn (hdc _) (hdc _) (matrix_linear_mem_lem_14 δ) hF val_fld_1424 hV1 val_fld_5182 hη h_ne_zero_hyp_114 ha
  have h_eq_hyp_8578 := det_eq_lem_132
  rw [← hM, artin_galois_eq_lem_7246] at h_eq_hyp_8578
  have h_step_hyp_58246 : AbelianHeightsNs446.M l (deriv_eq_zero_lem δ MatrixLinearNs596 + ι (AbelianHeightsNs446.a l) * (derivDef_58 X / combinatorics_graph_mem_lem_360 + (X + 3 * x - 2 - ι (AbelianHeightsNs446.p l C)) * MatrixLinearNs596 +
      2 * x * (x - 1) * derivDef_58 MatrixLinearNs596 - 1)) =
      ι (δ (AbelianHeightsNs446.p l C) - AbelianHeightsNs446.a l * (AbelianHeightsNs446.p l C ^ 2 + 2 * l * AbelianHeightsNs446.p l C + l - AbelianHeightsNs446.Q l C)) + ι 0 * x := by
    rw [h_eq_hyp_8578]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (AbelianHeightsNs446.V.coprime_exists_lem_28 towerBound l h_ne_zero_hyp_608 val_fld_1682 _ _ _ h_step_hyp_58246).2.1
  have h_mem_hyp_3054 : δ (AbelianHeightsNs446.p l C) = AbelianHeightsNs446.a l * (AbelianHeightsNs446.p l C ^ 2 + 2 * l * AbelianHeightsNs446.p l C + l - AbelianHeightsNs446.Q l C) := by
    linear_combination hp
  have h_ne_zero_hyp_1834 : δ (AbelianHeightsNs446.a l) = -(2 * AbelianHeightsNs446.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ h_step_hyp_17840
    have hδ2 : δ (2 : towerBound) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (AbelianHeightsNs446.a l) * h - δ (AbelianHeightsNs446.a l) * h_step_hyp_17840
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (AbelianHeightsNs446.derivCoeffSumDef l C) (AbelianHeightsNs446.D ℤ (AbelianHeightsNs446.abelianHeightsDef_498 ℤ))
    rw [AbelianHeightsNs446.deriv_eq_lem_392, map_one, hδ]
  · show δ (AbelianHeightsNs446.a l) = MvPolynomial.aeval (AbelianHeightsNs446.derivCoeffSumDef l C) (AbelianHeightsNs446.D ℤ (AbelianHeightsNs446.abelianHeightsDef_204 ℤ))
    rw [AbelianHeightsNs446.deriv_eq_lem_672]
    simp [AbelianHeightsNs446.abelianHeightsDef_204, AbelianHeightsNs446.abelianHeightsDef_498, AbelianHeightsNs446.derivCoeffSumDef, h_ne_zero_hyp_1834]
  · show δ (AbelianHeightsNs446.P l C) = MvPolynomial.aeval (AbelianHeightsNs446.derivCoeffSumDef l C) (AbelianHeightsNs446.D ℤ (AbelianHeightsNs446.abelianHeightsDef_604 ℤ))
    rw [AbelianHeightsNs446.deriv_eq_lem_564]
    simp [AbelianHeightsNs446.abelianHeightsDef_204, AbelianHeightsNs446.abelianHeightsDef_498, AbelianHeightsNs446.abelianHeightsDef_604, AbelianHeightsNs446.abelianHeightsDef_854, AbelianHeightsNs446.abelianHeightsDef_244, AbelianHeightsNs446.derivCoeffSumDef, AbelianHeightsNs446.P, h_mem_hyp_3054, hδ]
    linear_combination -h_step_hyp_17840
  · show δ (AbelianHeightsNs446.Q l C) = MvPolynomial.aeval (AbelianHeightsNs446.derivCoeffSumDef l C) (AbelianHeightsNs446.D ℤ (AbelianHeightsNs446.abelianHeightsDef_854 ℤ))
    rw [AbelianHeightsNs446.deriv_eq_lem_470]
    simp [AbelianHeightsNs446.abelianHeightsDef_204, AbelianHeightsNs446.abelianHeightsDef_604, AbelianHeightsNs446.abelianHeightsDef_854, AbelianHeightsNs446.abelianHeightsDef_766, AbelianHeightsNs446.derivCoeffSumDef, AbelianHeightsNs446.P, h_log_le_hyp_818, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694]
    ring
  · show δ (AbelianHeightsNs446.R l C) = MvPolynomial.aeval (AbelianHeightsNs446.derivCoeffSumDef l C) (AbelianHeightsNs446.D ℤ (AbelianHeightsNs446.abelianHeightsDef_766 ℤ))
    rw [AbelianHeightsNs446.deriv_eq_lem_804]
    simp [AbelianHeightsNs446.abelianHeightsDef_204, AbelianHeightsNs446.abelianHeightsDef_604, AbelianHeightsNs446.abelianHeightsDef_854, AbelianHeightsNs446.abelianHeightsDef_766, AbelianHeightsNs446.derivCoeffSumDef, AbelianHeightsNs446.P, h_le_hyp_14672, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694]
    ring

end

end AbelianHeightsNs446.V.CoreArithmeticNs3510
