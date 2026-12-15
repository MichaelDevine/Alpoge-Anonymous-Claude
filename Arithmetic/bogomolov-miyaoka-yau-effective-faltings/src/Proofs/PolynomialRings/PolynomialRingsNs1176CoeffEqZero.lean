import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsDomainNs2DomainSuppCoeffSum
import Proofs.MatrixLinear.MatrixLinearNs1668MvpolyPolyDeg
import Proofs.PolynomialRings.PolynomialRingsNs528PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs170MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs1244PolynomialRingsEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1176

open Arithmetic2.MilnorWood.PolynomialRingsNs482 Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2

variable {D : Type} [CommRing D] [IsDomain D]

theorem coeff_eq_zero_lem_206 (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩}
    (hP : IsCoeffExistsPred28 δ G X) {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) :
    ∀ y ∈ lin_indep_eq_lem X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, h_step_hyp_61424, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : LinearRecurrenceNs X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', h_lt_hyp_1960, e2⟩⟩ :=
    (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs528.polynomial_rings_iff_of_coeff_lem c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨IsPolyCoeffNatDegLePred6, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) IsPolyCoeffNatDegLePred6
  have hyR : y ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
    refine ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs170.polynomial_rings_prop_of_coeff_lem_6 h_step_hyp_61424 hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, h_step_hyp_17966⟩ := hyR
  have h_step_hyp_10820 : aeval X K = y := h_step_hyp_17966
  have h_le_hyp_8098 := polynomial_rings_le_of_poly_lem (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, h_step_hyp_31412, h_step_hyp_32⟩ := ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hG h1 h_le_hyp_8098
  obtain ⟨Q', H0, h_ne_zero_hyp_280, h_step_hyp_50996, h_mem_hyp_4022⟩ := ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) h_step_hyp_32
    rw [artin_galois_eq_of_mvpoly_poly_lem_270 hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, h_step_hyp_10820]
  have h_mem_hyp_4162 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) h_mem_hyp_4022
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set CoreArithmeticNs646 := K.totalDegree
  set F : PolynomialRingsNs232 D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ CoreArithmeticNs646 * H0 with h_step_hyp_33128
  have h_eq_hyp_198 : F.IsHomogeneous (N + CoreArithmeticNs646) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 CoreArithmeticNs646).mul h_ne_zero_hyp_280
  have h_diff_hyp_104 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_step_hyp_31412
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_step_hyp_50996
  have hF0 : aeval X F = 0 := by
    rw [h_step_hyp_33128, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, h_mem_hyp_4162, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have h_step_hyp_10432 := ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1244.polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hK ⟨hG, hS, h1, h_step_hyp_61424, hX1, ρ, hρ⟩ h_eq_hyp_198 h_diff_hyp_104 hF0
  have h_zmod_eq_hyp_14 : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ CoreArithmeticNs646 * H0 := sub_eq_zero.mp h_step_hyp_10432
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 CoreArithmeticNs646 := by
    intro m hm
    have coeff_ne_zero_of_val_lem : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [h_zmod_eq_hyp_14, X_pow_eq_monomial, coeff_monomial_mul'] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with hle
    · have hdm : m 0 + m 1 + m 2 = CoreArithmeticNs646 := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have h_val_hyp_138 := Finsupp.le_def.mp hle 1
      simp at h_val_hyp_138
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl coeff_ne_zero_of_val_lem
  have h_step_hyp_17790 : K0 = monomial (Finsupp.single 1 CoreArithmeticNs646) (K0.coeff (Finsupp.single 1 CoreArithmeticNs646)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra coeff_ne_zero_of_val_lem
      exact h (hsupp m (mem_support_iff.mpr coeff_ne_zero_of_val_lem)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 CoreArithmeticNs646)) := by
    rw [← vK]
    conv_lhs => rw [h_step_hyp_17790]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 CoreArithmeticNs646) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1176
