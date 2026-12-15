import Proofs.PolynomialRings.DMvpolyPoly640
import Proofs.MatrixLinear.DMatrixCoeffEq

namespace Arithmetic2.D
open Polynomial

private theorem nat_deg_eq_lem_88 : mvpolyPolyDef_640.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem mvpoly_poly_deriv_eq_lem_202 : mvpolyPolyDef_640.natDegree = 2 := natDegree_X_pow_sub_C

private theorem mvpoly_poly_deriv_eq_lem_28 {K : Type} [Field K] (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) :
    (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold val_iff_lem_160
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem mvpoly_poly_coeff_eq_zero_lem_12 (n : ℕ) : mvpolyPolyDef_640.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [mvpolyPolyDef_640, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem mvpoly_poly_coeff_lt_lem_10 : mvpolyPolyDerivDef_68 mvpolyPolyDef_640 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : ArtinGaloisNs1316 ℚ) := by
  ext n : 1
  simp only [mvpolyPolyDerivDef_68, map_one, one_mul, map_zero, zero_mul, add_zero, mvpoly_poly_deriv_eq_lem_28, coeff_C, mvpoly_poly_coeff_eq_zero_lem_12]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem mvpoly_poly_deriv_eq_lem_92 (c : ArtinGaloisNs1316 ℚ) : tensor_liouville_le_lem_2 mvpolyPolyDef_640 (C c) = c ^ 2 := by
  unfold tensor_liouville_le_lem_2
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' nat_deg_eq_lem_88).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, mvpoly_poly_deriv_eq_lem_202]

private theorem mvpoly_poly_deriv_eq_lem_286 :
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 mvpolyPolyDef_640 (derivative mvpolyPolyDef_640)) = 4 := by
  unfold tensor_liouville_le_lem_2
  rw [matrix_linear_eq_lem_9520 (MvPolynomial.eval ![(0 : ℚ), 1]) nat_deg_eq_lem_88]
  have mvpoly_poly_coeff_eq_lem_106 : mvpolyPolyDef_640.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [mvpolyPolyDef_640]
  have h_mvpoly_poly_eq_hyp_12 : (derivative mvpolyPolyDef_640).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, mvpoly_poly_coeff_eq_lem_106]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [mvpoly_poly_coeff_eq_lem_106, h_mvpoly_poly_eq_hyp_12]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    witt_subspace_prop_of_mvpoly_poly_lem_138, hfin]
  norm_num

theorem mvpoly_poly_eq_lem_474 : IsPolynomialRingsEqPred840 := by
  refine ⟨by norm_num, le_rfl, ⟨nat_deg_eq_lem_88, mvpoly_poly_deriv_eq_lem_202, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [mvpoly_poly_coeff_eq_zero_lem_12]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set AlgebraicNumbers := AlgebraicClosure ℚ
    have hG : mvpolyPolyDef_640.map (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbers)) := by
      simp [mvpolyPolyDef_640]
    rw [hG]
    have h_step_hyp_18768 : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbers))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (h_step_hyp_18768.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbers) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) AlgebraicNumbers →+* AlgebraicNumbers[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → AlgebraicNumbers[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have h_step_hyp_61424 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [h_step_hyp_61424, hX1, one_pow] at hψ
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : Squarefree (X ^ 6 - C (1 : AlgebraicNumbers)) :=
      (separable_X_pow_sub_C (1 : AlgebraicNumbers) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := polynomial_rings_eq_of_mvpoly_poly_lem_1140 _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have IsPolyCoeffNatDegLePred6 := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : AlgebraicNumbers[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at IsPolyCoeffNatDegLePred6
    exact absurd IsPolyCoeffNatDegLePred6 (by norm_num)
  ·
    intro h hΔ hΦ
    rw [mvpoly_poly_coeff_lt_lem_10, mvpoly_poly_deriv_eq_lem_92] at hΦ
    have h_step_hyp_48670 : h ∣ MvPolynomial.X 0 ^ 10 := by
      have h_eq_hyp_8478 : (-(6 * MvPolynomial.X 0 ^ 5) : ArtinGaloisNs1316 ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [h_eq_hyp_8478] at hΦ
      have h_step_hyp_57598 : IsUnit (MvPolynomial.C (36 : ℚ) : ArtinGaloisNs1316 ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (h_step_hyp_57598.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 h_step_hyp_48670
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 h_step_hyp_48670
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have IsPolyCoeffNatDegLePred6 : h.totalDegree + (u : ArtinGaloisNs1316 ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain infPlaceFinPlaceDiscrDef u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : ArtinGaloisNs1316 ℚ) ∣ tensor_liouville_le_lem_2 mvpolyPolyDef_640 (derivative mvpolyPolyDef_640) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (ArtinGaloisNs1316 ℚ)ˣ) : ArtinGaloisNs1316 ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [mvpoly_poly_deriv_eq_lem_286] at this
      simp at this

end Arithmetic2.D
