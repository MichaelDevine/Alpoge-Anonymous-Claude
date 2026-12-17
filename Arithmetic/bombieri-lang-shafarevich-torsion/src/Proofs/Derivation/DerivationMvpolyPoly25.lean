import Proofs.MvPolynomial.MvpolyPoly
import Proofs.Polynomial.PolyMatrixRingHom2

namespace aux_sym_5167.D
open Polynomial

private theorem poly_lem_69 : mvpolyDef_143.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem poly_eq_lem_128 : mvpolyDef_143.natDegree = 2 := natDegree_X_pow_sub_C

private theorem mvpoly_coeff_eq_lem_10 {K : Type} [Field K] (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) :
    (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold aux_sym_3308
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem mvpoly_coeff_eq_zero_lem_3 (n : ℕ) : mvpolyDef_143.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [mvpolyDef_143, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem mvpoly_eq_lem_65 : aux_sym_9992 mvpolyDef_143 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : AuxStruct153 ℚ) := by
  ext n : 1
  simp only [aux_sym_9992, map_one, one_mul, map_zero, zero_mul, add_zero, mvpoly_coeff_eq_lem_10, coeff_C, mvpoly_coeff_eq_zero_lem_3]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem aux_eq_lem_4540 (c : AuxStruct153 ℚ) : aux_sym_81 mvpolyDef_143 (C c) = c ^ 2 := by
  unfold aux_sym_81
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' poly_lem_69).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, poly_eq_lem_128]

private theorem mvpoly_eval_eq_lem_47 :
    MvPolynomial.eval ![0, 1] (aux_sym_81 mvpolyDef_143 (derivative mvpolyDef_143)) = 4 := by
  unfold aux_sym_81
  rw [norm_of_poly_ring_hom_lem_2 (MvPolynomial.eval ![(0 : ℚ), 1]) poly_lem_69]
  have aux_sym_5060 : mvpolyDef_143.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [mvpolyDef_143]
  have h_step_10064 : (derivative mvpolyDef_143).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, aux_sym_5060]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [aux_sym_5060, h_step_10064]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have aux_sym_5102 : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    aux_sym_5102, hfin]
  norm_num

theorem aux_lem_5881 : auxDef_7389 := by
  refine ⟨by norm_num, le_rfl, ⟨poly_lem_69, poly_eq_lem_128, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [mvpoly_coeff_eq_zero_lem_3]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set aux_sym_4014 := AlgebraicClosure ℚ
    have hG : mvpolyDef_143.map (MvPolynomial.map (algebraMap ℚ aux_sym_4014)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) aux_sym_4014)) := by
      simp [mvpolyDef_143]
    rw [hG]
    have h_step_16576 : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) aux_sym_4014))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (h_step_16576.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) aux_sym_4014) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) aux_sym_4014 →+* aux_sym_4014[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → aux_sym_4014[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have h_step_54353 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [h_step_54353, hX1, one_pow] at hψ
    have aux_sym_9274 : Squarefree (X ^ 6 - C (1 : aux_sym_4014)) :=
      (separable_X_pow_sub_C (1 : aux_sym_4014) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := aux_sym_9274 _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have aux_sym_8921 := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : aux_sym_4014[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at aux_sym_8921
    exact absurd aux_sym_8921 (by norm_num)
  ·
    intro h hΔ hΦ
    rw [mvpoly_eq_lem_65, aux_eq_lem_4540] at hΦ
    have h_step_43071 : h ∣ MvPolynomial.X 0 ^ 10 := by
      have h_step_48463 : (-(6 * MvPolynomial.X 0 ^ 5) : AuxStruct153 ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [h_step_48463] at hΦ
      have h_step_50970 : IsUnit (MvPolynomial.C (36 : ℚ) : AuxStruct153 ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (h_step_50970.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 h_step_43071
    have aux_sym_8602 : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 h_step_43071
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have aux_sym_8921 : h.totalDegree + (u : AuxStruct153 ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain aux_sym_8602 u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : AuxStruct153 ℚ) ∣ aux_sym_81 mvpolyDef_143 (derivative mvpolyDef_143) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (AuxStruct153 ℚ)ˣ) : AuxStruct153 ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [mvpoly_eval_eq_lem_47] at this
      simp at this

end aux_sym_5167.D
