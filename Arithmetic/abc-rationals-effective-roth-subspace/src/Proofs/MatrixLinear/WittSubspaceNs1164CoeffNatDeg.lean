import Mathlib

noncomputable section

namespace ExplicitBounds.WittSubspaceNs1164

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem coeff_prop_of_nat_deg_sum_lem_12 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S)
    (d : ℕ) (r : R[X]) (h : r.natDegree < d) :
    aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 {d : ℕ} {θ : F}
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (r : ℚ[X]) (h : r.natDegree < d)
    (h0 : aeval θ r = 0) : r = 0 := by
  rw [coeff_prop_of_nat_deg_sum_lem_12 θ d r h] at h0
  ext i
  rw [coeff_zero]
  by_cases hi : i < d
  · exact Fintype.linearIndependent_iff.1 hind _ h0 ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem coeff_nat_deg_ne_lem {f : ℤ[X]} (h : 0 < f.natDegree) : f ≠ 1 := by
  rintro rfl
  simp at h

private theorem coeff_eq_of_nat_deg_lem {d : ℕ} {θ : F} (b : Module.Basis (Fin d) ℚ F)
    (hb : ∀ a, b a = θ ^ (a : ℕ)) (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) :
    b.repr (aeval θ r) i = r.coeff i := by
  rw [coeff_prop_of_nat_deg_sum_lem_12 θ d r h]
  simp_rw [← hb, ← Int.cast_smul_eq_zsmul ℚ, b.repr_sum_self]

omit [NumberField F] in
theorem mvpoly_poly_exists_lem_72 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p :=
  (aeval_algebraMap_apply F θ p).symm

theorem lin_indep_eq_lem_8 (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
  simpa [Function.comp_def] using hind.map' (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap
    (LinearMap.ker_eq_bot.2 RingOfIntegers.coe_injective)

theorem artin_galois_eq_lem_5032 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := .of_finite ℚ θ
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rwa [aeval_map_algebraMap])
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (h_step_hyp_18768.map _) hdvd ?_).symm
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), IsPolyCoeffNatDegLePred6]
  by_contra! hlt
  exact minpoly.ne_zero hint (polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hind _ hlt (minpoly.aeval ℚ θ))

def finrankLinIndepDef (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, core_arithmetic_prop_of_abs_lem_6⟩⟩
    basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem matrix_linear_eq_of_finrank_lin_indep_lem_4 (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (a : Fin d) :
    (WittSubspaceNs1164.finrankLinIndepDef d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis a = θ ^ (a : ℕ) :=
  (WittSubspaceNs1164.finrankLinIndepDef d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis_eq_pow a

theorem discr_deriv_eq_of_finrank_lin_indep_lem (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (WittSubspaceNs1164.finrankLinIndepDef d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  have hgen : (WittSubspaceNs1164.finrankLinIndepDef d θ hind hd core_arithmetic_prop_of_abs_lem_6).gen = θ := rfl
  rw [Algebra.discr_powerBasis_eq_norm, hd, hgen,
    WittSubspaceNs1164.artin_galois_eq_lem_5032 d θ hind f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hf,
    derivative_map, aeval_map_algebraMap]

theorem matrix_linear_prop_of_discr_finrank_lem_2 (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic)
    (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) (Δ : ℤ)
    (hΔ : (Δ : ℚ) = Algebra.discr ℚ (WittSubspaceNs1164.finrankLinIndepDef d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6).basis)
    (x : 𝓞 F) :
    ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
    (B := WittSubspaceNs1164.finrankLinIndepDef d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6) (RingOfIntegers.isIntegral_coe θ)
    (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  replace hp : aeval (θ : F) p =
      Algebra.discr ℚ (WittSubspaceNs1164.finrankLinIndepDef d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6).basis • (x : F) := hp
  have hlt : (p %ₘ f).natDegree < d :=
    (natDegree_modByMonic_lt p h_step_hyp_18768 (coeff_nat_deg_ne_lem (by omega))).trans_eq IsPolyCoeffNatDegLePred6
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← coeff_prop_of_nat_deg_sum_lem_12 θ d _ hlt, aeval_modByMonic_eq_self_of_root hf]
  apply RingOfIntegers.ext
  rw [WittSubspaceNs1164.mvpoly_poly_exists_lem_72, hp, ← hΔ, Algebra.smul_def, map_intCast]
  simp

private def IsFinrankLinIndepMatrixExistsPred2 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem deriv_eq_of_finrank_lin_indep_lem (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℚ F, ∀ a, b a = θ ^ (a : ℕ) :=
    ⟨_, WittSubspaceNs1164.matrix_linear_eq_of_finrank_lin_indep_lem_4 d θ hind hd core_arithmetic_prop_of_abs_lem_6⟩
  set M := IsFinrankLinIndepMatrixExistsPred2 d f
  have hf1 := coeff_nat_deg_ne_lem (f := f) (by omega)
  have hM : Algebra.leftMulMatrix b (aeval θ (derivative f)) = M.map (algebraMap ℤ ℚ) := by
    ext i j
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) =
        aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_modByMonic_eq_self_of_root hf, map_mul, map_pow, aeval_X]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, e,
      coeff_eq_of_nat_deg_lem b hb _ ((natDegree_modByMonic_lt _ h_step_hyp_18768 hf1).trans_eq IsPolyCoeffNatDegLePred6)]
    rfl
  have hP : aeval (aeval θ (derivative f)) M.charpoly = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    apply Algebra.leftMulMatrix_injective b
    rw [← aeval_algHom_apply, map_zero, hM, ← Matrix.charpoly_map, Matrix.aeval_self_charpoly]
  obtain ⟨g, hg⟩ : f ∣ derivative f * (divX M.charpoly).comp (derivative f) +
      C (M.charpoly.coeff 0) := by
    rw [← modByMonic_eq_zero_iff_dvd h_step_hyp_18768]
    refine (Polynomial.map_eq_zero_iff (RingHom.injective_int (algebraMap ℤ ℚ))).1
      (polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hind _ ?_ ?_)
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      exact (natDegree_modByMonic_lt _ h_step_hyp_18768 hf1).trans_eq IsPolyCoeffNatDegLePred6
    · rw [aeval_map_algebraMap, aeval_modByMonic_eq_self_of_root hf, ← hP]
      conv_rhs => rw [← X_mul_divX_add M.charpoly]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
  refine ⟨M.det, ?_, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX M.charpoly).comp (derivative f)), ?_⟩
  · rw [Algebra.norm_eq_matrix_det b, hM]
    exact RingHom.map_det (algebraMap ℤ ℚ) M
  · rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, C_mul]
    linear_combination (-C ((-1 : ℤ) ^ d)) * hg

end ExplicitBounds.WittSubspaceNs1164

end
