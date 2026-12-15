module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville.ConvexMeasureNs2026 Polynomial

theorem coeff_sum_mem_of_deg_lem_2 (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem coeff_eq_of_deg_sum_lem (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [coeff_sum_mem_of_deg_lem_2 p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem coeff_eq_of_deg_sum_lem_4 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [coeff_sum_mem_of_deg_lem_2 p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem coeff_eq_of_deg_sum_lem_8 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [coeff_sum_mem_of_deg_lem_2 p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem deg_nat_deg_eq_lem (v : ℤ) (P J : ℕ) : (prodZmodDef_2 v P J).Monic ∧ (prodZmodDef_2 v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold prodZmodDef_2
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem deg_nat_deg_eq_lem_22 (v : ℤ) (P J : ℕ) : (prodZmodDef_2 v P J).degree = J := by
  rw [degree_eq_natDegree (deg_nat_deg_eq_lem v P J).1.ne_zero, (deg_nat_deg_eq_lem v P J).2]

theorem core_arithmetic_eq_zero_lem_732 (v : ℤ) (P J k : ℕ) :
    matrixDef_240 J (k + J) * matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J) +
        matrixCoeffDef_6 (prodZmodDef_2 v P J) k (k + J) * matrixCoeffDef_20 (prodZmodDef_2 v P J) k (k + J) = 1 ∧
      matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J) * matrixDef_240 J (k + J) = 1 ∧
      matrixCoeffDef_20 (prodZmodDef_2 v P J) k (k + J) * matrixCoeffDef_6 (prodZmodDef_2 v P J) k (k + J) = 1 ∧
      matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J) * matrixCoeffDef_6 (prodZmodDef_2 v P J) k (k + J) = 0 := by
  set b := prodZmodDef_2 v P J with h_step_hyp_54758
  have hb : b.Monic := (deg_nat_deg_eq_lem v P J).1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b.degree = J := deg_nat_deg_eq_lem_22 v P J
  have artin_galois_exists_lem_376 : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, supp_coeff_le_of_mvpoly_poly_lem_80]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have absDef_164 : (X ^ (i : ℕ) %ₘ b).degree < J := supp_coeff_le_of_mvpoly_poly_lem_80 ▸ degree_modByMonic_lt _ hb
    have h_step_hyp_37404 : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases h_step_hyp_1844 : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, supp_coeff_le_of_mvpoly_poly_lem_80]; exact_mod_cast h_step_hyp_1844), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (deg_nat_deg_eq_lem v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, matrixDef_240 J (k + J) r s * matrixCoeffDef_14 b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [matrixDef_240, matrixCoeffDef_14, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have coeff_ne_zero_of_val_lem : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [coeff_ne_zero_of_val_lem]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le absDef_164 (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have coeff_ne_zero_of_val_lem : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [coeff_ne_zero_of_val_lem]
    have h2 : ∑ s : Fin k, matrixCoeffDef_6 b k (k + J) r s * matrixCoeffDef_20 b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      coeff_eq_of_deg_sum_lem b _ k r h_step_hyp_37404
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := coeff_eq_of_deg_sum_lem_4 b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), matrixCoeffDef_14 b J (k + J) r s * matrixDef_240 J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [matrixCoeffDef_14, matrixDef_240, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, supp_coeff_le_of_mvpoly_poly_lem_80]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [artin_galois_exists_lem_376, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), matrixCoeffDef_20 b k (k + J) r s * matrixCoeffDef_6 b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_eq_of_deg_sum_lem_8 b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [artin_galois_exists_lem_376, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), matrixCoeffDef_14 b J (k + J) r s * matrixCoeffDef_6 b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_eq_of_deg_sum_lem_4 b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

theorem core_arithmetic_eq_lem_21852 (v : ℤ) (P J k : ℕ) :
    matrixDef_898 v P J (k + J) = matrixDef_898 v P J J * matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J) := by
  set b := prodZmodDef_2 v P J with h_step_hyp_54758
  have hb : b.Monic := (deg_nat_deg_eq_lem v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : b.eval u = 0 := by
    rw [h_step_hyp_54758, prodZmodDef_2, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, witt_subspace_prop_of_mvpoly_poly_lem_138, zero_mul, add_zero, eval_pow, eval_X] at h
  have matrix_eq_zero_lem_168 : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (deg_nat_deg_eq_lem v P J).2
    rw [← h_step_hyp_54758, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(deg_nat_deg_eq_lem v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [matrixDef_898, matrixCoeffDef_14, ← hu]
  ring

end AnalyticZeroFree.Field.CoreArithmeticNs2854
