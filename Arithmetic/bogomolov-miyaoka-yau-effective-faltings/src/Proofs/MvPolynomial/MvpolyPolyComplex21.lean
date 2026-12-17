import Proofs.MvPolynomial.MvpolyPolyLaurent5

noncomputable section

open Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165

private def mvpolyOptionSumDef_3 (k : ℕ) : (MvPolynomial (Option (AuxStruct7 k)) ℤ)[X] :=
  X ^ k - C (MvPolynomial.X none ^ (k + 1)) +
    ∑ p : AuxStruct7 k, C (MvPolynomial.X (some p) * MvPolynomial.X none ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem mvpoly_option_eq_of_complex_lem {k d : ℕ} (u : AuxNs1909 k d) (T : ℂ) :
    (mvpolyOptionSumDef_3 k).map
      (MvPolynomial.aeval (R := ℤ) (fun o : Option (AuxStruct7 k) => o.elim T u.1)).toRingHom = u.F T := by
  simp [mvpolyOptionSumDef_3, AuxNs1909.F, Polynomial.map_sum]

private theorem poly_eq_of_complex_lem_4 {k d : ℕ} (hk : 0 < k) (u : AuxNs1909 k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) +
      ∑ p : AuxStruct7 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [AuxNs1909.F]; ring
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left hq, by rw [natDegree_add_eq_left_of_degree_lt hq, natDegree_X_pow]⟩

private theorem poly_iff_of_complex_lem_2 {f : ℂ[X]} {k : ℕ} (hf : f.Monic)
    (hk : f.natDegree = k) : resultant f (derivative f) k (k - 1) ≠ 0 ↔ f.Separable := by
  subst hk
  rw [← natDegree_derivative f, Ne, resultant_eq_zero_iff, separable_def]
  have := hf.ne_zero
  tauto

theorem aux_lem_31864 : mvpolyComplexOptionDef_7 := by
  intro k hk
  refine ⟨resultant (mvpolyOptionSumDef_3 k) (derivative (mvpolyOptionSumDef_3 k)) k (k - 1),
    fun d u T => ?_⟩
  obtain ⟨hm, aux_sym_8921⟩ := poly_eq_of_complex_lem_4 hk u T
  rw [← poly_iff_of_complex_lem_2 hm aux_sym_8921, ← mvpoly_option_eq_of_complex_lem u T, derivative_map,
    resultant_map_map]
  rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
