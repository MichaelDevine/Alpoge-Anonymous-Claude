import Proofs.ArtinGalois.ArtinGaloisNs2210TensorLiouvilleEq
import Proofs.ArtinGalois.ArtinGaloisNs2210WittSubspaceNs114

set_option autoImplicit false
namespace PureShimuraBounds.K.ArtinGaloisNs2210
open Module IntermediateField

theorem finrank_card_exists_lem_2 (norm_le_lem_130 : IsNormAbsNeZeroPred) {R : ℕ} (matrix_linear_mem_of_mvpoly_poly_lem_134 : 4 ≤ R) : ∃ c, ConvexMeasureSitesNs R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → CoreArithmeticNs1650 k η x → ArtinGaloisNs2632 ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      CoreArithmeticNs1650 k' (c' * (η + 1)) z := by
  obtain ⟨-, d, sum_exists_of_lin_indep_lem, -⟩ := matrix_linear_prop_of_matrix_lem norm_le_lem_130 matrix_linear_mem_of_mvpoly_poly_lem_134 (poly_abs_le_lem_6 R).toFinset fun z => (poly_abs_le_lem_6 R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, ConvexMeasureSitesNs R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, PolynomialRingsNs410 R z → z ∈ K :=
    ⟨_, d, sum_exists_of_lin_indep_lem.to_finiteDimensional, fun z a => subset_adjoin _ _ ((poly_abs_le_lem_6 R).mem_toFinset.2 a)⟩
  have r : ConvexMeasureSitesNs R 0 R := ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, le_rfl⟩
  have t : ConvexMeasureSitesNs R 0 2 := r.convexMeasureDef_16 (by omega)
  have o := r.add (t.convexMeasureDef_16 one_le_two)
  have WittSubspaceWeightNs10 : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.computable_abs_exists_lem.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, val_fld_3528, s, s0, hs⟩ IsMvpolyPolyCoeffNeZeroPred c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp val_fld_3528)
  obtain ⟨k', a, b, g, s', s1, w⟩ := InjMvpolyPolyStruct (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 WittSubspaceWeightNs10) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := IsMvpolyPolyCoeffNeZeroPred (j, ())
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := threeSiteGhzOrWittVar (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (norm_le_lem_130 R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (norm_le_lem_130 R _ ((norm_le_lem_130 R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ WittSubspaceNs114.mono (hs none) le_sup_left le_rfl) fun i => WittSubspaceNs114.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((matrix_linear_ne_zero_lem_334 u).symm.trans (by rw [y, Polynomial.eval_zero])), witt_subspace_eq_lem_336, fun i => (core_arithmetic_exists_lem_182 i).mono le_rfl ?_, (matrix_linear_ne_zero_lem_334 _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((coreArithmeticDef_100 (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) val_fld_3528)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem abs_eq_zero_lem_46 (norm_le_lem_130 : IsNormAbsNeZeroPred) : FinrankCardStruct := fun σ τ _ _ R x z k η matrix_linear_mem_of_mvpoly_poly_lem_134 n n' h r =>
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  (finrank_card_exists_lem_2 norm_le_lem_130 (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end PureShimuraBounds.K.ArtinGaloisNs2210
