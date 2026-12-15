import Proofs.ArtinGalois.LLogHeightFinrank
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPosition

namespace ProjectiveVarieties.L

theorem polynomial_rings_prop_lem_54 : PolynomialRingsStruct340 → IsIdealFinrankEqPred → IsIdealFinrankExpExistsPred → F.PolynomialRingsNs1922 → G.IsPolynomialRingsEqPred1116 → G.IsPolynomialRingsEqPred1490 → G.IsIdealEqPred8 → G.WittSubspaceNs224 →
    GeneralCase.General := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, matrix_linear_le_lem_368⟩ sum_le_lem_288 am mvpoly_poly_ideal_mem_lem_34 ge core_arithmetic_ne_zero_lem_632
  refine ⟨fun σ => f σ + g σ, ((o.val_fld_2690 _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces.EffectiveCase.cond_2 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * SmoothHypersurfaces.EffectiveCase.cond_2 S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * SmoothHypersurfaces.EffectiveCase.cond_2 S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have tac_step_4 : ∀ I : Ideal (CombinatoricsGraphNs8 N K), FieldCase.IsGeneral n d I → FieldCase.GoodOutside n S I → BirationalCase.ArtinGaloisNs20 n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, sum_le_lem_288 N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := matrix_linear_le_lem_368 _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.ideal_prop_lem_46 am mvpoly_poly_ideal_mem_lem_34 ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := core_arithmetic_ne_zero_lem_632 N K {I | GeneralTypeCase.IsRigid n d I ∧ FieldCase.GoodOutside n S I} T fun I k => h I (tac_step_4 I (gen I k.1) k.2)
  refine ⟨fun I i k => PolynomialRingsNs38.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (tac_step_4 I i k)), ⟨T, c', fun I i k => h I (tac_step_4 I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end ProjectiveVarieties.L
