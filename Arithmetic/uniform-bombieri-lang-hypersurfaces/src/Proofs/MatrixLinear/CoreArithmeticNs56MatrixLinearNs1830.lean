import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

theorem MatrixLinearNs1830 : IsArtinGaloisEqPred162 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_806 _ abelian_heights_ne_zero_lem_372 val_fld_2430 n X _ U β hU hβ h ε hε
  have hα : U.ConvexMeasureAlgebraNs U.α :=
    Submodule.subset_span (witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_le_hyp_1738 : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.ConvexMeasureAlgebraNs ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.convex_measure_eq_lem_7024 ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have nat_deg_eq_of_mvpoly_poly_lem_12 := (val_fld_806 n X U _ hU h_eq_hyp_1204).2.1 (ε / 2) h_le_hyp_1738
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, nat_deg_eq_of_mvpoly_poly_lem_12]
      exact mul_pos (pow_pos h_le_hyp_1738 _) ht
    · have h_step_hyp_7254 := abelian_heights_ne_zero_lem_372 n X U hU
      have hle := (val_fld_2430 n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(val_fld_806 n X U U.α hU hα).2.1 (ε / 2) h_le_hyp_1738, h_step_hyp_7254.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos h_le_hyp_1738 _) (Nat.cast_pos.mpr h_step_hyp_7254.1)) hle
  have h_eq_hyp_3604 := (val_fld_806 n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) h_le_hyp_1738
  convert h_eq_hyp_3604 using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Arithmetic2.MilnorWood.CoreArithmeticNs56
