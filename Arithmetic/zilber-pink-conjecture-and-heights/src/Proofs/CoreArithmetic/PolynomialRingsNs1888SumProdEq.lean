import Proofs.MatrixLinear.UIdealIdeal
import Proofs.PolynomialRings.PolynomialRingsNs1888PolynomialRingsNs1076

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.PolynomialRingsNs1888
open MatrixLinearNs2372

theorem sum_prod_eq_lem_152 (f : SchemesCurvesNs450) : IsMatrixLinearEqPred454 := fun core_arithmetic_eq_lem_17920 g j M W K l1 sqrtNormIntegralDef _ _ hW => by
  have m1 := f.val_fld_3482 g M _ l1.1
  have log_sum_prod_exists_lem := f.val_fld_3482 _ M _ sqrtNormIntegralDef.1
  have n1 := (f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ m1).1).2.2.2.2
  have polynomial_rings_not_lem_24 := (f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ log_sum_prod_exists_lem).1).2.2.2
  have H : PolynomialRingsNs2228 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (absDef_314 (j * g)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (F.Subvariety (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)))
      (F.dim (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M))) (F.Subvariety (absDef_314 (j * g)) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)))
      (F.dim (absDef_314 (j * g)) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M))) matrixLinearDef_486 fun c i => c ∘ Sum.map (idealIdealDef i) (idealIdealDef i) := by
    refine ⟨fun W K a b => ((f.val_fld_3504 _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.val_fld_1576 _ _ _ _ _ log_sum_prod_exists_lem).1, fun W W' a => (polynomial_rings_not_lem_24.2 W a).2 W',
      fun τ h => ⟨((core_arithmetic_eq_lem_17920 g j).1 τ h).1, ((core_arithmetic_eq_lem_17920 g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, idealIdealDef,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.ideal_exists_of_prime_lem hW K
  exact ⟨p, h1, h2, h4.trans (polynomial_rings_not_lem_24.1 _ _ h3)⟩

end CoreArithmeticNs1418.U.PolynomialRingsNs1888
