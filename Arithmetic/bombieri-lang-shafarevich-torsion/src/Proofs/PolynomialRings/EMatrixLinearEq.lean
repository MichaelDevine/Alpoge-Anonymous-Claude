import Proofs.PolynomialRings.EMatrixLinearNs466

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial SmoothHypersurfaces.EffectiveForm
open Filter hiding map

theorem PolynomialRingsNs556.matrix_linear_eq_zero_of_det_lem (coreArithmeticDef_2492 : IsCoeffEqPred10) {s N : ℕ} {F : PolynomialRingsNs1434 s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, derivSumMatrixDef Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((matrixSumMatrixDef_20 g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ {F : PolynomialRingsNs1434 s N ℂ}, (∀ α, D (F.coeff α) = 0) → mvpolyPolySuppDef_76 D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((coreArithmeticDef_2492 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := mvpoly_poly_tot_deg_le_lem_236 a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, matrixSumMatrixDef_20 w (0 : PolynomialRingsNs1434 s N ℂ) = 0 := fun w => map_zero _
  rw [((coreArithmeticDef_2492 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, mvpoly_poly_tot_deg_le_lem_236 a1, z, zero_add, (coreArithmeticDef_2492 s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (matrixSumMatrixDef_20 (g⁻¹).val) h2
  rw [(coreArithmeticDef_2492 s N ℂ _).2.1, Units.mul_inv, (coreArithmeticDef_2492 s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem polynomial_rings_eventually_lem_60 : CoreArithmeticNs14 → PolynomialRingsStruct458 → CompleteVarieties IsDetCoeffNeZeroPred := fun o e D => by
  suffices h : ∀ᶠ k in atTop, IsDetCoeffNeZeroPred D k 0 from h.exists.imp fun _ a _ => a
  simp only [IsDetCoeffNeZeroPred, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.val_fld_4424 ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ artinGaloisDef_934 D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (PolynomialRingsNs556.matrix_linear_eq_zero_of_det_lem o.matrixSumMatrixDef_20 (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end ProjectiveVarieties.E
