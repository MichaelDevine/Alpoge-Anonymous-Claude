import Proofs.PolynomialRings.ArtinGaloisNs78PolynomialRingsNs96
import Proofs.CoreArithmetic.ConvexMeasureNs386Surj24
import Proofs.ComplexAnalytic.ArtinGaloisNs78CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex MvPolynomial PureShimura MixedShimura MixedShimura.ConvexMeasureNs386 CoreArithmeticNs3622
open OptimalSubvarieties (co)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)

theorem sum_exists_lem_6 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (cut : PolynomialRingsNs1500) : IsPolyCoeffNatDegNeZeroPred8 := by
  classical
  intro g r M B κ _ θ c h_step_hyp_5426 h_step_hyp_7054 𝒯 l x Δ k u M0 LinearRecurrenceNs110 tac_step_4 b mvpolyPolyDef_182 norm_sum_eq_lem_28 schemesCurvesDef_666 fb linear_recurrence_eq_lem_476 matrix_linear_eq_lem_6810 hb p m u0
  obtain ⟨G, Φ, π, artinGaloisDef_1108⟩ := polynomial_rings_eq_lem_2166 a y d t lc (surjDef_24 a).core_arithmetic_eq_lem_9840 M0 LinearRecurrenceNs110 norm_sum_eq_lem_28
  obtain ⟨c₀, 𝒰, c0, core_arithmetic_eq_lem_16174, un⟩ := deriv_norm_eventually_lem a y (surjDef_24 a) M0 tac_step_4 b mvpolyPolyDef_182 (artinGaloisDef_1108.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π artinGaloisDef_1108 schemesCurvesDef_666
  have h_analytic_hyp_36 : ∀ c, AnalyticOnNhd ℂ (fun v => artin_galois_exists_lem_240 (co M) θ (Φ v) c) G.X := fun k v m => ((o.matrix_linear_eq_lem_6810 v m).1 k.1).mul ((o.matrix_linear_eq_lem_6810 v m).2 k.2)
  have n0 := mvpolyPolyDef_182.ne p (artinGaloisDef_1108.im.2 m)
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.complex_analytic_exists_of_deriv_inj_lem, o.conn⟩
  clear o un norm_sum_eq_lem_28
  generalize artin_galois_exists_lem_240 (co M) θ = Θ at *
  generalize submoduleAbsDef l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => artinGaloisDef_1108.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → CoreArithmeticNs2000 W Θ k u → ConvexMeasureSitesNs2 W Θ (∏ c ∈ 𝒰, X c) k u := fun k u matrix_linear_eq_lem_6810 hb =>
    ⟨hb, matrixLinearDef_440 (core_arithmetic_eq_lem_7616 a) artinGaloisDef_1108 c0 m core_arithmetic_eq_lem_16174 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 h_analytic_hyp_36 matrix_linear_eq_lem_6810 hb.1 hb.2 polynomial_rings_exists_lem_102⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using core_arithmetic_eq_lem_16174.2) n0 linear_recurrence_eq_lem_476 (fun c => key 1 _ (h_analytic_hyp_36 c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (matrix_linear_eq_lem_6810 _ Φ v (artinGaloisDef_1108.matrix_linear_eq_lem_6810 v m).1
      ((G.op.eventually_mem m).mono i)).add (OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 (analyticAt_pi_iff.2 fun c => h_analytic_hyp_36 c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, submodule_eq_lem_242 h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (supp_coeff_le_of_mvpoly_poly_lem_38 h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end MixedShimuraBounds.ArtinGaloisNs78
