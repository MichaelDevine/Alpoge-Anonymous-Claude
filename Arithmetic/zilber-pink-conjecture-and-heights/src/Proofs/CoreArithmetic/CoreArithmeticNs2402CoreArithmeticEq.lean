import Proofs.MatrixLinear.CoreArithmeticNs2402IdealCoeffSum
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdeal
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmetic2686
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p m : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A R : Type} [CommRing A] [CommRing R] {a : CoreArithmeticNs812 n m R}
theorem core_arithmetic_eq_lem_19418 (ty : IsIdealExistsPred38) (fb : IsIdealExistsPred2) (artinGaloisDef_1108 : IsIdealExistsPred10) : CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ H μ Λ _ => CoreArithmeticNs1810 p H μ Λ := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2020.up (
  core_arithmetic_prop_lem_2686 ty (core_arithmetic_prop_lem_2686 fb (core_arithmetic_prop_lem_2686 artinGaloisDef_1108 (core_arithmetic_prop_of_ideal_prime_lem_4 fun _ _ _ _ _ _ _ hp o E artinGaloisDef_1108 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (artinGaloisDef_1108 m R a k A I π x h).1⟩⟩))))
namespace CoreArithmeticNs1810
variable (W : CoreArithmeticNs1810 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ)
include W
include o
end CoreArithmeticNs1810
theorem core_arithmetic_eq_lem_7670 (ty : IsIdealExistsPred38) (fb : IsIdealExistsPred2) (artinGaloisDef_1108 : IsIdealExistsPred10) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsIdealExistsPred24 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs494.up ( core_arithmetic_prop_lem_2686 (core_arithmetic_eq_lem_19418 ty fb artinGaloisDef_1108) (core_arithmetic_prop_of_ideal_prime_lem_4 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn linear_recurrence_eq_lem_486 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (prime_eventually_lem_4 wn _) linear_recurrence_eq_lem_486 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.core_arithmetic_eq_lem_1748 o mvpolyPolyIdealDef_138 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨matrix_linear_prop_lem_1016 ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ constantCoeff (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp w).symm, IsWittSubspaceLtPred50⟩)
  exact u' y ⟨⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, this⟩))
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
