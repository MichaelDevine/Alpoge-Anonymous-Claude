import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.SchemesCurves.SchemesCurvesNs744SurjSurjStruct
import Proofs.SchemesCurves.ESchemesCurvesNs410

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open CoreArithmeticNs1734

instance : E.SurjTypeclass := ⟨SchemesCurvesNs744.SurjSurjStruct⟩
theorem linearRecurrenceDef : IsIdealExistsPred70 := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.linearRecurrenceDef c h a m
theorem ex : IsArtinGaloisExistsPred496 := fun _ _ _ _ _ => E.ex
theorem complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4 := fun _ _ _ _ _ _ _ _ _ => E.complexAnalyticDef_134
theorem expDef_4 : SumStruct6 := fun _ _ _ _ => E.expDef_4
def SchemesCurvesNs794.matrix_linear_eventually_lem_124 {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : SchemesCurvesNs794 p W m) (π : U.S →+* V) (c : MatrixLinearNs1720 p V) (h : SchemesCurvesNs418 p π) : SchemesCurvesNs794 p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  measurableDef_2 := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.SchemesCurvesNs856.comp U.measurableDef_2 h
theorem polynomial_rings_eq_lem_5636 : IsAbsSumLePred38 := fun _ _ _ _ U w => ⟨E.prime_exists_lem_22 w U.pad U.measurableDef_2, E.sum_mem_of_ideal_lem_10 w U.measurableDef_2, fun _ => E.IsConvexMeasureExistsPred2 w U.pad U.measurableDef_2,
  fun f d => E.deriv_norm_integral_le_lem_2 w U.pad U.measurableDef_2 f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.core_arithmetic_eq_lem_236 U.pad.1 h; ⟨U.matrix_linear_eventually_lem_124 π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.prime_exists_lem_58 w U.pad U.measurableDef_2⟩

end PureShimura.ArtinGaloisNs1838
