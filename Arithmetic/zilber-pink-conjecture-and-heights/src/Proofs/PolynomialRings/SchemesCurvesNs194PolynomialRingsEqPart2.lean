import Proofs.PolynomialRings.SchemesCurvesNs194PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
open CoreArithmeticNs1734
theorem polynomial_rings_eq_lem_252 (el : IsIdealExistsPred70) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (w : IsNcardAbsExistsPred22) : IsCoreArithmeticExistsPred124 := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = polynomial_rings_eq_lem_4420 p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have coreArithmeticDef_2818 : SchemesCurvesNs418 p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.measurableDef_2
  obtain ⟨f, F, f1, f2, linear_recurrence_eq_lem_228⟩ := schemes_curves_prop_of_mvpoly_poly_lem_26 IsLocalRing.residue_surjective k pa.2 (mvpolyPolyIdealDef_138 p 1 e.W _ hp pa l).2.2.1.2 U.measurableDef_2 coreArithmeticDef_2818 (mvpoly_poly_le_of_submodule_lem el hp U.pad U.measurableDef_2)
    (mvpoly_poly_le_of_submodule_lem el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.core_arithmetic_dvd_lem_44.1.2 r.core_arithmetic_dvd_lem_44.2.2.1 r.ι r.core_arithmetic_dvd_lem_44.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, linear_recurrence_eq_lem_228⟩⟩
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
