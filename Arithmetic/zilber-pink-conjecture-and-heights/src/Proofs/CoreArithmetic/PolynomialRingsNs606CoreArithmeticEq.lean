import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.LinearRecurrence.PolynomialRingsNs606LinearRecurrenceExists

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs606
variable (S : WittSubspaceNs1120)
def IsCoreArithmeticEqPred2714 : Prop := Ext S → IsLinearRecurrenceLePred2 → IsPolynomialRingsEqPred1598 → IsPrimeExistsPred16 → IsPrimeNePred6 S → IsPrimeMemPred6 S
theorem core_arithmetic_prop_lem_986 (x : Ext S) (ty : IsLinearRecurrenceLePred2) (mvpolyPolyDef_720 : IsAbsExistsPred96 S) (is : CardStruct2 S) (rk : IsPrimeMemPred6 S) (co : IsPolynomialRingsLePred174) (en : IsCoprimeAbsExistsPred6 S) (pa : IsLinearRecurrenceEqPred88 S) (re : IsLinearRecurrenceEqPred16 S)
    (a : ArtinGaloisNs896.IsArtinGaloisEqPred120 S) (b : ArtinGaloisNs896.IsArtinGaloisEqPred482 S) (c : ArtinGaloisNs896.IsPolynomialRingsEqPred156 S) (d : ArtinGaloisNs896.IsConvexMeasureEqPred46 S) (e : ArtinGaloisNs896.IsArtinGaloisEqPred2160 S) (f : ArtinGaloisNs896.IsArtinGaloisEqPred18 S) (g : ArtinGaloisNs896.IsArtinGaloisEqPred2042 S)
    (h : ArtinGaloisNs896.IsMatrixLinearEqPred698 S) (i : ArtinGaloisNs896.IsLinearRecurrenceEqPred98 S) : E.artinGaloisDef_1054 S :=
  have j := ArtinGaloisNs896.core_arithmetic_eq_lem_224 S a b c d e f g h i x rk ty
  re x ty mvpolyPolyDef_720 j.1 (pa is j.2 co en)
end PureShimura.PolynomialRingsNs606
