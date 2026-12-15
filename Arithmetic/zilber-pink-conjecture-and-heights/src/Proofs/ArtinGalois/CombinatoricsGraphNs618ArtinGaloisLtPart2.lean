module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisDegStruct
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrimePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe1236
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardEqGalois
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1788
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisGaloisPart2
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative

theorem artin_galois_lt_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : IsGaloisGaloisExistsPred L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → IsLogPrimeCardEventuallyPred (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ := by
  have h_step_hyp_52782 : IsLogSqrtExistsPred L := convex_measure_eq_lem_3276 (convex_measure_le_lem_1454 (L := L))
  have h_eq_hyp_6304 : IsLogExpPrimeExistsPred L := convex_measure_eq_lem_5080 h_step_hyp_52782
  have h_step_hyp_41114 : IsExpGaloisExistsPred L := artin_galois_eq_lem_7394 (artin_galois_prop_of_galois_lem L h_eq_hyp_6304)
  have h_step_hyp_53372 : IsLogGaloisExistsPred L := artin_galois_eq_lem_1184 h_eq_hyp_6304 (convex_measure_prop_of_galois_lem L h_step_hyp_52782) h_step_hyp_52782
  intro δ prop_fld_1244 hδ
  exact core_arithmetic_eq_lem_13904 (L := L) hw h_step_hyp_41114 h_step_hyp_53372 (artin_galois_prop_of_galois_lem_22 (L := L) h_step_hyp_41114) (artin_galois_eq_of_galois_lem_2 (L := L) h_step_hyp_41114)
    (PolynomialRingsNs2332.artin_galois_eq_lem_4450 (L := L) h_step_hyp_41114) δ prop_fld_1244 hδ

theorem artin_galois_eq_lem_4694 (h : GaloisDegStruct) : AllNumberFieldsZeroFreeAboveHalf :=
  artin_galois_prop_of_galois_lem_6 fun L _ _ _ δ prop_fld_1244 hδ =>
    convex_measure_prop_lem_1788 (discr_prime_lt_lem L) prop_fld_1244 hδ.le
      (artin_galois_lt_of_galois_lem L (artin_galois_eq_of_galois_lem_36 h L) δ prop_fld_1244 hδ)

end AnalyticZeroFree.Field.Quantitative
