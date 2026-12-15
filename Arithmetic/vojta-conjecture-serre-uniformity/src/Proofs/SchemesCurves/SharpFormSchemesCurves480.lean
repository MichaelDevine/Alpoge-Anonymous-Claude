import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

noncomputable section
namespace Arithmetic2.V.SharpForm
open AlgebraicGeometry Arithmetic2.CompleteVarieties Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs394
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F] [Algebra k F]

def schemesCurvesDef_480 (P : V.CoreArithmeticNs62 F) : localRing P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (inj_eq_lem_484 P.pt))).symm.toRingHom

theorem schemes_curves_eq_lem_2250 (P : V.CoreArithmeticNs62 F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ localRing P.pt) : schemesCurvesDef_480 P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (inj_eq_lem_484 P.pt) a]

def schemesCurvesDef_636 (P : V.CoreArithmeticNs62 F) : Arithmetic2.V.CoreArithmeticNs62 V.K F := ⟨localRing P.pt, schemesCurvesDef_480 P⟩

theorem schemes_curves_eq_lem_2734 (P : V.CoreArithmeticNs62 F) : (schemesCurvesDef_636 P).val = P.value_2 := by
  funext y
  rw [Arithmetic2.V.CoreArithmeticNs62.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [SchemesCurvesPointsNs.CoreArithmeticNs62.artin_galois_eq_lem_1346]
    exact schemes_curves_eq_lem_2250 P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem schemes_curves_eq_lem_3882 (P : V.CoreArithmeticNs62 F) : MatrixLinearNs768.MatrixLinearNs82 (schemesCurvesDef_636 P) := by
  intro f _ hf
  rw [schemes_curves_eq_lem_2734] at hf
  exact (P.schemes_curves_iff_lem_154.1 hf).2.2

theorem schemes_curves_eq_lem_280 (x : V.X) : Subfield.closure (localRing x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end SchemesCurvesNs394

theorem schemes_curves_eq_lem_1550 : SchemesCurvesNs394 := by
  intro k _ _ V F _ _ P
  exact ⟨SchemesCurvesNs394.schemesCurvesDef_636 P, SchemesCurvesNs394.schemes_curves_eq_lem_2734 P, fun _ => Iff.rfl,
    SchemesCurvesNs394.schemes_curves_eq_lem_3882 P, SchemesCurvesNs394.schemes_curves_eq_lem_280 P.pt⟩

end Arithmetic2.V.SharpForm
