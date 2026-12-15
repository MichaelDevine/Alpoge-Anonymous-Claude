import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

theorem schemes_curves_eq_lem_3820 (_ : SchemesCurvesStruct132) : IsSchemesCurvesExistsPred88 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc Φ d δ S hδ
  obtain ⟨p, hp⟩ := schemes_curves_eq_lem_696 core_arithmetic_eq_lem_13762 Φ.toSchemesCurvesNs914 𝒰 E K e (fun k => (S k).p) he
  obtain ⟨q, hq⟩ := schemes_curves_eq_lem_696 core_arithmetic_eq_lem_13762 Φ.toSchemesCurvesNs914 𝒰 L Ω ℓ (fun k => (S k).q) hl
  refine ⟨⟨q, p, fun i => ℓ fun k => (S k).A i, fun i => ℓ fun k => (S k).B i,
    schemes_curves_eq_lem_282 core_arithmetic_eq_lem_13762 _ 𝒰 E K e _ he L Ω ℓ _ _ _ _ q hl hc (fun k => (S k).base) hp hq,
    (hq.1 ⟨_, (core_arithmetic_eq_lem_13762.val_fld_1656 _).1⟩).2 (.of_forall fun k => (S k).smooth),
    (hq.1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).2 (.of_forall fun k => (S k).off),
    SchemesCurvesNs528.matrix_linear_ne_zero_lem_18 hl fun k => (S k).val_fld_2588, SchemesCurvesNs528.matrix_linear_ne_zero_lem_18 hl fun k => (S k).val_fld_1772, ?_⟩, hq, fun _ => rfl, fun _ => rfl⟩
  intro u f g f' a b i j s v1 v2 v3
  obtain ⟨f', rfl⟩ := hl.1 f'
  obtain ⟨a, rfl⟩ := hl.1 a
  obtain ⟨b, rfl⟩ := hl.1 b
  simp only [hδ, ← map_mul, ← map_pow]
  refine (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).2 ?_
  filter_upwards [(hq.2 _ _).1 v1, (hq.2 _ _).1 v2, (hq.2 _ _).1 v3] with k a1 a2 a3
  exact (S k).cross u f g _ _ _ i j s a1 a2 a3

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
