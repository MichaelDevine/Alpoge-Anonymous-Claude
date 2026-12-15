module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.CoreArithmetic.CoreArithmeticNs2052SumZmodEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2362
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_7752 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : towerBound → convexMeasureDef_696 w.D q}
    {Y : towerBound → convexMeasureDef_696 w.D q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (hP : artinGaloisDef_310 p ∣ q') :
    Indep (fun o => artinGaloisDef_854 p X o - artinGaloisDef_854 p Y o) X := by
  obtain ⟨R, _, e, he⟩ := AnalyticZeroFree.Field.CoreArithmeticNs2052.IdealPrimeStruct38 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1.ι hP
  obtain ⟨_, hY, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have h_step_hyp_43178 : MatrixLinearNs1134 fun o => e (Y o) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hY e
  obtain ⟨hC, -, -⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from h_step_hyp_43178)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    h_step_hyp_26658.symm.mono (fun ω ω' h => by simp only [h]) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X)
  have hS := (Indep.wittSubspaceDef_454 hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, artinGaloisDef_854 p X o - artinGaloisDef_854 p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058]
  rw [key ω, key ω', h]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2362
