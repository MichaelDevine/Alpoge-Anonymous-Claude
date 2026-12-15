import Proofs.SchemesCurves.SchemesCurvesNs644Matrix10
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExists

set_option autoImplicit false

theorem TorsionPoints.P.convex_measure_exists_lem_240 : TorsionPoints.IsAnalyticExistsPred8 := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K AbelianSetting.Algebraic2 :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : AbelianSetting.Algebraic2 →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := CoreArithmeticNs2522.core_arithmetic_exists_lem_1310 (TorsionPoints.IsIntegralExistsPred A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := TorsionPoints.P.SchemesCurvesNs644.matrixDef_10 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
