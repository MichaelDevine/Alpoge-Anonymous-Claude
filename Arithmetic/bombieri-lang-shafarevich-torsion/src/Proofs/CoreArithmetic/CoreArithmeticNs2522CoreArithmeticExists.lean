import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs1806
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEqPart2

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem core_arithmetic_exists_lem_1310 {K : AlgClosureLoc10} (X : SchemesCurvesNs602 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ ArtinGaloisNs1088 X σ), SchemesCurvesStruct78 (U := U) t u := by
  obtain ⟨c⟩ := SchemesCurvesNs36.schemes_curves_eq_lem_2772 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end CoreArithmeticNs2522
