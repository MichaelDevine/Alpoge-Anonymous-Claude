import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart4
import Proofs.SchemesCurves.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves914
import Proofs.SchemesCurves.CoreArithmeticNs2522MvpolyPolySupp
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves832

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField CategoryTheory

theorem core_arithmetic_eq_lem_21026 : IsIrredEqPred2 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRing w)) := by
    rw [localRing, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := schemes_curves_exists_lem_232 c (localRing w)
  obtain ⟨d, hd⟩ := h.schemes_curves_exists_lem_238 law
  obtain ⟨_, k⟩ := h.schemes_curves_nonempty_lem_8 hd
  exact ⟨Grp.mk G, h.proper, h.matrix_linear_prop_lem_10 (h.schemes_curves_prop_of_irred_lem hπ law), k⟩

end CoreArithmeticNs2522
