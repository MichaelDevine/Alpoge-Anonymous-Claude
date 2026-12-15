import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart3
import Proofs.PolynomialRings.CoreArithmeticNs2522ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart28
import Proofs.PolynomialRings.CoreArithmeticNs2522TensorLiouville10
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNonempty
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522SumEq1394
import Proofs.CoreArithmetic.CoreArithmeticNs2522Mono
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEq

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem prime_eq_lem_264 : IsSchemesCurvesIffPred26 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => schemes_curves_eq_lem_654 K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := polynomial_rings_ne_of_prime_lem hr core_arithmetic_eq_lem_21026 polynomial_rings_eq_lem_1142 schemes_curves_eq_lem_1542
    (core_arithmetic_exists_lem_88 hr.two_le) (core_arithmetic_eq_lem_25418 hr.two_le) artin_galois_ne_zero_lem_452
    (artin_galois_eq_lem_7360 hr.two_le) schemes_curves_eq_lem_2510 K A w
  obtain ⟨E⟩ : Nonempty (CoreArithmeticNs40 w) := (SchemesCurvesNs36.core_arithmetic_eq_lem_4310 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, schemes_curves_prop_lem_220 φ, ⟨φ⟩⟩

end CoreArithmeticNs2522
