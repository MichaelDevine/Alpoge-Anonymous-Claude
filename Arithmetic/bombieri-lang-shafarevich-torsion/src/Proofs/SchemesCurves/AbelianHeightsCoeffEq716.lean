module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private lemma coeff_eq_lem_716 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    (m : AbelianHeightsNs168 L K g) (c : L) (hc : c ≠ 0) :
    ((m.smul c hc).coeff : K) = algebraMap L K c * (m.coeff : K) := by
  show ((algebraMap L m.ring c * m.coeff : m.ring) : K) = _
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]

theorem coeff_eq_lem_482 : IsPolynomialRingsNeZeroPred36 := by
  intro g L K _ _ _ _ m c hc L' K' _ _ _ _ _ _
  show algebraMap K K' ((m.smul c hc).coeff : K) • exteriorPower.ιMulti K' g
      (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K))) = _
  rw [coeff_eq_lem_716, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]
  rfl

end Arithmetic2.AbelianHeights
