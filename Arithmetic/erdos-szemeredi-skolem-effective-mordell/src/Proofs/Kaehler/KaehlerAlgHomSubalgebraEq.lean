module
public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private lemma alg_hom_coeff_eq_lem_7 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    (m : AuxNs1953 L K g) (c : L) (hc : c ≠ 0) :
    ((m.smul c hc).coeff : K) = algebraMap L K c * (m.coeff : K) := by
  show ((algebraMap L m.ring c * m.coeff : m.ring) : K) = _
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]

theorem aux_lem_15389 : numberFieldAlgHomDef_14 := by
  intro g L K _ _ _ _ m c hc L' K' _ _ _ _ _ _
  show algebraMap K K' ((m.smul c hc).coeff : K) • exteriorPower.ιMulti K' g
      (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K))) = _
  rw [alg_hom_coeff_eq_lem_7, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]
  rfl

end aux_sym_5167.aux_sym_6953
