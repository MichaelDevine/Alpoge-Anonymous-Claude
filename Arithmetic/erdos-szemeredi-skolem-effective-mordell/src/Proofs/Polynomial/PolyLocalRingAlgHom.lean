module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4709

open IsLocalRing

public theorem aux_lem_6305 : polyLocalRingAlgHomDef := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, aux_sym_2439, aux_sym_1386⟩ := h x
  have aux_sym_398 : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have aux_sym_5102 : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [aux_sym_398, IsLocalRing.residue_eq_zero_iff]; exact aux_sym_2439
  have aux_sym_2511 : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, aux_sym_398, IsLocalRing.residue_ne_zero_iff_isUnit]; exact aux_sym_1386
  have aux_sym_8036 : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at aux_sym_2511; exact aux_sym_2511 rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, aux_sym_8036, aux_sym_5102⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) aux_sym_5102
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => aux_sym_2511 ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4709
