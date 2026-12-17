module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldNnrealEq3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4097

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_3 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a Θ : aux_sym_4209 L} (ha : E.AuxNs2627 m a q) (hΘ : E.AuxNs2627 m Θ q)
    (ξ : ℝ≥0) {X X' : aux_sym_1797 → aux_sym_8728 E.w.D q} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    E.S.b (E.ℛ.aux_sym_3555 a q X') (E.S.aux_sym_344 (ξ • E.ℛ.aux_sym_3555 Θ q X')) =
      E.S.b (E.ℛ.aux_sym_3555 a q X) (E.S.aux_sym_344 (ξ • E.ℛ.aux_sym_3555 Θ q X)) := by
  obtain ⟨g, hg⟩ := aux_sym_4249.aux_sym_1256.AuxNs2909.conj hX hX'
  subst hg
  have aux_sym_939 : ∀ {b : aux_sym_4209 L}, E.AuxNs2627 m b q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have h1 : E.ℛ.aux_sym_3555 a q (aux_sym_4249.aux_sym_1256.aux_decl_574 g X) = g • E.ℛ.aux_sym_3555 a q X :=
    ((E.ℛ.eqv (aux_sym_939 ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.aux_sym_3555 Θ q (aux_sym_4249.aux_sym_1256.aux_decl_574 g X) = g • E.ℛ.aux_sym_3555 Θ q X :=
    ((E.ℛ.eqv (aux_sym_939 hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← aux_sym_4249.aux_sym_1256.nnreal_eq_lem_4, aux_sym_10207.AuxNs2966.aux_sym_3378 E.S, aux_sym_10207.AuxNs2966.aux_sym_1591 E.S]

end aux_sym_10207.AuxNs4097

end
