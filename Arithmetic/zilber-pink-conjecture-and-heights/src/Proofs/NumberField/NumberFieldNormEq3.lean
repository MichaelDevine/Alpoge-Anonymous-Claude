module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field.NumberFieldNormNs2

theorem norm_eq_lem_119 {L : Type} [Field L] [NumberField L] (a : 𝓞 L) :
    ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) := by
  obtain ⟨y, hy⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [Algebra.intNorm_eq_norm] at hy
  refine ⟨y, ?_⟩
  rw [← hy, eq_intCast]

end aux_sym_9833.Field.NumberFieldNormNs2
