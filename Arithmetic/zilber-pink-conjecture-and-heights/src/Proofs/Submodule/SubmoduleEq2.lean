module

public import Proofs.Measure.MeasureMatrixFilterEq7

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs5059
universe u
open AuxStruct26
variable {R : Type} [CommRing R] {I : Type} {M : I → AuxStruct26.{u} R} {ι : Type} [Fintype ι]

theorem aux_eq_lem_13715 (S : ∀ i, (M i).Sub Unit) : submoduleLinearMapComapDef_3 (fun i => (S i).pow ι) = (submoduleLinearMapComapDef_3 S).pow ι := by
  apply Subtype.ext
  ext x
  rw [aux_iff_lem_864]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact aux_iff_lem_864.2 fun i => h i j
  · intro h i j
    exact aux_iff_lem_864.1 (h j) i

end aux_sym_4249.AuxNs5059
