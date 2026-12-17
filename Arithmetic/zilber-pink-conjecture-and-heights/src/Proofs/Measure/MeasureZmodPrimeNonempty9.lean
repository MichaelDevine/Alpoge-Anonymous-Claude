module

public import Proofs.Measure.MeasureZmodPrimeMem3
public import Proofs.Measure.MeasureZmodPrime145

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
theorem aux_lem_29367 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (X : AuxNs112 a) :
    Nonempty (AuxNs6157 X) := by
  obtain ⟨O', d, X', aux_sym_1814, ⟨B⟩⟩ := aux_exists_lem_30 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := AuxNs2746.aux_exists_lem_372 ⟨⟨_, O', d⟩, X, X', aux_sym_1814, B⟩
  exact (P.aux_sym_8417 T.src.one).elim (AuxNs6157.aux_sym_188 hM E.i X)
end aux_sym_4249.aux_sym_1256
