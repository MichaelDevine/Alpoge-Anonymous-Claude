module

public import Proofs.Measure.MeasureLinearMapPrimeDefs2
import Proofs.Submodule.SubmoduleLinearMapSubgroupEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open AuxNs112
theorem AuxNs6656.aux_ne_zero_lem_1064 (O : AuxNs12 K (AuxNs6406 p)) (Q : AuxNs6656 O.a) (hQ : Q.AuxNs3832) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (P : AuxNs112 O'.a),
      (∀ v ≠ 0, P.F v = d.aux_sym_4638 (Q.F v)) ∧
      ∀ G : AuxNs112 O.a, Q.AuxNs5286 G → ∃ G' : AuxNs112 O'.a, d.aux_sym_9908 G G' ∧ AuxNs415 G' P :=
  Top.aux_ne_zero_lem_1064 O Q hQ
end aux_sym_4249.aux_sym_1256
