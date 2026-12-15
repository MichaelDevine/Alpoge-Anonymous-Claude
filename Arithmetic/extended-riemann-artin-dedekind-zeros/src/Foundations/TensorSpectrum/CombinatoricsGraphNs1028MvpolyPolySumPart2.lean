module
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028MatrixLinearNs380Part2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace CombinatoricsGraphNs1028
open Finset TensorSpectrum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def mvpolyPolySumDef_28 {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma combinatorics_graph_eq_lem_1302 {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    mvpolyPolySumDef_28 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [mvpolyPolySumDef_28]

def combinatoricsGraphDef_38 {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H :=
  cond b (port p.1) p.2

end
end CombinatoricsGraphNs1028
