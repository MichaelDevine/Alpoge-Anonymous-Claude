module

public import Proofs.Topology.ZmodPrimeTendsto2
public import Proofs.Measure.MeasureTendstoEventuallyDefs2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

structure AuxNs392 (X : aux_sym_2678) (R : AuxNs6363) extends AuxStruct10 R where
  exact : ∀ᶠ p in R.filterComapDef, X p.2 (A.res p.2) R.n (ζ p) (aux_sym_4428 p.1)
  normal : ∀ᶠ p in R.filterComapDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) a,
    AuxNs2909 (fun ω α => E α ω) →
      (ζ p E a).aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_10020.aux_sym_2804 (ζ p E a) ^ 2).toNNReal

end aux_sym_4249.AuxNs4096
