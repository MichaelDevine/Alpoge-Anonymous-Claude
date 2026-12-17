module

public import Proofs.Measure.MeasurePrimeFilterNonempty4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

structure AuxNs5555.Lift (O : AuxNs5555 D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : aux_sym_6687 W (j + 1)) : Prop where
  aux_sym_8338 : aux_sym_5666 p γ
  aux_sym_2841 : AuxStruct273 q
  le : Le q fun E => ϱ • aux_sym_9505 W E
  fld_1682 : ∀ L, AuxNs2909 L → aux_sym_6129 (q L) (G.up (j + 1) L) = ϱ * (j * aux_sym_197 η)
  aux_sym_8744 : O.aux_sym_8744 (q (aux_sym_9634 (aux_sym_253 0))) = ϱ • O.G' (aux_sym_253 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L) (aux_sym_92 D η l j ϱ γ L)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
