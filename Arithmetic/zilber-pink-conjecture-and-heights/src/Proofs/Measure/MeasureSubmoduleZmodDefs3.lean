module

public import Proofs.Measure.MeasureLinearMapPrime3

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

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

structure AuxNs5555 (D : AuxNs413 W) (η l : ℝ) (G : aux_sym_6687 W j) where
  T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G)
  Z : AuxNs857 p T.N
  submodule_zmod_fld : ∀ d : auxDef_270 p, d ≠ 0 → Z.F 1 d = T.low (aux_sym_3952 G (Submodule.span (ZMod p) {d}))
  fld_929 : ∀ φ, AuxNs5229 p φ → Z.H 1 φ = T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs5555

variable (O : AuxNs5555 D η l G)

abbrev aux_sym_8744 (u : W.M.F) : O.T.N.F := O.T.aux_sym_8744.aux_sym_4638 u

abbrev G' (a : aux_sym_7019 p j) : O.T.N.F := O.aux_sym_8744 (G.up (j + 1) (aux_sym_9634 a))

def finsetDef_103 (g : aux_sym_2902 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => aux_sym_2010 G g ((Finset.range d).erase i)

end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
