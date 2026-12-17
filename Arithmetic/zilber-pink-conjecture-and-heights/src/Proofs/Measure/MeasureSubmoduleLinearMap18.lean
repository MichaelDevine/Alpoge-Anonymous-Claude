module

public import Proofs.Measure.MeasureSubmoduleZmod8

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

def finsetDef_130 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  aux_sym_4518 (Finset.range d) fun l => if l ∈ s then auxDef_6216 G (aux_sym_9634 (aux_sym_53 g l)) else G.up (j + 1) (aux_sym_9634 (aux_sym_53 g l))

def AuxNs464 (g : aux_sym_2902 p j) (s : Finset ℕ) (d : ℕ) (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) : Prop :=
  AuxNs4788.AuxStruct101 g d ∧ s ⊆ Finset.range d ∧ AuxStruct50 = Submodule.span (ZMod p) ((fun l => zmodDef_53 (aux_sym_53 g l)) '' s)

open Classical in
def aux_sym_3952 (G : aux_sym_6687 W j) (AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)) (d : ℕ) : W.M.F :=
  if h : ∃ aux_sym_7356 : aux_sym_2902 p j × Finset ℕ, AuxNs464 aux_sym_7356.1 aux_sym_7356.2 d AuxStruct50 then finsetDef_130 G h.choose.1 h.choose.2 d else 0

def aux_sym_7833 (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (auxDef_270 p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def aux_sym_4576 (G : aux_sym_6687 W j) (d : ℕ) : W.M.F := aux_sym_3952 G (aux_sym_7833 p d) d

def finsetDef_52 (D : AuxNs413 W) (η l : ℝ) (g : aux_sym_2902 p j) (d : ℕ) : W.M.F :=
  aux_sym_4518 (Finset.range d) (fun i => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 g i))) ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)

def linearMapDef_22 (D : AuxNs413 W) (η l : ℝ) (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (φ : AuxNs781 p) (d : ℕ) : W.M.F :=
  aux_sym_3952 G (LinearMap.ker φ ⊓ aux_sym_7833 p d) d ⊞₂ finsetDef_52 D η l g d

open Classical in
def aux_sym_1399 (D : AuxNs413 W) (η l : ℝ) (G : aux_sym_6687 W j) (φ : AuxNs781 p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then linearMapDef_22 D η l G 1 φ h.choose else 0

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
