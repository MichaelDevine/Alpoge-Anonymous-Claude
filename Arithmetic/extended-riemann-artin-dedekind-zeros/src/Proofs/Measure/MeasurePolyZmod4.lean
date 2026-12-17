module

public import Proofs.General.AuxModule46

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

section auxDef_12235
variable {k : Type} [Field k] {ι : Type}
def aux_sym_6382 (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def aux_sym_5435 (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def aux_sym_7900 (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def aux_sym_2126 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if aux_sym_5435 l f g = 0 then a else min (a : ℤ) (2 * aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) - a)
def auxDef_1133 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, aux_sym_2126 (a v) (b v) (l v) f g - 2 * aux_sym_6382 f g
def aux_sym_2569 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := auxDef_1133 a N id id f g
open Classical in
def aux_sym_177 (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def polyCoeffEvalDef_11 (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (aux_sym_177 (f.coeff (aux_sym_6382 f g)) (g.coeff (aux_sym_6382 f g))) fun v => aux_sym_177 (f.eval v) (g.eval v)
def auxDef_13083 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → aux_sym_2569 a N f' g' ≤ aux_sym_2569 a N f g
end auxDef_12235

section Split
variable {k : Type} [Field k] {ι : Type}
def auxDef_8598 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, aux_sym_5435 (l v) x y = 0 ∨ 2 * n v ≤ aux_sym_7900 (b v) D (aux_sym_5435 (l v) x y)
def polyProdDef_10 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def aux_sym_1150 (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end aux_sym_4249.aux_sym_1256
