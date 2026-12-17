module

public import Proofs.Convex.ConvexMatrixEuclidean2
public import Proofs.Matrix.MatrixTendstoEventually19
public import Proofs.Topology.FilterLogFinsetInjective2
public import Proofs.Matrix.MatrixFilterEnnreal2
import Proofs.Matrix.MatrixTendstoEventuallyLe10

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {I I' : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {j : ℕ}

theorem aux_lem_1691 (hx : x.AuxNs392) : AuxNs6574 x (aux_sym_2134 x) :=
  AuxNs5422.aux_lem_1691 hx
theorem aux_subset_lem_89 {E : Finset ℝ} (h : AuxNs6574 x E) : aux_sym_2134 x ⊆ E :=
  AuxNs5422.aux_subset_lem_89 h
theorem aux_lem_11482 : (aux_sym_10296 I j aux_sym_1917.aux_sym_256).AuxNs5089 :=
  AuxNs5422.aux_lem_11482
theorem aux_lem_27322 (hx : x.AuxNs392) {y : ℝ} (hy : 0 ≤ y) :
    (aux_sym_10296 I j (aux_decl_870 x y)).Eqv ((aux_sym_10296 I j x).aux_sym_226 y) :=
  AuxNs5422.aux_lem_27322 hx hy
theorem aux_lem_20564 : (aux_sym_10296 I j x).aux_sym_159.Eqv (aux_sym_10296 I j x) :=
  AuxNs5422.aux_lem_20564
theorem tendsto_nhds_of_finset_lem_9 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) :
    Tendsto (fun j => (aux_sym_10296 I j x).aux_sym_6549) atTop (𝓝 0) :=
  AuxNs5422.tendsto_nhds_of_finset_lem_9 I x
theorem eventually_filter_le_lem_7 (F : Flat) {x y : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (hy : AuxNs2717 I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (aux_sym_352 s (aux_sym_10296 I j y) (aux_sym_10296 I j x)).ex F s ≤ B :=
  AuxNs5422.eventually_filter_le_lem_7 F hx hy hs

theorem eventually_filter_of_matrix_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, AuxNs2717 I (b k).c.1 ∧ AuxNs2717 I' (b k).c.2)
    (ha : ∀ i, AuxNs2717 I (a i).c.1 ∧ AuxNs2717 I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (aux_sym_5631 1 (fun k => (aux_sym_10296 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (aux_sym_10296 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (aux_sym_5631 1 (fun k => ((aux_sym_10296 I j (b k).c.1).mul (aux_sym_10296 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((aux_sym_10296 I j (a i).c.1).mul (aux_sym_10296 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  AuxNs5422.eventually_filter_of_matrix_lem F hd b a m hb ha hη

theorem aux_exists_lem_427 (F : Flat) : ∃ r, AuxNs2945 F r ∧ r.AuxNs4561 :=
  AuxNs5422.aux_exists_lem_427 F

theorem AuxNs2945.aux_sym_159 {F F' : Flat} (hm : AuxNs563 F F') {r} (h : AuxNs2945 F r) :
    AuxNs2945 F' r.aux_sym_159 :=
  AuxNs5422.aux_lem_17284 hm h

end aux_sym_4249.AuxNs65
