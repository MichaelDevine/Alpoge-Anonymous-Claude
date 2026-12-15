module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CombinatoricsGraph.CurveReductionDivisionCoeffNatDeg

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {σ : WittSubspaceNs8}
include hG

namespace WittSubspaceNs8.CoreArithmeticNs3446

section Point
variable (h : σ.CoreArithmeticNs3446 (G^[i] b)) {x : σ.AbsVariant6 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem core_arithmetic_le_lem_858 (c : σ.Γ) : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b :=
  hG.up (ν.combinatorics_graph_le_lem_432 hG (h.core_arithmetic_le_lem_2126 hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem core_arithmetic_le_lem_1674 (c : σ.Γ) (t : σ.CoreArithmeticStepNs2) : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_472 x c t) ≤ G^[i + 10] b :=
  hG.up (ν.combinatorics_graph_le_lem_2714 hG (h.core_arithmetic_le_lem_6610 hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem combinatorics_graph_le_lem_1656 (c : σ.Γ) : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_290 x c) ≤ G^[i + 10] b :=
  hG.up (ν.combinatorics_graph_le_lem_2714 hG (hG.log_le_lem_14 (h.core_arithmetic_le_lem_2126 hG) (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem combinatorics_graph_le_lem_1472 (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_1020 x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.combinatorics_graph_le_lem_2714 hG (hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (h.core_arithmetic_le_lem_2126 hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end WittSubspaceNs8.CoreArithmeticNs3446

theorem WittSubspaceNs8.combinatorics_graph_le_lem_804 {N : σ.CoreArithmeticStepNs2 → R[X][Y]} (hN : ∀ t, ν.CombinatoricsGraphNs350.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (σ.coreArithmeticDef_1896 N c d q) ≤ G^[i + 8] b :=
  ν.combinatorics_graph_le_lem_748 hG hd hq (hN _) (hN _) (hN _)

theorem WittSubspaceNs8.CoreArithmeticNs3446.combinatorics_graph_le_lem_1922 (h : σ.CoreArithmeticNs3446 (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.CoreArithmeticStepNs2 → R[X][Y]}
    (hE : ∀ c, ν.CombinatoricsGraphNs350.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.CombinatoricsGraphNs350.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.CombinatoricsGraphNs350.size (σ.derivDef_90 E N c) ≤ G^[i + 14] b :=
  hG.up (WittSubspaceNs8.combinatorics_graph_le_lem_804 (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.combinatorics_graph_le_lem_32 (hG.up (h.core_arithmetic_le_lem_2126 hG) (by omega))) (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (hE c))) (by omega)

theorem WittSubspaceNs8.combinatorics_graph_le_lem_1650 {E : σ.Γ → R[X][Y]} {N : σ.CoreArithmeticStepNs2 → R[X][Y]}
    (hE : ∀ c, ν.CombinatoricsGraphNs350.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.CombinatoricsGraphNs350.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.CombinatoricsGraphNs350.size (σ.coreArithmeticDef_2314 E N c) ≤ G^[i + 20] b :=
  ν.combinatorics_graph_le_lem_1010 hG (hE _) (hN _) (hN _)

theorem CoreArithmeticNs2576.CoreArithmeticNs3446.combinatorics_graph_le_lem_2860 {β : CoreArithmeticNs2576 σ} (h : β.CoreArithmeticNs3446 (G^[i] b)) {y : β.CoeffAbsVariant → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (CoreArithmeticNs2576.coeffSumDef_10 y) ≤ G^[i + 5] b := by
  unfold CoreArithmeticNs2576.coeffSumDef_10
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.witt_subspace_eq_of_mvpoly_poly_lem.log_card_sum_le_lem_2 hG hd fun j _ =>
    ν.coeff_nat_deg_exists_lem_2 hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (ν.core_arithmetic_le_lem_4300 hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.log_le_lem_14 hG hp (hG.up hs (by omega))) (by omega)

end Arithmetic2.CurveReduction
