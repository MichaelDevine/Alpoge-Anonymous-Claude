module
public import Proofs.CombinatoricsGraph.CurveReductionPointCoreArithmeticLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502}
include hG

namespace CoreArithmeticNs1012.CoreArithmeticNs3446

variable {t : CoreArithmeticNs1012 s R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
include ht

theorem core_arithmetic_le_lem_4308 (q : CoreArithmeticNs2110 (Fin s.β.r)) : ν.size (t.artin_galois_eq_lem_56 q) ≤ G^[i + 2] b := by
  unfold CoreArithmeticNs1012.artin_galois_eq_lem_56 CoreArithmeticNs1012.value_2 CoreArithmeticNs2576.coreArithmeticDef_1636
  exact ν.tensor_liouville_le_lem_8 hG (ν.combinatorics_graph_le_lem_32 hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem tensor_liouville_eq_zero_lem_18 (η : s.CoreArithmeticStruct60) : ν.size (t.polynomial_rings_prop_lem_22 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.convex_measure_le_lem_52 hG
  | inr v => exact ht.branch _

theorem abs_le_lem_1352 (η : s.CoreArithmeticStruct60) : ν.size (t.finrankExpDef η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.matrix_linear_le_lem_14 hG
  | inr v => exact ν.combinatorics_graph_le_lem_32 hG (ht.branch _) (ht.branch _)

theorem abs_le_lem_1078 (η : s.CoreArithmeticStruct60) : ν.size (t.coreArithmeticDef_2306 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.matrix_linear_le_lem_14 hG
  | inr v => exact ht.branch _

variable (hs : s.CoreArithmeticNs3446 (G^[i] b))
include hs

theorem core_arithmetic_le_lem_858 (c : s.σ.Γ) : ν.CombinatoricsGraphNs350.size (t.mvpolyPolyDef_636 c) ≤ G^[i + 10] b :=
  hs.model.core_arithmetic_le_lem_858 hG ht.core c

theorem core_arithmetic_le_lem_1674 (c : s.σ.Γ) (a : s.σ.CoreArithmeticStepNs2) : ν.CombinatoricsGraphNs350.size (t.coreArithmeticDef_472 c a) ≤ G^[i + 10] b :=
  hs.model.core_arithmetic_le_lem_1674 hG ht.core c a

theorem abs_le_lem_2102 (η : s.CoreArithmeticStruct60) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (t.coreArithmeticDef_1302 η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.core_arithmetic_le_lem_4300 hG (i := i)) (by omega)
  | inr v => exact hs.branch.combinatorics_graph_le_lem_2860 hG ht.branch

theorem core_arithmetic_le_lem_1396 (η : s.CoreArithmeticStruct60) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (t.mvpolyPolyDef_630 η) ≤ G^[i + 7] b := by
  unfold CoreArithmeticNs1012.mvpolyPolyDef_630
  refine ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG (ht.abs_le_lem_1078 hG η)) (by omega)) ?_
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG (ht.abs_le_lem_2102 hG hs η) (hG.up (ν.core_arithmetic_le_lem_4586 hG (ht.tensor_liouville_eq_zero_lem_18 hG η)) (by omega))

theorem abs_le_lem_668 (η : s.CoreArithmeticStruct60) : ν.CombinatoricsGraphNs350.size (t.derivAbsDef_16 η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [CoreArithmeticNs1012.derivAbsDef_16]
    have hd := ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (ht.core_arithmetic_le_lem_858 hG hs c)
    exact hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG hd (hG.up (hs.model.core_arithmetic_le_lem_2126 hG) (by omega))) (by omega)
  | inr v =>
    simp only [CoreArithmeticNs1012.derivAbsDef_16]
    have core_arithmetic_eq_lem_15176 := ν.combinatorics_graph_le_of_card_lem_10 hG (hG.card_le_lem_784 (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.core_arithmetic_le_lem_4308 hG) v
    have hc := ν.sum_eq_lem_1878 hG core_arithmetic_eq_lem_15176 (ht.core_arithmetic_le_lem_1396 hG hs (.inr v))
    exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG hc) (by omega)

theorem matrixDef_10 {sc : CoreArithmeticStruct444 s.σ.g → R} (mvpoly_poly_supp_mem_lem_114 : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.CoreArithmeticStruct60) :
    (t.matrixDef_10 sc η).CoreArithmeticNs3446 ν (G^[i + 20] b) where
  mvpolyPolyDef_636 := hG.up (ht.core_arithmetic_le_lem_858 hG hs _) (by omega)
  poly := hG.up (ht.abs_le_lem_2102 hG hs η) (by omega)
  centre := hG.up (ht.tensor_liouville_eq_zero_lem_18 hG η) (by omega)
  radius := hG.up (ht.abs_le_lem_1352 hG η) (by omega)
  coreArithmeticDef_2306 := hG.up (ht.abs_le_lem_1078 hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.CombinatoricsGraphNs350.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.core_arithmetic_le_lem_4586 hG (mvpoly_poly_supp_mem_lem_114 c))) (by omega)
    refine hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (exp_le_lem_82 hG hs.model.genus k.1) (by omega)
      have hp := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hG.up (ht.mvpolyPolyMvpolyDef_354 η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (ht.core_arithmetic_le_lem_1674 hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4300 hG (i := i)) (by omega)
    · exact hG.up (ht.abs_le_lem_668 hG hs η) (by omega)
  weight c := hG.up (hs.card_abs_le_lem_30 hG c) (by omega)

end CoreArithmeticNs1012.CoreArithmeticNs3446

theorem ArtinGaloisNs1328.CoreArithmeticNs3446.core_arithmetic_le_lem_1396 {κ : Type} {L : ArtinGaloisNs1328 κ R} (h : L.CoreArithmeticNs3446 ν (G^[i] b)) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size L.mvpolyPolyDef_630 ≤ G^[i + 2] b := by
  unfold ArtinGaloisNs1328.mvpolyPolyDef_630
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG h.coreArithmeticDef_2306) (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG h.poly (ν.core_arithmetic_le_lem_4586 hG h.centre))

theorem CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_le_lem_282 {P : CoreArithmeticNs244 R} (h : P.CoreArithmeticNs3446 ν (G^[i] b)) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size P.coeffDef_66 ≤ G^[i + 2] b := by
  unfold CoreArithmeticNs244.coeffDef_66
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG h.lcInv) (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG h.eqn 0)

end Arithmetic2.CurveReduction
