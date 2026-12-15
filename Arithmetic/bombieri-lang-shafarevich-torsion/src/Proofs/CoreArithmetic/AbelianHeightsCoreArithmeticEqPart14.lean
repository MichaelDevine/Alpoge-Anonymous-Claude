module
public import Proofs.AbelianHeights.AbelianHeightsLogPart2
public import Proofs.ArtinGalois.AbelianHeightsLogHeightFinrankPart4
public import Proofs.WittSubspace.AbelianHeightsInfPlaceInfPart3
public import Proofs.WittSubspace.AbelianHeightsDiscrFinrankSqrtPart2
public import Proofs.AbelianHeights.AbsLe1892Part3
public import Proofs.AbelianHeights.MvpolyPolyCoeff
public import Proofs.CombinatoricsGraph.AbelianHeightsProdMem118
public import Proofs.MatrixLinear.AbelianHeightsPolynomialRingsEq
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart17
public import Proofs.CombinatoricsGraph.AbelianHeightsRationalLogHeightEqPart3
public import Proofs.ArtinGalois.AbelianHeightsLogHeightLogPart3
public import Proofs.WittSubspace.AbelianHeightsWittSubspace652
public import Proofs.WittSubspace.AbelianHeightsFinPlaceSum
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearLe
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart9
public import Proofs.WittSubspace.AbelianHeightsIdealMemPadicPart2
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphNotPart2
public import Proofs.WittSubspace.AbelianHeightsLogHeightEq
public import Proofs.CoreArithmetic.AbelianHeightsComputableEq1178
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings638
public import Proofs.AbelianHeights.ComputabilityAbelianHeights574
public import Proofs.AbelianHeights.PrimesLogHeightFinrankPart2
public import Proofs.AbelianHeights.LogHeightLogPart3
public import Proofs.WittSubspace.AbelianHeightsDiscrFinrankSqrtPart3
public import Proofs.LinearRecurrence.AbelianHeightsLinearRecurrenceEq
public import Proofs.AbelianHeights.Mono
public import Proofs.WittSubspace.AbelianHeightsMainWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsRootsCoeffNatDegPart2
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMvpolyPart2
public import Proofs.WittSubspace.AbelianHeightsRelationsSuppEqMvpoly
public import Proofs.PolynomialRings.AbelianHeightsElementsPolynomialRings764
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly794
public import Proofs.MatrixLinear.AbelianHeightsSizeMatrixLinear482Part2
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart9
public import Proofs.AbelianHeights.AbelianHeightsLe
public import Proofs.CombinatoricsGraph.AbelianHeightsLocalAbsLe2018Part2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3620
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart42
public import Proofs.AbelianHeights.AbelianHeights150

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_21970 : IsComputableExistsPred80 :=
  abelian_heights_eq_lem_2728 combinatorics_graph_eq_lem_6180
    (abelian_heights_eq_lem_2250 finrank_computable_le_lem_2 card_le_lem_48
      abelian_heights_eq_lem_2770 witt_subspace_eq_lem_1242 witt_subspace_eq_lem_2686)
    (artin_galois_eq_lem_2238 combinatorics_graph_eq_lem_3916 combinatorics_graph_eq_lem_5952)
    (abelian_heights_eq_lem_1532 combinatorics_graph_eq_lem_5952)
    (computable_abs_eq_lem_12 computable_eq_lem_124 witt_subspace_eq_lem_200
      abelian_heights_eq_lem_2492 witt_subspace_eq_lem_1242 witt_subspace_eq_lem_2686)
    (computable_eq_lem_392 combinatorics_graph_eq_lem_3916 combinatorics_graph_eq_lem_5952)
    (artin_galois_le_lem_2092 combinatorics_graph_eq_lem_5952) witt_subspace_eq_lem_828
    (computable_eq_lem_482 combinatorics_graph_eq_lem_5952) witt_subspace_eq_lem_2468
    artin_galois_ne_zero_lem_484

theorem computable_eq_lem_270 : IsComputableExistsPred218 :=
  linear_recurrence_prop_lem_126 (matrix_linear_eq_lem_11148 polynomial_rings_eq_lem_538)
    core_arithmetic_eq_lem_19754 (core_arithmetic_eq_lem_24740 computable_eq_lem_898)

theorem core_arithmetic_prop_of_computable_lem_40 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic2.IsCardLePred14 B) :
    IsComputableExistsPred94 :=
  computable_eq_lem_840
    (matrix_linear_eq_lem_1472 B hB hC core_arithmetic_eq_lem_24210 computable_ne_zero_lem_6)
    computable_eq_lem_270

theorem core_arithmetic_prop_of_computable_lem_6 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic2.IsCardLePred14 B) :
    IsComputableExistsPred84 :=
  artin_galois_eq_lem_2374 (core_arithmetic_prop_of_computable_lem_40 B hB hC) witt_subspace_iff_lem_82
    polynomial_rings_eq_lem_2494 core_arithmetic_eq_lem_10452 combinatorics_graph_le_lem_1542
    witt_subspace_eq_lem_3142 witt_subspace_eq_lem_580 witt_abs_eq_lem
    core_arithmetic_eq_lem_21970 artin_galois_eq_lem_1478 combinatorics_graph_eq_lem_6180

theorem computable_exists_lem_58 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic2.IsCardLePred14 B)
    (hθ : IsComputableExistsPred126) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ IsAbelianHeightsLePred92 M₀ C :=
  computable_eq_lem_1180 hθ (core_arithmetic_prop_of_computable_lem_6 B hB hC) artin_galois_eq_lem_2746
    artin_galois_eq_lem_2454

theorem core_arithmetic_prop_of_computable_lem_18 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic2.IsCardLePred14 B)
    (hθ : IsComputableExistsPred126) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (h_computable_hyp_86 : Computable₂ M₁) (h_computable_hyp_20 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_computable_hyp_60 : Computable M₂) (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂)
    (hd : IsMatrixExistsPred28) : IsComputableExistsPred2 := by
  obtain ⟨h_step_hyp_29460, C₈, h_computable_hyp_42, h_computable_hyp_68, h₈⟩ := computable_exists_lem_58 B hB hC hθ
  exact abelian_heights_prop_of_computable_lem h_computable_hyp_86 h_computable_hyp_20 h_computable_hyp_60 h_computable_hyp_42 h_computable_hyp_68 h₁ h₂ h₈ hd

end Arithmetic2.AbelianHeights
