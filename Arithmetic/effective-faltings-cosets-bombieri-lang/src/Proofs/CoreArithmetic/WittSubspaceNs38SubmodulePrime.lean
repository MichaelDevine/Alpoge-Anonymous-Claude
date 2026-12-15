module
public import Proofs.CoreArithmetic.WittSubspaceNs38WittSubspaceWeight
public import Proofs.CombinatoricsGraph.CombinatoricsGraphDegreeDegreesFinrankNatDeg
public import Proofs.WittSubspace.ArtinGaloisNs2960CardCoeffNorm
public import Proofs.ArtinGalois.PolynomialRingsNs70ArtinGalois1268
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGalois1122
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2960Sum394
public import Proofs.LinearRecurrence.ArtinGaloisNs2960MatrixProdEq
public import Proofs.CoreArithmetic.ArtinGaloisNs2960CoreArithmeticLe
public import Proofs.CoreArithmetic.ArtinGaloisNs2960ProdEqInj
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixLinearLe
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisMemPart2
public import Proofs.CoreArithmetic.ArtinGaloisNs2960ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2960SumMem842
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2960SumLt4
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixDetProd
public import Proofs.AbelianHeights.ArtinGaloisNs2960Eq398
public import Proofs.MatrixLinear.ArtinGaloisNs2960WittSubspaceEq
public import Proofs.MatrixLinear.ArtinGaloisNs2960LogAbsNe
public import Proofs.ArtinGalois.ArtinGaloisNs2960SumProdMem
public import Proofs.ArtinGalois.ArtinGaloisNs2960CardNcardMem
public import Proofs.WittSubspace.ArtinGaloisNs2960FiniteWittSubspaceEq
public import Proofs.AbelianHeights.ArtinGaloisNs2960LemmasIff272
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs824MatrixLinearNs106
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4PrimeSpectrum12

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

def submodulePrimeDef : ℕ → ℕ :=
  coreArithmeticDef_1694 (coreArithmeticDef_1936 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) ArtinGaloisPolyNs.IsArtinGaloisLePred32
    ArtinGaloisNs3100.matrixLinearDef_866)

def coreArithmeticDef_2820 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  linearRecurrenceDef_166 (coreArithmeticDef_500 PolynomialRingsNs70.IsArtinGaloisLePred164 WittSubspaceNs512.IsWittSubspaceLePred68 submodulePrimeDef fun b => ackermannBound (coreArithmeticDef_1522 b))
    (fun b m => 2 * wittSubspaceDef_570 coreArithmeticDef_1522 monoAbsDef b m) d n

theorem infPlaceFinPlaceFinrankDef : WittSubspaceNs686 :=
  combinatorics_graph_lt_lem_614 matrix_linear_eq_lem_2718 WittSubspaceWeightsNs4.artin_galois_mem_lem_842 artin_galois_eq_lem_5684 (matrix_linear_ne_zero_lem_660 core_arithmetic_eq_lem_11448 combinatorics_graph_eq_lem_278 artin_galois_eq_lem_1372 matrix_linear_eq_lem_10166 abelian_heights_ne_zero_lem_182)
    matrix_linear_ne_zero_lem_252 artin_galois_ne_zero_lem_358 artin_galois_eq_lem_3298 finrank_lt_lem_106 finrank_lt_lem_88

theorem core_arithmetic_eq_lem_11426 : WittSubspaceWeightNs2 PolynomialRingsNs70.IsArtinGaloisLePred164 ArtinGaloisConstantsNs2 := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  PolynomialRingsNs70.artin_galois_nonempty_lem_22 polynomial_rings_lt_lem_240 combinatorics_graph_eq_lem_1352 polynomial_rings_eq_lem_4200 core_arithmetic_le_lem_694 nat_deg_eq_lem_72 core_arithmetic_eq_lem_12972 hG S hd hX
    hdb hrel

theorem core_arithmetic_eq_lem_23524 : WittSubspaceWeightNs2 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) IsFinrankLePred54 := fun _ hG =>
  CombinatoricsGraphDegreesNs2.combinatorics_graph_prop_of_mono_lem_2 linear_recurrence_eq_lem_366 polynomial_rings_eq_lem_4200 combinatorics_graph_eq_lem_1352 core_arithmetic_le_lem_694 core_arithmetic_eq_lem_23750
    (fun G _ h => artin_galois_eq_lem_5666 G h) hG

theorem core_arithmetic_eq_lem_22270 : WittSubspaceWeightNs2 ArtinGaloisPolyNs.IsArtinGaloisLePred32 IsDetDerivNatDegExistsPred := by
  intro G hG X b s Θ 𝒟 v j hX finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176 h₁ h₂
  obtain ⟨P₀, hP₀, hs, h_step_hyp_25710⟩ :=
    ArtinGaloisPolyNs.mvpoly_poly_ne_zero_of_nat_deg_lem combinatorics_graph_eq_lem_1352 core_arithmetic_eq_lem_15212 core_arithmetic_eq_lem_12972 v hX finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176
  obtain ⟨P, hPs, h_step_hyp_35936, hn, hj⟩ := ArtinGaloisPolyNs.artin_galois_exists_of_mvpoly_poly_lem_48 mvpoly_poly_deriv_eq_lem_160 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs h_step_hyp_25710
  exact ⟨P, ArtinGaloisPolyNs.core_arithmetic_le_lem_6308 hX hPs (hG b), h_step_hyp_35936, hn, hj⟩

theorem core_arithmetic_prop_lem_3638 {ackermannBound : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hV : WittSubspaceNs666 ackermannBound monoAbsDef) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (coreArithmeticDef_2820 ackermannBound monoAbsDef d n) :=
  core_arithmetic_eq_lem_19494 hV core_arithmetic_eq_lem_11426 (fun _ hG => WittSubspaceNs512.witt_subspace_prop_lem_884 linear_recurrence_eq_lem_366 hG)
    (core_arithmetic_prop_lem_2782 core_arithmetic_eq_lem_23524 core_arithmetic_eq_lem_22270
      (ArtinGaloisNs3100.artin_galois_prop_lem_2220 combinatorics_graph_eq_lem_1352 core_arithmetic_eq_lem_15212 core_arithmetic_eq_lem_12972 fun _ => le_rfl))
    infPlaceFinPlaceFinrankDef d n

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
