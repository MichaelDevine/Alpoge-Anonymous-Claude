module
public import Proofs.PolynomialRings.WittSubspaceNs38CoreArithmetic1522
public import Proofs.WittSubspace.ArtinGaloisNs2960NormSumLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphHouseNHouseCombinatoricsGraphLe
public import Proofs.ArtinGalois.ArtinGaloisNs2960PivotWittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisIff
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRings442
public import Proofs.ArtinGalois.ArtinGaloisNs2960Sum484
public import Proofs.ArtinGalois.ArtinGaloisNs2960MonoSum
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart2
public import Proofs.PolynomialRings.ArtinGaloisNs2960InjEq554
public import Proofs.CoreArithmetic.ArtinGaloisNs2960PolyNatDeg
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2960CardCoeffNorm
public import Proofs.SchemesCurves.ArtinGaloisNs2960MvpolyPolyEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960MvpolyPolyDeriv
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixLinearMvpoly
public import Proofs.PolynomialRings.ArtinGaloisNs2960SchemesCurvesEq
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisEqPart2
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixLinearMem
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixLinearNe
public import Proofs.MatrixLinear.ArtinGaloisNs2960MatrixDetEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLe
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2960CombinatoricsGraphEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960AbsEq338

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

def WittSubspaceWeightNs2 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def coreArithmeticDef_268 : ℕ → ℕ := IsMvpolyPolyLePred58 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 polynomialRingsDef_442

def coreArithmeticDef_1936 (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + artinGaloisDef_700 coords b + coreArithmeticDef_268 b + ArtinGaloisNs936.abelianHeightsDef_382 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 coreArithmeticDef_268 b

def coreArithmeticDef_500 (core_arithmetic_eq_lem_18102 height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (core_arithmetic_eq_lem_18102 i + IsFinrankLogLePred2 i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem core_arithmetic_eq_lem_15212 : IsCoeffTotDegLePred := norm_le_lem_780 polynomial_rings_eq_lem_4200

theorem core_arithmetic_eq_lem_12972 : IsFinrankNatDegExistsPred6 := combinatorics_graph_eq_lem_4220 combinatorics_graph_eq_lem_1352 core_arithmetic_eq_lem_15212

theorem core_arithmetic_eq_lem_5330 : ArtinGaloisHouseNs CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨CombinatoricsGraphHouseNs4.combinatorics_graph_eq_zero_lem_456 hX hf, fun i => ?_⟩, fun v core_arithmetic_eq_lem_15176 => ?_, fun ι _ v P hι core_arithmetic_eq_lem_15176 hP => ?_⟩
  · exact ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX
      (CombinatoricsGraphHouseNs4.combinatorics_graph_prop_of_finrank_lem combinatorics_graph_eq_lem_1352 polynomial_rings_lt_lem_240 core_arithmetic_eq_lem_12972 mvpoly_poly_deriv_eq_lem_160 hX 𝒟 i hs hK hf)
      (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega)
  · exact ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX
      (CombinatoricsGraphHouseNs4.det_prop_of_finrank_lem combinatorics_graph_eq_lem_1352 polynomial_rings_lt_lem_240 core_arithmetic_eq_lem_12972 mvpoly_poly_deriv_eq_lem_160 hX 𝒟 hs hK v core_arithmetic_eq_lem_15176)
      (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega)
  · exact ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX (CombinatoricsGraphHouseNs4.combinatorics_graph_prop_of_mvpoly_poly_lem_146 combinatorics_graph_eq_lem_1352 hX v P hι core_arithmetic_eq_lem_15176 hP)
      (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega)

theorem core_arithmetic_eq_lem_950 : IsMvpolyPolyExistsPred12 polynomialRingsDef_442 := fun d b =>
  ⟨mvpolyPolySumDef_30 b, mvpolyPolySumDef_30 b ^ d.factorial, polynomial_rings_eq_lem_1322 b, polynomial_rings_eq_lem_1798 b, fun K _ ζ x =>
    ⟨polynomial_rings_eq_lem_704 ζ x b, by rw [map_pow, polynomial_rings_eq_lem_704]; rfl⟩⟩

theorem mono_eq_lem_8 : WittSubspaceWeightNs2 coreArithmeticDef_268 IsArtinGaloisLePred96 := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone polynomialRingsDef_442 := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := artin_galois_prop_of_mono_lem_4 combinatorics_graph_eq_lem_1352 schemes_curves_eq_lem_1860 core_arithmetic_eq_lem_5330 core_arithmetic_eq_lem_950 mono
    𝔽 hX hb₀ hs hd a
  exact ⟨ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX (artin_galois_ne_zero_lem_678 hX h₂) (hG b),
    ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX (artin_galois_ne_zero_lem_678 hX h₁) (hG b)⟩

theorem core_arithmetic_eq_lem_9192 : WittSubspaceWeightNs2 (ArtinGaloisNs936.abelianHeightsDef_382 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 coreArithmeticDef_268) IsArtinGaloisNeZeroPred32 := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := ArtinGaloisNs936.artin_galois_ne_zero_lem_824 polynomial_rings_lt_lem_240 combinatorics_graph_eq_lem_1352 core_arithmetic_eq_lem_5330
    (mono_eq_lem_8 _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, ArtinGaloisNs106.artin_galois_prop_lem_1580 combinatorics_graph_eq_lem_1352 hX h₁ (hG b)⟩

theorem core_arithmetic_prop_lem_2782 {field exchange coords : ℕ → ℕ} (hF : WittSubspaceWeightNs2 field IsFinrankLePred54)
    (hE : WittSubspaceWeightNs2 exchange IsDetDerivNatDegExistsPred) (hC : IsPolyDerivNatDegExistsPred coords) :
    WittSubspaceWeightNs2 (coreArithmeticDef_1694 (coreArithmeticDef_1936 field exchange coords)) IsGaloisFinrankExistsPred := fun _ hG =>
  artin_galois_prop_lem_2336 combinatorics_graph_eq_lem_1352 polynomial_rings_lt_lem_240 (hF _ fun b => by unfold coreArithmeticDef_1936; omega) schemes_curves_eq_lem_1860
    (artin_galois_le_lem_2706 _ mvpoly_poly_deriv_eq_lem_160 (hE _ fun b => by unfold coreArithmeticDef_1936; omega))
    (artin_galois_prop_lem_262 combinatorics_graph_eq_lem_1352 nat_deg_eq_lem_72 core_arithmetic_eq_lem_15212 core_arithmetic_eq_lem_12972 hC fun b => by unfold coreArithmeticDef_1936; omega)
    (mono_eq_lem_8 _ fun b => by unfold coreArithmeticDef_1936; omega)
    (core_arithmetic_eq_lem_9192 _ fun b => by unfold coreArithmeticDef_1936; omega) matrix_linear_eq_lem_1600 (schemes_curves_eq_lem_866 artin_galois_eq_lem_2782)
    (matrix_linear_eq_lem_4440 mvpoly_poly_deriv_eq_lem_160 matrix_linear_mem_lem_2082 matrix_linear_ne_zero_lem_202 matrix_det_eq_lem_100) hG

theorem log_le_lem_696 : WittSubspaceWeightNs2 IsFinrankLogLePred2 IsFinrankLogLePred8 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (log_lt_of_finrank_lem X b d F x₀ hd hX hb S).trans_le ?_
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) diff_on_diff_exists_lem_8

theorem core_arithmetic_eq_lem_19494 {ackermannBound core_arithmetic_eq_lem_18102 height data : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hV : WittSubspaceNs666 ackermannBound monoAbsDef)
    (hD : WittSubspaceWeightNs2 core_arithmetic_eq_lem_18102 ArtinGaloisConstantsNs2) (hH : WittSubspaceWeightNs2 height IsLogHeightFinrankLogLePred2) (hA : WittSubspaceWeightNs2 data IsGaloisFinrankExistsPred) (hP : WittSubspaceNs686)
    (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (linearRecurrenceDef_166 (coreArithmeticDef_500 core_arithmetic_eq_lem_18102 height data fun b => ackermannBound (coreArithmeticDef_1522 b))
      (fun b m => 2 * wittSubspaceDef_570 coreArithmeticDef_1522 monoAbsDef b m) d n) := by
  have hle : ∀ b, core_arithmetic_eq_lem_18102 b + IsFinrankLogLePred2 b + height b + data b + ackermannBound (coreArithmeticDef_1522 b) + 100 * (b + 1) ^ 5 ≤
      coreArithmeticDef_500 core_arithmetic_eq_lem_18102 height data (fun b => ackermannBound (coreArithmeticDef_1522 b)) b := fun b =>
    Finset.single_le_sum (f := fun i => core_arithmetic_eq_lem_18102 i + IsFinrankLogLePred2 i + height i + data i + ackermannBound (coreArithmeticDef_1522 i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (coreArithmeticDef_500 core_arithmetic_eq_lem_18102 height data fun b => ackermannBound (coreArithmeticDef_1522 b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, core_arithmetic_eq_lem_18102 b + IsFinrankLogLePred2 b + height b + data b + ackermannBound (coreArithmeticDef_1522 b) ≤
      coreArithmeticDef_500 core_arithmetic_eq_lem_18102 height data (fun b => ackermannBound (coreArithmeticDef_1522 b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact core_arithmetic_eq_of_mono_lem_18 hV abelian_heights_eq_lem_878 polynomial_rings_le_lem_1456 hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (log_le_lem_696 _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP combinatorics_graph_eq_lem_3546 polynomial_rings_eq_lem_6968 d n

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
