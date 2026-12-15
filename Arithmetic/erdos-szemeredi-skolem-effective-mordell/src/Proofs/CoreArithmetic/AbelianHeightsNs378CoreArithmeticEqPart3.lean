module
public import Proofs.CoreArithmetic.AbelianHeightsNs378CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.AbelianHeightsNs378CoreArithmetic2038
public import Proofs.AbelianHeights.AbelianHeightsNs378SumLe726
public import Proofs.WittSubspace.AbelianHeightsNs378FinPlaceIdeal
public import Proofs.MatrixLinear.AbelianHeightsNs378SuppCoeffMem
public import Proofs.CoreArithmetic.AbelianHeightsNs378AbsEq1296
public import Proofs.PolynomialRings.AbelianHeightsNs378PolynomialRingsNe
public import Proofs.SchemesCurves.AbelianHeightsNs378ValuationLt20
public import Proofs.MatrixLinear.AbelianHeightsNs378LinIndep50
public import Proofs.ArtinGalois.AbelianHeightsNs378ArtinGaloisEqPart3

public section

namespace Corollaries.AbelianHeightsNs378

open Corollaries.ArtinGaloisNs490 Corollaries.Curves Corollaries.CoreArithmeticNs1128 Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_14216 : IsAbelianHeightsLtPred14 :=
  abelian_heights_le_lem_474 matrix_linear_eq_lem_7972 witt_subspace_eq_lem_1908

theorem core_arithmetic_eq_lem_21470 (G : ℕ → ℕ) (h : IsFinrankNcardAbsEqZeroPred G) : IsNcardNatDegLePred (G 7) :=
  nat_deg_lt_lem_8 artin_galois_eq_lem_610
    (matrix_linear_eq_lem_8958 ArtinGaloisNs2776.artin_galois_eq_lem_1848 core_arithmetic_eq_lem_21694 artin_galois_eq_lem_4410
      schemes_curves_exists_lem_78) G h

theorem CoreArithmeticNs3686.core_arithmetic_prop_lem_3614 {N B : ℕ} (h : CoreArithmeticNs3686 N)
    (hB : IsNcardNatDegLePred B) : IsEuclidNcardExistsPred4 (N + (B + 8) + 4) :=
  abs_eq_lem_1296 N (B + 8) h (core_arithmetic_eq_lem_8732 (B + 1)
    (ncard_lt_lem B (linear_recurrence_eq_lem_482 B hB)))

theorem core_arithmetic_exists_lem_1220 (hP : IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684) (hH : IsPolyFinrankNcardExistsPred)
    (hU : IsFinrankNcardExistsPred4) : ∃ N, IsEuclidNcardExistsPred4 N := by
  obtain ⟨N, hN⟩ := (core_arithmetic_eq_lem_20554 hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, CoreArithmeticNs3686.core_arithmetic_prop_lem_3614 (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem core_arithmetic_prop_of_mono_lem_6 {G : ℕ → ℕ} (hG : Monotone G) (hF : IsWittSubspaceLePred134 G)
    (hD : FinrankNcardStruct2 G) (hP : IsFinrankNcardAbsEqZeroPred G) :
    CoreArithmeticNs3686 (abelianHeightsDef_324 G) ∧ CoreArithmeticNs2032 (abelianHeightsDef_324 G + 7) :=
  core_arithmetic_prop_lem_1236.core_arithmetic_prop_of_mono_lem_6 core_arithmetic_eq_lem_14216 core_arithmetic_eq_lem_21470 hG hF hD hP

theorem core_arithmetic_prop_lem_44 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : IsWittSubspaceLePred134 G)
    (hD : FinrankNcardStruct2 G) (hP : IsFinrankNcardAbsEqZeroPred G) :
    WittSubspaceNs402.CoreArithmeticNs3686 (G' 0) ∧ WittSubspaceNs402.CoreArithmeticNs2032 (G' 0) :=
  core_arithmetic_prop_lem_1236.core_arithmetic_prop_lem_44 core_arithmetic_eq_lem_14216 core_arithmetic_eq_lem_21470 hL hF hD hP

theorem core_arithmetic_eq_lem_24614 : WittSubspaceNs402.IsWittSubspaceEqPred988 :=
  core_arithmetic_prop_lem_1236.core_arithmetic_prop_lem_2678 core_arithmetic_eq_lem_14216 core_arithmetic_eq_lem_21470

theorem core_arithmetic_prop_lem_3614 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : IsWittSubspaceLePred134 G)
    (hD : FinrankNcardStruct2 G) (hP : IsFinrankNcardAbsEqZeroPred G) : IsEuclidNcardExistsPred4 (G' 0) := by
  have key := (core_arithmetic_prop_of_mono_lem_6 hL.1.1 hF hD hP).1.core_arithmetic_prop_lem_3614 (core_arithmetic_eq_lem_21470 G hP)
  have h₁ := core_arithmetic_le_lem_3322 hL.1
  have h₂ := (hL.1.up (hL.1.log_le_lem_14 h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ abelianHeightsDef_324 G := by
    rw [abelianHeightsDef_324, abelianHeightsDef_820]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end Corollaries.AbelianHeightsNs378
