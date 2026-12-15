import Proofs.CoreArithmetic.CoreArithmeticNs258AbsLe322
import Proofs.MatrixLinear.CurvesLinIndep78
import Proofs.ArtinGalois.CurvesArtinGalois2004
import Proofs.ArtinGalois.CurvesArtinGaloisSubmodule
import Proofs.ArtinGalois.CurvesPolynomialRingsEq
import Proofs.ArtinGalois.CurvesCoreArithmetic2678
import Proofs.CombinatoricsGraph.CurvesInfPlaceFin
import Proofs.CoreArithmetic.AbelianHeightsNs378CoreArithmeticEqPart3
import Proofs.CoreArithmetic.IntegralCoreArithmetic3476
import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmeticEqPart3
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs258
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Corollaries Corollaries.Curves Corollaries.CoreArithmeticNs1128

structure CoreArithmeticNs2632 (A B C : ℕ → ℕ) : Prop where
  val_fld_2408 : Integral.FinrankNcardStruct A
  degree : FinrankNcardStruct2 B
  CombinatoricsGraphNs350 : IsFinrankNcardAbsEqZeroPred B
  core_arithmetic_prop_lem_1290 : Integral.IsFinrankNcardAbsNeZeroPred C
  line : WittSubspaceNs402.CoreArithmeticNs3686 (C 0)
  core_arithmetic_eq_lem_6186 : WittSubspaceNs402.CoreArithmeticNs2032 (C 0)
  val_fld_3122 : AbelianHeightsNs378.IsEuclidNcardExistsPred4 (C 0)

theorem core_arithmetic_prop_lem_190 {G A B C : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (frames : IsMvpolyPolyInfPlaceLePred G G) (hA : CoreArithmeticNs78 1 (jump^[1] G) A)
    (hB : CoreArithmeticNs78 5 (jump^[1] G) B) (hC : CoreArithmeticNs78 (0 + 1) (jump^[6] G) C) : CoreArithmeticNs2632 A B C := by
  have integral : Integral.IsWittSubspaceEqPred988 := Integral.core_arithmetic_prop_lem_822 combinatorics_graph_eq_lem_3114
    (artin_galois_eq_lem_8852 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88) (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88) matrix_linear_eq_lem_88
  have up : ∀ i k n, k + i ≤ n → CoreArithmeticNs78 k (jump^[i] G) (jump^[n] G) := fun i k n hn => ⟨h.abs_le_lem_2052 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.core_arithmetic_le_lem_2706 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → IsWittSubspaceLePred134 (jump^[n] G) := fun n hn =>
    (core_arithmetic_eq_lem_21792 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves.core_arithmetic_prop_lem_2678 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (Curves.core_arithmetic_prop_lem_2678 _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := AbelianHeightsNs378.core_arithmetic_eq_lem_24614 _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    AbelianHeightsNs378.core_arithmetic_prop_lem_3614 hC.lift f₆ c₆.1 c₆.2⟩

theorem core_arithmetic_eq_lem_22174 : CoreArithmeticNs2632 (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  core_arithmetic_prop_lem_190 core_arithmetic_le_lem_6798 V.SharpForm.core_arithmetic_eq_lem_7970.1 (core_arithmetic_eq_lem_14258 core_arithmetic_le_lem_6798 core_arithmetic_le_lem_6160 1 1 rfl)
    (core_arithmetic_eq_lem_14258 core_arithmetic_le_lem_6798 core_arithmetic_le_lem_6160 5 1 rfl) (core_arithmetic_eq_lem_14258 core_arithmetic_le_lem_6798 core_arithmetic_le_lem_6160 (0 + 1) 6 rfl)

theorem deg_eq_lem_58 : FinrankNcardStruct2 fun g => ack 11 (g + 5) := core_arithmetic_eq_lem_22174.degree

theorem core_arithmetic_eq_lem_9810 : IsFinrankNcardAbsEqZeroPred fun g => ack 11 (g + 5) := core_arithmetic_eq_lem_22174.CombinatoricsGraphNs350

theorem core_arithmetic_eq_lem_20710 : Integral.FinrankNcardStruct fun g => ack 7 (g + 5) := core_arithmetic_eq_lem_22174.val_fld_2408

theorem core_arithmetic_eq_lem_10886 : Integral.IsFinrankNcardAbsNeZeroPred fun g => ack 12 (g + 5) := core_arithmetic_eq_lem_22174.core_arithmetic_prop_lem_1290

theorem core_arithmetic_eq_lem_14638 : WittSubspaceNs402.CoreArithmeticNs3686 (ack 12 5) := by
  have h := core_arithmetic_eq_lem_22174.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem core_arithmetic_eq_lem_12416 : WittSubspaceNs402.CoreArithmeticNs2032 (ack 12 5) := by
  have h := core_arithmetic_eq_lem_22174.core_arithmetic_eq_lem_6186
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem core_arithmetic_eq_lem_5726 : AbelianHeightsNs378.IsEuclidNcardExistsPred4 (ack 12 5) := by
  have h := core_arithmetic_eq_lem_22174.val_fld_3122
  beta_reduce at h
  rwa [Nat.zero_add] at h

end Arithmetic2.CoreArithmeticNs258
