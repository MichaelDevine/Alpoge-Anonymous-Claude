import Proofs.CoreArithmetic.CoreArithmeticNs1712CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1128Computable30
import Proofs.CoreArithmetic.IntegralCoreArithmetic3476
import Proofs.CoreArithmetic.CoreArithmeticNs462CoreArithmeticNs1134
import Proofs.CombinatoricsGraph.CurvesInfPlaceFin
import Proofs.ArtinGalois.CurvesArtinGalois2004
import Proofs.ArtinGalois.CurvesPolynomialRingsEq
import Proofs.ArtinGalois.CurvesArtinGaloisSubmodule
import Proofs.MatrixLinear.CurvesLinIndep78
import Proofs.MatrixLinear.CurvesArtinGaloisMem

namespace Arithmetic2.CoreArithmeticNs2208
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Corollaries Corollaries.Curves Corollaries.CoreArithmeticNs1128

def coreArithmeticDef_480 (g : ℕ) : ℕ := ack 14 (g + 5)

def wittSubspaceDef_300 : ℕ → ℕ := jump^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computable_eq_lem_250 : Computable coreArithmeticDef_480 :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem core_arithmetic_eq_lem_9528 : wittSubspaceDef_300 = jump (jump linearRecurrenceDef_166) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [wittSubspaceDef_300, linearRecurrenceDef_166, h]

theorem computable_eq_lem_1258 : Computable wittSubspaceDef_300 := by
  rw [core_arithmetic_eq_lem_9528]
  exact linear_recurrence_eq_lem_118 _ (linear_recurrence_eq_lem_118 _ (computable_eq_lem_470 linear_recurrence_eq_lem_118))

private theorem core_arithmetic_le_lem_148 {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem core_arithmetic_le_lem_5298 (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    jump^[1] (jump (jump^[7] G)) b ≤ (ack 13)^[5] b := by
  have h_eq_hyp_32 := abs_le_lem_224 hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at h_eq_hyp_32
  rw [core_arithmetic_le_lem_148]
  exact h_eq_hyp_32

private theorem core_arithmetic_le_lem_3384 : computableDef_30 = jump (jump^[7] (baseBound E.constantZero blockSize)) := rfl

private theorem core_arithmetic_le_lem_550 (b : ℕ) : jump^[1] computableDef_30 b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => jump^[1] F b) core_arithmetic_le_lem_3384)).trans
    (core_arithmetic_le_lem_5298 (baseBound E.constantZero blockSize) combinatorics_graph_le_lem_394 b)

theorem core_arithmetic_eq_lem_6692 : CoreArithmeticNs78 1 computableDef_30 coreArithmeticDef_480 := by
  have hG : CoreArithmeticNs3170 computableDef_30 := by
    rw [computableDef_30]
    exact core_arithmetic_eq_lem_9540.jump
  refine ⟨hG, fun b => ?_⟩
  have hA := abs_le_lem_322 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [coreArithmeticDef_480]
  exact (core_arithmetic_le_lem_550 b).trans hA

theorem core_arithmetic_eq_lem_15828 : CoreArithmeticNs3170 linearRecurrenceDef_166 := by
  have h : CoreArithmeticNs3170 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((core_arithmetic_eq_lem_9540.2 b).trans (combinatorics_graph_le_lem_2446 b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [linearRecurrenceDef_166]
  exact h.abs_le_lem_2052 9

theorem core_arithmetic_eq_lem_16416 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs78 1 G (jump G) := ⟨h, fun _ => le_rfl⟩

theorem core_arithmetic_eq_lem_18814 : IsWittSubspaceLePred134 (jump linearRecurrenceDef_166) :=
  (core_arithmetic_eq_lem_21792 (core_arithmetic_eq_lem_16416 core_arithmetic_eq_lem_15828)).2 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408.1

theorem core_arithmetic_prop_lem_2678 : Integral.IsWittSubspaceEqPred988 :=
  Integral.core_arithmetic_prop_lem_822 combinatorics_graph_eq_lem_3114 (artin_galois_eq_lem_8852 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88) (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)
    matrix_linear_eq_lem_88

theorem core_arithmetic_eq_lem_9940 : Integral.IsPrimeNcardAbsNeZeroPred (coreArithmeticDef_480 0) := ((core_arithmetic_prop_lem_2678 _ _ core_arithmetic_eq_lem_6692).1 core_arithmetic_eq_lem_14172).1

theorem core_arithmetic_eq_lem_10154 : CoreArithmeticNs462.CoreArithmeticNs1134 (coreArithmeticDef_480 0) :=
  CoreArithmeticNs462.ncard_eq_lem_30 core_arithmetic_eq_lem_9940

theorem core_arithmetic_eq_lem_25062 : Integral.DiscrFinrankLogStruct10 coreArithmeticDef_480 :=
  ((core_arithmetic_prop_lem_2678 _ _ core_arithmetic_eq_lem_6692).1 core_arithmetic_eq_lem_14172).2.1

theorem core_arithmetic_prop_lem_1290 : Integral.IsCoprimeNcardCoeffLePred coreArithmeticDef_480 := ((core_arithmetic_prop_lem_2678 _ _ core_arithmetic_eq_lem_6692).1 core_arithmetic_eq_lem_14172).2.2

theorem core_arithmetic_eq_lem_24320 : Integral.DiscrFinrankLogStruct4 coreArithmeticDef_480 :=
  Integral.core_arithmetic_prop_lem_1182 combinatorics_graph_eq_lem_3114 _ _ core_arithmetic_eq_lem_6692.1
    (fun b => (core_arithmetic_eq_lem_6692.1.core_arithmetic_le_lem_926 (by norm_num) b).trans
      (by have h := core_arithmetic_eq_lem_6692.2 b; rwa [Function.iterate_one] at h)) core_arithmetic_eq_lem_14172

theorem core_arithmetic_eq_lem_20710 : Integral.FinrankNcardStruct wittSubspaceDef_300 := by
  rw [core_arithmetic_eq_lem_9528]
  exact (core_arithmetic_prop_lem_2678 _ _ (core_arithmetic_eq_lem_16416 core_arithmetic_eq_lem_15828.jump)).2.1 core_arithmetic_eq_lem_18814

theorem core_arithmetic_eq_lem_21864 : NatDegStruct12 ∧ FinrankSubmoduleStruct4 :=
  matrix_linear_eq_lem_8142 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88 (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)

end Arithmetic2.CoreArithmeticNs2208
