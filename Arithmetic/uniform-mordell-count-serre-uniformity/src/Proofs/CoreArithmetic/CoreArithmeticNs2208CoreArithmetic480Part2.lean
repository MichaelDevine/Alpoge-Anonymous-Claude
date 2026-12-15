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

theorem computable_eq_lem_1282 {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem computable_eq_lem_548 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem computable_le_lem_26 {G B : ℕ → ℕ} (hB : B = jump (jump G)) (h : Computable G) : Computable B := by
  subst hB
  exact linear_recurrence_eq_lem_118 _ (linear_recurrence_eq_lem_118 _ h)

theorem core_arithmetic_prop_lem_1734 {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = jump V) (hV : V = V')
    (hV' : V' = jump^[7] G) (good : CoreArithmeticNs3170 V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    CoreArithmeticNs78 k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.jump, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' jump 7, ← Function.iterate_add_apply]
  exact ((abs_le_lem_224 small (k + 8) b).trans (abs_le_lem_322 _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem core_arithmetic_eq_lem_870 : computableDef_30 = jump VojtaEffective.vojtaConst := Eq.refl computableDef_30

theorem core_arithmetic_eq_lem_13564 : VojtaEffective.vojtaConst = vojtaBound E.constantZero blockSize := Eq.refl VojtaEffective.vojtaConst

theorem core_arithmetic_eq_lem_1290 : vojtaBound = fun B s => jump^[7] (baseBound B s) := Eq.refl vojtaBound

theorem core_arithmetic_eq_lem_6916 : linearRecurrenceDef_166 = jump^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl linearRecurrenceDef_166

theorem core_arithmetic_prop_lem_366 {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    CoreArithmeticNs78 k computableDef_30 B :=
  core_arithmetic_prop_lem_1734 combinatorics_graph_le_lem_394 core_arithmetic_eq_lem_870 core_arithmetic_eq_lem_13564 (congrFun (congrFun core_arithmetic_eq_lem_1290 _) _) core_arithmetic_eq_lem_9540 hB hm

theorem core_arithmetic_prop_lem_3354 {V V' B : ℕ → ℕ} (hB : B = jump^[9] fun b => ack (4 * b + 21) (b + 5)) (good : CoreArithmeticNs3170 V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : CoreArithmeticNs3170 B := by
  subst hV
  have h : CoreArithmeticNs3170 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.abs_le_lem_2052 9

theorem core_arithmetic_eq_lem_16416 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs78 1 G (jump G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem core_arithmetic_eq_lem_4830 : coreArithmeticDef_480 = fun g => ack 14 (g + 5) := Eq.refl coreArithmeticDef_480

theorem computable_eq_lem_660 : wittSubspaceDef_300 = jump^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl wittSubspaceDef_300

theorem computable_eq_lem_250 : Computable coreArithmeticDef_480 := computable_eq_lem_1282 core_arithmetic_eq_lem_4830

theorem core_arithmetic_eq_lem_9528 : wittSubspaceDef_300 = jump (jump linearRecurrenceDef_166) := computable_eq_lem_548 jump computable_eq_lem_660 core_arithmetic_eq_lem_6916

theorem computable_eq_lem_1258 : Computable wittSubspaceDef_300 :=
  computable_le_lem_26 core_arithmetic_eq_lem_9528 (computable_eq_lem_470 linear_recurrence_eq_lem_118)

theorem core_arithmetic_eq_lem_6692 : CoreArithmeticNs78 1 computableDef_30 coreArithmeticDef_480 := core_arithmetic_prop_lem_366 core_arithmetic_eq_lem_4830 (by norm_num)

theorem core_arithmetic_eq_lem_15828 : CoreArithmeticNs3170 linearRecurrenceDef_166 :=
  core_arithmetic_prop_lem_3354 core_arithmetic_eq_lem_6916 core_arithmetic_eq_lem_9540 core_arithmetic_eq_lem_13564 combinatorics_graph_le_lem_2446

theorem core_arithmetic_eq_lem_19452 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (all : IsCoreArithmeticEqPred762 G) : IsWittSubspaceLePred134 (jump G) :=
  (core_arithmetic_eq_lem_21792 (core_arithmetic_eq_lem_16416 h)).2 all.1

theorem core_arithmetic_eq_lem_18814 : IsWittSubspaceLePred134 (jump linearRecurrenceDef_166) := core_arithmetic_eq_lem_19452 core_arithmetic_eq_lem_15828 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408

theorem core_arithmetic_prop_lem_2678 : Integral.IsWittSubspaceEqPred988 :=
  Integral.core_arithmetic_prop_lem_822 combinatorics_graph_eq_lem_3114 (artin_galois_eq_lem_8852 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88) (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)
    matrix_linear_eq_lem_88

structure CoreArithmeticStruct158 (B : ℕ → ℕ) : Prop where
  int : Integral.IsPrimeNcardAbsNeZeroPred (B 0)
  coreArithmeticDef_2430 : Integral.DiscrFinrankLogStruct10 B
  core_arithmetic_prop_lem_1290 : Integral.IsCoprimeNcardCoeffLePred B
  field : Integral.DiscrFinrankLogStruct4 B

theorem core_arithmetic_eq_lem_13792 {G B : ℕ → ℕ} (h : CoreArithmeticNs78 1 G B) (fibre : IsWittSubspaceEqPred96 G) : CoreArithmeticStruct158 B := by
  obtain ⟨a, b, c⟩ := (core_arithmetic_prop_lem_2678 _ _ h).1 fibre
  refine ⟨a, b, c, Integral.core_arithmetic_prop_lem_1182 combinatorics_graph_eq_lem_3114 _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.core_arithmetic_le_lem_926 (by norm_num) n).trans this

theorem tendsto_norm_exists_lem : CoreArithmeticStruct158 coreArithmeticDef_480 := core_arithmetic_eq_lem_13792 core_arithmetic_eq_lem_6692 core_arithmetic_eq_lem_14172

theorem core_arithmetic_eq_lem_9940 : Integral.IsPrimeNcardAbsNeZeroPred (coreArithmeticDef_480 0) := tendsto_norm_exists_lem.int

theorem core_arithmetic_eq_lem_10154 : CoreArithmeticNs462.CoreArithmeticNs1134 (coreArithmeticDef_480 0) :=
  CoreArithmeticNs462.ncard_eq_lem_30 core_arithmetic_eq_lem_9940

theorem core_arithmetic_eq_lem_25062 : Integral.DiscrFinrankLogStruct10 coreArithmeticDef_480 := tendsto_norm_exists_lem.coreArithmeticDef_2430

theorem core_arithmetic_prop_lem_1290 : Integral.IsCoprimeNcardCoeffLePred coreArithmeticDef_480 := tendsto_norm_exists_lem.core_arithmetic_prop_lem_1290

theorem core_arithmetic_eq_lem_24320 : Integral.DiscrFinrankLogStruct4 coreArithmeticDef_480 := tendsto_norm_exists_lem.field

theorem core_arithmetic_prop_lem_3256 {G B : ℕ → ℕ} (hB : B = jump (jump G)) (h : CoreArithmeticNs3170 G) (fibre : IsWittSubspaceLePred134 (jump G)) :
    Integral.FinrankNcardStruct B := by
  subst hB
  exact (core_arithmetic_prop_lem_2678 _ _ (core_arithmetic_eq_lem_16416 h.jump)).2.1 fibre

theorem core_arithmetic_eq_lem_20710 : Integral.FinrankNcardStruct wittSubspaceDef_300 :=
  core_arithmetic_prop_lem_3256 core_arithmetic_eq_lem_9528 core_arithmetic_eq_lem_15828 core_arithmetic_eq_lem_18814

theorem core_arithmetic_eq_lem_21864 : NatDegStruct12 ∧ FinrankSubmoduleStruct4 :=
  matrix_linear_eq_lem_8142 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88 (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)

end Arithmetic2.CoreArithmeticNs2208
