import Proofs.CoreArithmetic.CoreArithmeticNs2208CoreArithmetic480Part2
import Proofs.ArtinGalois.CurvesCoreArithmetic2678
import Proofs.CoreArithmetic.AbelianHeightsNs378CoreArithmeticEqPart3

namespace Arithmetic2.CurveBounds
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Corollaries Corollaries.Curves Corollaries.CoreArithmeticNs1128 Polynomial

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

theorem core_arithmetic_eq_lem_25646 : strongBound = fun g => ack 18 (g + 5) := Eq.refl strongBound

theorem computable_eq_lem_890 : degreeBound = jump^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl degreeBound

theorem computable_eq_lem_404 : Computable strongBound := CoreArithmeticNs2208.computable_eq_lem_1282 core_arithmetic_eq_lem_25646

theorem computable_eq_lem_1068 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_abs_eq_lem_8 {G B : ℕ → ℕ} (hB : B = jump^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact linear_recurrence_eq_lem_118 _ ih

theorem computable_eq_lem_606 : degreeBound = jump^[7] linearRecurrenceDef_166 :=
  computable_eq_lem_1068 jump computable_eq_lem_890 CoreArithmeticNs2208.core_arithmetic_eq_lem_6916

theorem computable_eq_lem_130 : Computable degreeBound :=
  computable_abs_eq_lem_8 computable_eq_lem_606 (computable_eq_lem_470 linear_recurrence_eq_lem_118)

theorem core_arithmetic_eq_lem_21040 : CoreArithmeticNs78 5 computableDef_30 strongBound :=
  CoreArithmeticNs2208.core_arithmetic_prop_lem_366 core_arithmetic_eq_lem_25646 (by norm_num)

theorem core_arithmetic_eq_lem_22268 {G B : ℕ → ℕ} (h : CoreArithmeticNs78 5 G B) (fibre : IsWittSubspaceEqPred96 G) : DiscrFinrankLogStruct32 B :=
  (Curves.core_arithmetic_prop_lem_2678 _ _ h).1 fibre

theorem core_arithmetic_eq_lem_23742 : DiscrFinrankLogStruct32 strongBound := core_arithmetic_eq_lem_22268 core_arithmetic_eq_lem_21040 core_arithmetic_eq_lem_14172

structure DegStruct4 (B : ℕ → ℕ) : Prop where
  degree : FinrankNcardStruct2 B
  CombinatoricsGraphNs350 : IsFinrankNcardAbsEqZeroPred B
  core_arithmetic_prop_lem_1290 : Integral.IsFinrankNcardAbsNeZeroPred B
  line : WittSubspaceNs402.CoreArithmeticNs3686 (B 0)
  core_arithmetic_eq_lem_6186 : WittSubspaceNs402.CoreArithmeticNs2032 (B 0)
  val_fld_3122 : AbelianHeightsNs378.IsEuclidNcardExistsPred4 (B 0)

theorem core_arithmetic_eq_lem_24602 {G B : ℕ → ℕ} (hB : B = jump^[7] G) (h : CoreArithmeticNs3170 G) (all : IsCoreArithmeticEqPred762 G) : DegStruct4 B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → CoreArithmeticNs78 k (jump^[i] G) (jump^[n] G) := fun i k n hn => ⟨h.abs_le_lem_2052 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.core_arithmetic_le_lem_2706 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → IsWittSubspaceLePred134 (jump^[n] G) := fun n hn =>
    (core_arithmetic_eq_lem_21792 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves.core_arithmetic_prop_lem_2678 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have h_le_hyp_1694 := (Curves.core_arithmetic_prop_lem_2678 _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have h_eq_hyp_7838 := AbelianHeightsNs378.core_arithmetic_eq_lem_24614 _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨h_le_hyp_1694.1, h_le_hyp_1694.2, (CoreArithmeticNs2208.core_arithmetic_prop_lem_2678 _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, h_eq_hyp_7838.1, h_eq_hyp_7838.2,
    AbelianHeightsNs378.core_arithmetic_prop_lem_3614 (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem core_arithmetic_eq_lem_20108 : DegStruct4 degreeBound :=
  core_arithmetic_eq_lem_24602 computable_eq_lem_606 CoreArithmeticNs2208.core_arithmetic_eq_lem_15828 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408

theorem deg_eq_lem_58 : FinrankNcardStruct2 degreeBound := core_arithmetic_eq_lem_20108.degree

theorem core_arithmetic_eq_lem_9810 : IsFinrankNcardAbsEqZeroPred degreeBound := core_arithmetic_eq_lem_20108.CombinatoricsGraphNs350

theorem core_arithmetic_eq_lem_10886 : Integral.IsFinrankNcardAbsNeZeroPred degreeBound := core_arithmetic_eq_lem_20108.core_arithmetic_prop_lem_1290

theorem core_arithmetic_eq_lem_14638 : WittSubspaceNs402.CoreArithmeticNs3686 (degreeBound 0) := core_arithmetic_eq_lem_20108.line

theorem core_arithmetic_eq_lem_12416 : WittSubspaceNs402.CoreArithmeticNs2032 (degreeBound 0) := core_arithmetic_eq_lem_20108.core_arithmetic_eq_lem_6186

theorem core_arithmetic_eq_lem_5726 : AbelianHeightsNs378.IsEuclidNcardExistsPred4 (degreeBound 0) := core_arithmetic_eq_lem_20108.val_fld_3122

theorem matrix_linear_eq_lem_4390 : NatDegStruct12 := CoreArithmeticNs2208.core_arithmetic_eq_lem_21864.1

theorem matrix_linear_eq_lem_11236 : FinrankSubmoduleStruct4 := CoreArithmeticNs2208.core_arithmetic_eq_lem_21864.2

theorem CoreArithmeticStruct256 (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), MatrixLinearNs232 F K ∧ 2 ≤ genus F K ∧
      IsModel (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.IsNatDegEqPred 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.schemes_curves_eq_lem_818 F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.matrix_linear_eq_lem_5954 (artin_galois_eq_lem_8852 artin_galois_eq_lem_1848 matrix_linear_eq_lem_88) (matrix_linear_eq_lem_11852 matrix_linear_eq_lem_88)
    matrix_linear_eq_lem_88 F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end Arithmetic2.CurveBounds
