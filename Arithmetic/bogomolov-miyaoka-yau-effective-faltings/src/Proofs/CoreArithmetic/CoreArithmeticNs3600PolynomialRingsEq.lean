import Proofs.ArtinGalois.LogCotangentMvpolyPolyAbs
import Proofs.CoreArithmetic.AbelianSettingCoreArithmeticEqPart6
import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322

namespace Arithmetic2.CoreArithmeticNs3600

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent

theorem polynomial_rings_eq_lem_4394 (j b : ℕ) : Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5) := by
  have core_arithmetic_eq_lem_15176 : vojtaConst = Arithmetic2.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  rw [core_arithmetic_eq_lem_15176, ← Function.iterate_add_apply]
  refine (abs_le_lem_224 combinatorics_graph_le_lem_394 _ b).trans ((abs_le_lem_322 _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem core_arithmetic_eq_lem_14258 (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    CoreArithmeticNs78 1 (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst) fun b => ack j (b + 5) :=
  ⟨(abs_le_lem_2052 i (i + 1) i.lt_succ_self).1, fun b => ((abs_le_lem_2052 i (i + 1) i.lt_succ_self).2 b).trans
    ((polynomial_rings_eq_lem_4394 (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure WittSubspaceNs1034 : Prop where
  frobenius : IsArtinGaloisEqPred1348
  torsion : IsArtinGaloisEqPred1532
  good : IsArtinGaloisEqPred800
  place : IsArtinGaloisEqPred1044
  retraction : IsArtinGaloisEqPred228
  conjugate : IsArtinGaloisEqPred1580
  IsComplexAnalyticExistsPred20 : IsArtinGaloisEqPred1098
  val_fld_756 : IsArtinGaloisEqPred630

variable (s : WittSubspaceNs1034)
include s

theorem core_arithmetic_lt_lem_482 (j : ℕ) (h : 5 < j := by norm_num) : IsArtinGaloisExistsPred456 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  s.torsion _ _ _ (abs_le_lem_2052 4 5) (abs_le_lem_2052 5 j h) (core_arithmetic_eq_lem_14920 4) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4))
    (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)) (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794)

theorem core_arithmetic_eq_lem_4588 (j : ℕ) (h : 6 < j := by norm_num) : IsArtinGaloisExistsPred174 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  s.good _ _ (abs_le_lem_2052 6 j h) (core_arithmetic_eq_lem_14920 6) (core_arithmetic_lt_lem_482 s 6)

theorem core_arithmetic_eq_lem_17904 : IsPolyFinrankCardExistsPred (Arithmetic2.V.EffectiveForm.jump^[8] vojtaConst) :=
  s.conjugate polynomial_rings_eq_lem_5018 polynomial_rings_eq_lem_7156 abs_eq_lem_544 _ _ (abs_le_lem_2052 7 8) (core_arithmetic_eq_lem_14920 7)
    (s.frobenius artin_galois_eq_lem_1202 matrix_linear_eq_lem_12446 artin_galois_eq_lem_730 polynomial_rings_eq_lem_5018 _ _ (abs_le_lem_2052 1 7)
      (polynomial_rings_le_lem_1264 artin_galois_eq_lem_1202 _ _ (core_arithmetic_eq_lem_17380 1)))
    (core_arithmetic_lt_lem_482 s 7) (core_arithmetic_eq_lem_4588 s 7) (s.place _ _ (abs_le_lem_2052 2 7) (artin_galois_le_lem_3242 _ _ (abs_le_lem_2052 1 2)))
    (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 7) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794)
    (s.retraction _ _ (abs_le_lem_2052 3 7) (core_arithmetic_eq_lem_14920 3) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 3))
      (artin_galois_eq_lem_6512 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2))) core_arithmetic_eq_lem_20794)

omit s in
theorem core_arithmetic_eq_lem_17862 : IsPolyNeZeroPred2 (Arithmetic2.V.EffectiveForm.jump^[8] vojtaConst) :=
  polynomial_rings_iff_lem_206 matrix_linear_eq_lem_8852 artin_galois_eq_lem_4428 _ _ _ (abs_le_lem_2052 4 5) (abs_le_lem_2052 5 8) (core_arithmetic_eq_lem_14920 4)
    (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4)) (schemes_curves_eq_lem_3234 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1) (matrix_linear_eq_lem_6808 1 (by norm_num)))
    (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794) (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (linear_recurrence_eq_lem_374 _ _ (abs_le_lem_2052 1 4))

theorem core_arithmetic_eq_lem_23928 {A : ℕ → ℕ} (h : CoreArithmeticNs78 1 (Arithmetic2.V.EffectiveForm.jump^[10] vojtaConst) A) : IsMvpolyPolyCardNeZeroPred A :=
  s.val_fld_756 polynomial_rings_eq_lem_5018 _ _ _ (abs_le_lem_2052 9 10) h (core_arithmetic_eq_lem_14920 9) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 9 10) (core_arithmetic_eq_lem_14920 9))
    (polynomial_rings_eq_lem_1618 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 1 9).1 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 9) (core_arithmetic_eq_lem_14920 1)))
    (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 9) (core_arithmetic_eq_lem_14920 1))
    (polynomial_rings_eq_lem_4804 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 3 9) (core_arithmetic_eq_lem_14920 3)
      (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 3) (core_arithmetic_eq_lem_14920 1))
      (polynomial_rings_eq_lem_4780 matrix_linear_eq_lem_4332 matrix_linear_eq_lem_8852 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2))) core_arithmetic_eq_lem_20794)
    (s.IsComplexAnalyticExistsPred20 _ _ (abs_le_lem_2052 8 9) (core_arithmetic_eq_lem_17904 s) core_arithmetic_eq_lem_17862)
    (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 9) (core_arithmetic_eq_lem_14920 1)) (core_arithmetic_eq_lem_7424 9 (by norm_num))
    (artin_galois_eq_lem_4750 _ _ (abs_le_lem_2052 1 9) (core_arithmetic_eq_lem_14920 1)) (core_arithmetic_eq_lem_4588 s 9) (witt_subspace_eq_lem_2490 _ _ (abs_le_lem_2052 1 9) (core_arithmetic_eq_lem_14920 1))
    (core_arithmetic_eq_lem_2240 _ _ (abs_le_lem_2052 1 9))

end Arithmetic2.CoreArithmeticNs3600
