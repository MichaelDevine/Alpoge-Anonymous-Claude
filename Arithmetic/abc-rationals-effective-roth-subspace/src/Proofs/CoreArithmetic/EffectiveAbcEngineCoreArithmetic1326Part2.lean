import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic850Part2
import Proofs.MatrixLinear.CoreArithmeticNs1312WittSubspaceMem
import Proofs.PolynomialRings.ExplicitBoundsPolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceComplexNsWittSubspaceInf
import Proofs.CoreArithmetic.MatrixLinearNs2016CoreArithmeticEq

namespace Arithmetic2.EffectiveAbcEngine
open WittSubspaceNs392

def coreArithmeticDef_1326 (d t : ℕ) : ℕ := (17 + 3 * WittSubspaceNs70.matrixLinearDef_1332 d t ^ 2) * d
def coreArithmeticDef_2746 (d t : ℕ) : ℕ := ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 (polynomialRingsDef_1122 4 wittSubspaceDef_748 wittMvpolyPolyDef_88 d t)
def coreArithmeticDef_832 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (coreArithmeticDef_1326 d t) (d + 1) (wittSubspaceDef_748 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t) + 1) (coreArithmeticDef_2746 d t)
def coreArithmeticDef_922 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  WittSubspaceNs70.coreArithmeticDef_1432 ExplicitBounds.WittSubspaceComplexNs.wittSubspaceDef_410 d t (coreArithmeticDef_832 B d t) ((coreArithmeticDef_832 B d t + 1) * coreArithmeticDef_2746 d t)

def IsCoreArithmeticLePred176 : Prop := ∀ d t : ℕ, coreArithmeticDef_922 (coreArithmeticDef_2280 coreArithmeticDef_850) d t ≤ AbcStatement.tower 2 (2500 * 2 ^ d * (t + 2))

theorem core_arithmetic_prop_lem_1098 (hc : IsMvpolyPolyCardExistsPred34 4 wittSubspaceDef_748 wittMvpolyPolyDef_88) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 B)
    (d t : ℕ) : AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_922 B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact core_arithmetic_eq_zero_lem_680 _ _
  refine WittSubspaceNs70.core_arithmetic_exists_of_log_surj_lem ExplicitBounds.WittSubspaceComplexNs.wittSubspaceDef_410 ExplicitBounds.WittSubspaceComplexNs.finrank_le_lem_300 ExplicitBounds.CoreArithmeticNs1312.core_arithmetic_eq_lem_21770 4 _ _ d t _ _ hd (hc (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_1086 4 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t) (wittSubspaceDef_748 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t)) (wittMvpolyPolyDef_88 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t)) hd (core_arithmetic_le_lem_4364 d t)
  have hcard : Fintype.card (WittSubspaceNs70.ArtinGaloisFramesNs (WittSubspaceNs70.matrixLinearDef_1332 d t)) = 17 + 3 * WittSubspaceNs70.matrixLinearDef_1332 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ coreArithmeticDef_1326 d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ coreArithmeticDef_1326 d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold coreArithmeticDef_832 coreArithmeticDef_2746 polynomialRingsDef_1122
  generalize WittSubspaceNs70.polynomial_rings_eq_lem_3802 d (WittSubspaceNs70.matrixLinearDef_1332 d t) 4 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t) (wittSubspaceDef_748 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t)) (wittMvpolyPolyDef_88 (WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := ExplicitBounds.MatrixLinearNs2016.core_arithmetic_eq_lem_16612.1 k
  have h_le_hyp_916 : k ≤ ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 k := le_trans (by nlinarith) hs
  have hle : coreArithmeticDef_1326 d t ≤ ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 k := by
    unfold coreArithmeticDef_1326
    rw [← hcard]
    calc Fintype.card (WittSubspaceNs70.ArtinGaloisFramesNs (WittSubspaceNs70.matrixLinearDef_1332 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 k := hs
  exact ExplicitBounds.MatrixLinearNs2016.core_arithmetic_eq_lem_16612.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (coreArithmeticDef_1326 d t) (ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans h_le_hyp_916) (h3.trans h_le_hyp_916))

end Arithmetic2.EffectiveAbcEngine
