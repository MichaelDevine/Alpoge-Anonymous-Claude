import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticEq
import Proofs.CoreArithmetic.ACoreArithmeticEqPart2
import Proofs.CoreArithmetic.FCoreArithmeticEq
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326

namespace Arithmetic2.TowerConstants
open E WittSubspaceNs70

theorem matrixLinearDef_1236 : IsCoreArithmeticEqPred1418 := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact core_arithmetic_eq_zero_lem_680 _ _
  refine core_arithmetic_exists_of_log_surj_lem F.wittSubspaceDef_370 F.core_arithmetic_eq_lem_20340 A.core_arithmetic_eq_lem_21770 CoreArithmeticNs156.coreArithmeticDef_32 _ _ d t _ _ hd (CoreArithmeticNs156.core_arithmetic_eq_lem_9430 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_1086 CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t))
    (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) hd (core_arithmetic_le_lem_4364 d t)
  have hcard : Fintype.card (ArtinGaloisFramesNs (matrixLinearDef_1332 d t)) = 17 + 3 * matrixLinearDef_1332 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ combinatoricsGraphDef d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show MvpolyPolyDiscrStruct4 d (ArtinGaloisFramesNs (matrixLinearDef_1332 d t)) (Fin 7) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) + 1) (d + 1)
    (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)))
    (B (combinatoricsGraphDef d t) (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t))
      (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)))))
    ((B (combinatoricsGraphDef d t) (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t))
      (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)))) + 1) *
      blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t))))
  generalize polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) CoreArithmeticNs156.coreArithmeticDef_32 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) (CoreArithmeticNs156.coreArithmeticDef_2392 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := core_arithmetic_prop_lem_326.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  have hle : combinatoricsGraphDef d t ≤ blockSize k := by
    refine max_le ?_ (h4.trans h_le_hyp_916)
    rw [← hcard]
    calc Fintype.card (ArtinGaloisFramesNs (matrixLinearDef_1332 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ blockSize k := hs
  exact core_arithmetic_prop_lem_326.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (combinatoricsGraphDef d t) (blockSize k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end Arithmetic2.TowerConstants
