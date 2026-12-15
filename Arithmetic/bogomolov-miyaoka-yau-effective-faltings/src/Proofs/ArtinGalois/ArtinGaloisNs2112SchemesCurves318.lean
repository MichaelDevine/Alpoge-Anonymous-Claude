import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs594

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def schemesCurvesDef_318 (Y : ArtinGaloisNs80 L K) (z : K) (hz : z ≠ 0) : ArtinGaloisNs80 L K where
  M := Y.M + 1 + Y.M
  x := Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x fun i => Y.x i * z
  x_zero := by
    have h : (0 : Fin (Y.M + 1 + (Y.M + 1))) = Fin.castAdd (Y.M + 1) (0 : Fin (Y.M + 1)) := rfl
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) 0 = 1
    rw [h, Fin.append_left, Y.x_zero]
  x_ne := by
    intro j
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) j ≠ 0
    refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
      (motive := fun j => Fin.append Y.x (fun i => Y.x i * z) j ≠ 0) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Y.x_ne i
    · rw [Fin.append_right]; exact mul_ne_zero (Y.x_ne i) hz
  adjoin_x := by
    rw [eq_top_iff, ← Y.adjoin_x]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem artin_galois_eq_lem_1366 (Y : ArtinGaloisNs80 L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (schemesCurvesDef_318 Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem artin_galois_eq_lem_3272 (Y : ArtinGaloisNs80 L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (schemesCurvesDef_318 Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem artin_galois_exists_lem_986 (Y : ArtinGaloisNs80 L K) (z : K) (hz : z ≠ 0) (j : Fin ((schemesCurvesDef_318 Y z hz).M + 1)) :
    ∃ b, Y.artin_galois_eq_lem_7100 b ≤ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j ∧
      (z ∈ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j ∨ z⁻¹ ∈ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.artin_galois_eq_lem_7100 b ≤ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j ∧
      (z ∈ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j ∨ z⁻¹ ∈ (schemesCurvesDef_318 Y z hz).artin_galois_eq_lem_7100 j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [artin_galois_eq_lem_1366]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [artin_galois_eq_lem_1366, artin_galois_eq_lem_3272]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [artin_galois_eq_lem_3272]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [artin_galois_eq_lem_1366, artin_galois_eq_lem_3272]
      field_simp

end SchemesCurvesNs594

theorem SchemesCurvesNs594 : CoreArithmeticNs154 := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', val_fld_1804, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', val_fld_1804, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨SchemesCurvesNs594.schemesCurvesDef_318 Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := SchemesCurvesNs594.artin_galois_exists_lem_986 Y' a h0 j
        obtain ⟨b, hb⟩ := val_fld_1804 b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := SchemesCurvesNs594.artin_galois_exists_lem_986 Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end Arithmetic2.ArtinGaloisNs2112
