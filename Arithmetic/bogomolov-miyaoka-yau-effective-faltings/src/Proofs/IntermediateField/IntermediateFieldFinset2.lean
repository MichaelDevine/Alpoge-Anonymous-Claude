import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs4174

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def aux_sym_3969 (Y : AuxNs400 L K) (z : K) (hz : z ≠ 0) : AuxNs400 L K where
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
  intermediate_field_fld_3 := by
    rw [eq_top_iff, ← Y.intermediate_field_fld_3]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem aux_eq_lem_2377 (Y : AuxNs400 L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (aux_sym_3969 Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem aux_eq_lem_5349 (Y : AuxNs400 L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (aux_sym_3969 Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem aux_le_lem_10193 (Y : AuxNs400 L K) (z : K) (hz : z ≠ 0) (j : Fin ((aux_sym_3969 Y z hz).M + 1)) :
    ∃ b, Y.aux_sym_7565 b ≤ (aux_sym_3969 Y z hz).aux_sym_7565 j ∧
      (z ∈ (aux_sym_3969 Y z hz).aux_sym_7565 j ∨ z⁻¹ ∈ (aux_sym_3969 Y z hz).aux_sym_7565 j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.aux_sym_7565 b ≤ (aux_sym_3969 Y z hz).aux_sym_7565 j ∧
      (z ∈ (aux_sym_3969 Y z hz).aux_sym_7565 j ∨ z⁻¹ ∈ (aux_sym_3969 Y z hz).aux_sym_7565 j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [aux_eq_lem_2377]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [aux_eq_lem_2377, aux_eq_lem_5349]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [aux_eq_lem_5349]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [aux_eq_lem_2377, aux_eq_lem_5349]
      field_simp

end AuxNs4174

theorem AuxNs4174 : AuxNs304 := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', aux_sym_3171, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', aux_sym_3171, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨AuxNs4174.aux_sym_3969 Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := AuxNs4174.aux_le_lem_10193 Y' a h0 j
        obtain ⟨b, hb⟩ := aux_sym_3171 b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := AuxNs4174.aux_le_lem_10193 Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end aux_sym_5167.AuxNs4562
