import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients

namespace Arithmetic2.PointBounds.CoreArithmeticNs844
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612

private theorem core_arithmetic_le_lem_3676 (val_fld_5846 : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : artinGaloisDef_10 B F ≤ artinGaloisDef_10 B' F := by
  obtain ⟨-, hL⟩ := val_fld_5846 F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem core_arithmetic_le_lem_6176 (val_fld_5846 : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ artinGaloisDef_10 B F := by
  obtain ⟨-, hL⟩ := val_fld_5846 F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem core_arithmetic_le_lem_2824 (val_fld_5846 : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * artinGaloisDef_10 B F ≤ artinGaloisDef_10 (c * B) F := by
  obtain ⟨-, hL⟩ := val_fld_5846 F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, h_eq_hyp_5226, -⟩ := hL (c * B)
  rw [hB, h_eq_hyp_5226, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem core_arithmetic_le_lem_4126 (val_fld_5846 : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * artinGaloisDef_10 a F + (m + 2) * R ≤ artinGaloisDef_10 b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * artinGaloisDef_10 a F ≤ artinGaloisDef_10 s F :=
    (core_arithmetic_le_lem_2824 val_fld_5846 F a m).trans (core_arithmetic_le_lem_3676 val_fld_5846 F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ artinGaloisDef_10 s F := by
    have := core_arithmetic_le_lem_6176 val_fld_5846 F ((m + 2) * R)
    push_cast at this
    exact this.trans (core_arithmetic_le_lem_3676 val_fld_5846 F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * artinGaloisDef_10 s F ≤ artinGaloisDef_10 b F :=
    (core_arithmetic_le_lem_2824 val_fld_5846 F s 2).trans (core_arithmetic_le_lem_3676 val_fld_5846 F h)
  push_cast at h3
  linarith

theorem witt_subspace_le_lem_496 (val_fld_5846 : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ artinGaloisDef_10 B F :=
  (Nat.cast_nonneg B).trans (core_arithmetic_le_lem_6176 val_fld_5846 F B)

end Arithmetic2.PointBounds.CoreArithmeticNs844
