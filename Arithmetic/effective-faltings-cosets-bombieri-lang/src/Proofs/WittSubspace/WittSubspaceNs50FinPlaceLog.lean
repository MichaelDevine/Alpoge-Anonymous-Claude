module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement

namespace WittSubspaceNs720

variable {F : Type} [Field F] [NumberField F]

theorem fin_place_log_height_le_of_inf_place_lem (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have h_abs_hyp_36 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F, w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem log_height_log_le_of_inf_place_lem_2 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := fin_place_log_height_le_of_inf_place_lem x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := fin_place_log_height_le_of_inf_place_lem x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem log_height_finrank_ne_zero_lem_8 (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end WittSubspaceNs720

theorem log_height_eq_lem_8 : WittSubspaceNs720 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (WittSubspaceNs720.log_height_finrank_ne_zero_lem_8 x).symm ▸ WittSubspaceNs720.log_height_log_le_of_inf_place_lem_2 x v⟩

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
