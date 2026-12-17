module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157

namespace AuxNs4252

variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_95 (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have h_step_12338 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F, w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem log_le_of_place_lem_19 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := le_of_place_lem_95 x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := le_of_place_lem_95 x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem finrank_lem_9 (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end AuxNs4252

theorem aux_lem_5927 : AuxNs4252 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (AuxNs4252.finrank_lem_9 x).symm ▸ AuxNs4252.log_le_of_place_lem_19 x v⟩

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
