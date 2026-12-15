module
public import Proofs.ArtinGalois.ArtinGaloisNs1944PrimeSpectrumDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1944

open Real Module NumberField AbcStatement

namespace WittSubspaceNs362

variable {L : Type} [Field L] [NumberField L]

theorem log_height_finrank_ne_zero_lem_8 (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem log_height_le_of_inf_place_lem (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem log_height_norm_le_lem (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := log_height_le_of_inf_place_lem (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have diff_on_diff_exists_lem_8 : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have h_step_hyp_6248 : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end WittSubspaceNs362

theorem witt_subspace_eq_lem_3010 : WittSubspaceNs362 := by
  intro L _ _ σ x
  rw [WittSubspaceNs362.log_height_finrank_ne_zero_lem_8]
  exact WittSubspaceNs362.log_height_norm_le_lem σ x

end Arithmetic2.ArtinGaloisNs1944
