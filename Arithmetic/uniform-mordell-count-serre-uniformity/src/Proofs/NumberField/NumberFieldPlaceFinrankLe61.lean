module
public import Proofs.NumberField.NumberFieldPlacePoly35
import Proofs.NumberField.NumberFieldPlaceLog2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField aux_sym_5167.AuxNs4620.Frame.aux_sym_141

private lemma aux_sym_5597 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 := by
  have h : IsIntegral ℤ (n : F) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨(n : F), h⟩ : 𝓞 F)

theorem aux_lem_7296 : numberFieldPlaceFinrankDef_17 := by
  intro F _ _ n hn
  have aux_sym_1930 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hfin, hsum⟩ := aux_lem_3448 F (n : F) aux_sym_1930
  have heq : (fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))) =
      fun w => -Real.log (w (n : F)) := by
    funext w
    have hpos : 0 < w (n : F) := w.pos_iff.2 aux_sym_1930
    rw [map_inv₀, max_eq_right ((one_le_inv₀ hpos).2 (aux_sym_5597 w n)),
      Real.log_inv]
  have hsub : (Function.support fun w : FinitePlace F => -Real.log (w (n : F))) ⊆
      Function.support fun w : FinitePlace F => Real.log (w (n : F)) := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, neg_zero])
  rw [heq]
  refine ⟨hfin.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
    Finset.sum_neg_distrib]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)] at hsum
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) =
      Module.finrank ℚ F * Real.log n := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end AuxNs3019.AuxNs6255
