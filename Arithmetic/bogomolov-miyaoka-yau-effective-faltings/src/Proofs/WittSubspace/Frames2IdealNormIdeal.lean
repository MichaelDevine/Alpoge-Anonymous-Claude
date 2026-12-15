module
public import Proofs.WittSubspace.VAbelianHeights608
import Proofs.WittSubspace.GeneratedCotangentIdealNormIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644.Frames2
open NumberField Height

private theorem ideal_norm_ideal_le_of_fin_place_lem_48 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) + Real.posLog (w x⁻¹) := by
  have h₁ : Real.log (w x) ≤ Real.posLog (w x) := le_max_right _ _
  have h₂ : -Real.log (w x) ≤ Real.posLog (w x⁻¹) := by
    rw [map_inv₀, ← Real.log_inv]
    exact le_max_right _ _
  have h₃ : 0 ≤ Real.posLog (w x) := Real.posLog_nonneg
  have h₄ : 0 ≤ Real.posLog (w x⁻¹) := Real.posLog_nonneg
  rcases h.lt_or_gt with hlt | hgt
  · have := Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.ideal_norm_ideal_le_of_fin_place_lem_2 w hx hlt
    linarith
  · have := Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.ideal_norm_ideal_le_of_fin_place_lem_34 w hgt
    linarith

private theorem fin_place_log_height_le_of_sum_lem_4 {F : Type} [Field F] [NumberField F] (y : F) :
    ∑ᶠ w : FinitePlace F, Real.posLog (w y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

open Classical in
theorem fin_place_log_height_exists_of_abs_lem {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (x : J → F)
    (hx : ∀ j, x j ≠ 0) :
    {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * ∑ j, logHeight₁ (x j) := by
  have hfin : {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport (hx j)).subset fun w ⟨j, hj⟩ =>
      Set.mem_iUnion.mpr ⟨j, hj⟩
  refine ⟨hfin, ?_⟩
  set g : J → FinitePlace F → ℝ := fun j w => Real.posLog (w (x j)) + Real.posLog (w (x j)⁻¹) with h_step_hyp_44526
  have hg : ∀ j, (Function.support (g j)).Finite := fun j =>
    ((Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 (x j)).union
      (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 (x j)⁻¹)).subset
      (Function.support_add _ _)
  have hg₀ : ∀ j w, 0 ≤ g j w := fun j w => add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have hsum : (Function.support fun w => ∑ j, g j w).Finite := by
    refine (Set.finite_iUnion hg).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
    exact hw (Finset.sum_eq_zero fun j _ => h j)
  calc ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ᶠ w : FinitePlace F, ∑ j, g j w := by
        refine finsum_le_finsum (hfin.subset fun w hw => ?_) hsum fun w => ?_
        · by_contra h
          exact hw (if_neg h)
        · dsimp only
          split_ifs with h
          · obtain ⟨j₀, prop_fld_236⟩ := h
            exact (ideal_norm_ideal_le_of_fin_place_lem_48 w (hx j₀) prop_fld_236).trans
              (Finset.single_le_sum (fun j _ => hg₀ j w) (Finset.mem_univ j₀))
          · exact Finset.sum_nonneg fun j _ => hg₀ j w
    _ = ∑ j, ∑ᶠ w : FinitePlace F, g j w := (sum_finsum_comm _ g fun j _ => hg j).symm
    _ ≤ ∑ j, (logHeight₁ (x j) + logHeight₁ (x j)⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [h_step_hyp_44526, finsum_add_distrib
          (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 (x j))
          (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 (x j)⁻¹)]
        exact add_le_add (fin_place_log_height_le_of_sum_lem_4 _) (fin_place_log_height_le_of_sum_lem_4 _)
    _ = 2 * ∑ j, logHeight₁ (x j) := by
        simp only [logHeight₁_inv, ← two_mul, Finset.mul_sum]

end Corollaries.LogCotangent.WittSubspaceNs644.Frames2
