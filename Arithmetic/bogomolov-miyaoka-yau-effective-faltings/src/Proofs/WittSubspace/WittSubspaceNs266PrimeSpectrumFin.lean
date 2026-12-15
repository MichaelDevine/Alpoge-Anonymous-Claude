import Proofs.WittSubspace.MilnorWoodFinPlaceIdeal

open NumberField Filter

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs266

private theorem prime_spectrum_fin_place_eq_lem {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) : ∀ᶠ w : FinitePlace F in cofinite, w x = 1 :=
  eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport hx)

private theorem fin_place_le_lem_10 {F : Type} [Field F] [NumberField F] (x : F) :
    ∀ᶠ w : FinitePlace F in cofinite, w x ≤ 1 := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun w => by simp [hx]
  · exact (prime_spectrum_fin_place_eq_lem hx).mono fun w hw => hw.le

theorem fin_place_eventually_lem : FinPlaceInjStruct := by
  intro F R _ _ _ _ T n χ hT hχ
  have h₁ : ∀ᶠ w : FinitePlace F in cofinite, ∀ i, ∀ t ∈ T, w (χ i t) ≤ 1 := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    exact fun t _ => fin_place_le_lem_10 _
  have h₂ : ∀ᶠ w : FinitePlace F in cofinite, ∀ i j, i ≠ j → ∃ t ∈ T, w (χ i t - χ j t) = 1 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    obtain ⟨t, ht, coeff_ne_zero_of_val_lem⟩ : ∃ t ∈ T, χ i t ≠ χ j t := by
      by_contra! h
      exact hij (hχ (AlgHom.ext_of_adjoin_eq_top hT h))
    exact (prime_spectrum_fin_place_eq_lem (sub_ne_zero.2 coeff_ne_zero_of_val_lem)).mono fun w hw _ => ⟨t, ht, hw⟩
  filter_upwards [h₁, h₂] with w hw₁ hw₂ O hO i
  refine ⟨fun f hf => (hO _).1 ?_, fun j hj => ?_⟩
  · induction hf using Algebra.adjoin_induction with
    | mem t ht => exact (hO _).2 (hw₁ i t ht)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply O F R, AlgHom.commutes]
      exact r.2
    | add f g _ _ hf hg => rw [map_add]; exact O.add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact O.mul_mem hf hg
  · obtain ⟨t, ht, h⟩ := hw₂ i j (Ne.symm hj)
    exact ⟨t, Algebra.subset_adjoin ht, h⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs266
