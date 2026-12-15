import Proofs.CoreArithmetic.DCoreArithmeticStruct84

set_option autoImplicit false

open MvPolynomial IntermediateField

namespace ProjectiveVarieties.D

theorem artin_galois_mem_lem_748 : Arithmetic2.WittSubspaceNs904.MvpolyPolyLogHeightStruct2 → LogHeightFinrankSumStruct4 := by
  intro absSumDef_22 E _ _ p τ T hT
  classical
  have lo : ∀ y ∈ adjoin ℚ (Set.range τ), AbelianHeightsNs112 τ y := fun y k => isAlgebraic_algebraMap (⟨y, k⟩ : adjoin ℚ (Set.range τ))
  have l1 : ∀ z ∈ T ∪ Finset.univ.image τ, AbelianHeightsNs112 τ z := fun z k => (Finset.mem_union.1 k).elim (hT z) fun k => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 k
    exact lo _ (subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨h, C, -, hb⟩ := absSumDef_22 E (Fin p) τ _ l1
  have h_mem_hyp_4218 : ∀ a, τ a ∈ insert (aeval τ h)⁻¹ (T ∪ Finset.univ.image τ) := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  refine ⟨insert (aeval τ h)⁻¹ (T ∪ Finset.univ.image τ), max C 0,
    Finset.subset_union_left.trans (Finset.subset_insert _ _), h_mem_hyp_4218, fun z k => (Finset.mem_insert.1 k).elim (fun e => ?_) (l1 z),
    le_max_right _ _, fun F _ _ B ev sub ⟨φ, e⟩ z k => ?_⟩
  · rw [e, ← aeval_map_algebraMap ℚ τ h]
    refine lo _ (inv_mem (algebra_adjoin_le_adjoin ℚ _ ?_))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · have v : ∀ y ∈ B, (⟨B.toSubring, φ⟩ : Arithmetic2.V.CoreArithmeticNs62 E F).val y = ev y := fun y m => (dif_pos m).trans (e ⟨y, m⟩).symm
    have := hb F ⟨B.toSubring, φ⟩ (fun a => sub (h_mem_hyp_4218 a)) (sub (Finset.mem_insert_self _ _)) z (by
      rwa [← Finset.coe_insert, Finset.mem_coe]) (sub k)
    simp only [v _ (sub k), fun a => v _ (sub (h_mem_hyp_4218 a))] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)))

end ProjectiveVarieties.D
