module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer

private theorem sum_eq_of_supp_lem_6 {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem finrank_log_le_of_supp_lem (hPL : WittSubspaceNs188) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : Place F → B) (N : ℕ+)
    (ℓ : Place F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - IsAbelianHeightsExistsPred190 w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ infPlaceFinPlaceDef_4 j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : Place F → ℝ := fun w => Real.log (w.norm (j (c w))) - IsAbelianHeightsExistsPred190 w (u (c w))
  let AbelianHeightsNs314 : Place F → ℝ := fun w => Real.log (w.bound N)
  have h_finite_hyp_14 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, IsAbelianHeightsExistsPred190, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have h_supp_finite_hyp_4 : AbelianHeightsNs314.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [AbelianHeightsNs314, Place.bound, h1])
  have hframe : ∑ᶠ w, A w = infPlaceFinPlaceDef_4 j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [sum_eq_of_supp_lem_6 A h_finite_hyp_14, finsum_eq_sum_of_fintype]
    unfold infPlaceFinPlaceDef_4
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : IsAbelianHeightsExistsPred190 (.inl v : Place F) x = 0 := by
        unfold IsAbelianHeightsExistsPred190
        split <;> rfl
      simp [A, hc, Place.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + AbelianHeightsNs314 w) :=
        finsum_le_finsum hℓ ((h_finite_hyp_14.union h_supp_finite_hyp_4).subset (Function.support_add A AbelianHeightsNs314)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, AbelianHeightsNs314 w := finsum_add_distrib h_finite_hyp_14 h_supp_finite_hyp_4
    _ = _ := by rw [hframe, hsum N]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
