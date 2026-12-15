import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

private theorem abelian_heights_eq_lem_8 {α : Type} (r : α → α → Prop) (Z : Finset α) (a₀ : α) (h₀ : a₀ ∈ Z) (refl : ∀ a ∈ Z, r a a)
    (symm : ∀ a a', r a a' → r a' a) :
    ∃ R ⊆ Z, a₀ ∈ R ∧ (∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a') ∧ ∀ a' ∈ Z, ∃ a ∈ R, r a a' := by
  obtain ⟨R, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image
    {R : Finset α | R ⊆ Z ∧ a₀ ∈ R ∧ ∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a'} Finset.card
    (Z.powerset.finite_toSet.subset fun R hR => by simpa using hR.1) ⟨{a₀}, by simp [h₀]⟩
  refine ⟨R, h1, h2, h3, fun a' ha' => ?_⟩
  by_contra h
  have hn : a' ∉ R := fun hh => h ⟨a', hh, refl _ ha'⟩
  have := hmax (insert a' R) ⟨Finset.insert_subset ha' h1, Finset.mem_insert_of_mem h2, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', symm _ _ hxy⟩ h
    · exact absurd ⟨x, hx', hxy⟩ h
    · exact h3 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem combinatorics_graph_eq_lem_2378 : IsArtinGaloisEqPred1772 := by
  intro cl hC hCe hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β₀ hT hβ₀
  have CoreArithmeticNs812 := hC L Ω F b S V hb hV f hT.full
  have cen : ∀ y : Place Ω F, ∃ β, V.MatrixLinearNs2330 f β ∧ (X.K y ≠ 0 → V.ConvexMeasureGenNs b f β y) := fun y => by
    by_cases h : X.K y = 0
    · exact ⟨β₀, hβ₀, fun h' => absurd h h'⟩
    · obtain ⟨h1, h2⟩ := hT.sum_ne_zero_of_abs_lem y fun hy => hT.matrix_linear_ne_zero_lem_412 y hy h
      obtain ⟨β, hβ⟩ := (hCe L Ω F b S V hb hV f hT.full).1 y h1 h2
      exact ⟨β, hβ.1, fun _ => hβ⟩
  choose c hc hc' using cen
  let W : Finset S.CoreArithmeticNs3758 := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.coreArithmeticDef_352 γ ≠ 0 := fun γ => by simp [W, MatrixLinearNs2202.coreArithmeticDef_352]
  have IsConvexMeasureExistsPred82 : ∀ γ ∈ insert β₀ (X.K.support.image c ∪ W.filter (V.MatrixLinearNs2330 f)), V.MatrixLinearNs2330 f γ := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact hβ₀
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
      exact hc y
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨R, hR, h₀, hap, core_arithmetic_eq_lem_7230⟩ := abelian_heights_eq_lem_8 (V.CoreArithmeticNs3992 Ω f) _ β₀ (Finset.mem_insert_self _ _)
    (fun γ hγ => core_arithmetic_eq_lem_23088 V (IsConvexMeasureExistsPred82 γ hγ)) fun _ _ => core_arithmetic_eq_lem_10634
  refine ⟨R, h₀, ⟨fun γ hγ => IsConvexMeasureExistsPred82 γ (hR hγ), hap⟩, ?_, ?_⟩
  · unfold CoreArithmeticNs3360.up
    rw [← cl.val_fld_2456 Ω F X, Finset.sum_congr rfl fun β _ => (sum_mem_lem_402 (V.ConvexMeasureGenNs b f β) X.K X.K.support
      fun y _ h => Finsupp.mem_support_iff.2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨β, hβ, hg⟩ := core_arithmetic_eq_lem_7230 (c y) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem c hy)))
    have h1 : V.ConvexMeasureGenNs b f β y := (CoreArithmeticNs812.linear_recurrence_iff_lem_94 _ _ _ (hc' y (Finsupp.mem_support_iff.1 hy))).2 (core_arithmetic_eq_lem_10634 hg)
    rw [Finset.sum_eq_single_of_mem β hβ fun γ hγ coeff_ne_zero_of_val_lem => if_neg fun h =>
      coeff_ne_zero_of_val_lem (hap _ hγ _ hβ ((CoreArithmeticNs812.linear_recurrence_iff_lem_94 _ _ _ h).1 h1)), if_pos h1]
  · have e : ∑ i, (2 * (genus L (S.K i) : ℤ) - 2) = ∑ γ ∈ W, S.coreArithmeticDef_352 γ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (cl.val_fld_2456 L _ (S.X i)).symm
    unfold CoreArithmeticNs3360.ideal_prime_eq_zero_lem
    rw [e, Finset.sum_congr rfl fun β _ => (sum_mem_lem_402 (V.CoreArithmeticNs3992 Ω f β) S.coreArithmeticDef_352 W
      fun γ _ h => (hW γ).2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ => ?_
    by_cases h : V.MatrixLinearNs2330 f γ
    · obtain ⟨β, hβ, hg⟩ := core_arithmetic_eq_lem_7230 γ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h⟩)))
      rw [Finset.sum_eq_single_of_mem β hβ fun δ hδ coeff_ne_zero_of_val_lem => if_neg fun h =>
        coeff_ne_zero_of_val_lem (hap _ hδ _ hβ (core_arithmetic_prop_lem_946 h (core_arithmetic_eq_lem_10634 hg))), if_pos hg]
    · rw [Finset.sum_eq_zero fun β _ => if_neg fun hg => h hg.2.1]
      exact (hD L _ (S.X γ.1) γ.2).2.1 (by_contra fun h' => h (hT.inf γ h'))

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
