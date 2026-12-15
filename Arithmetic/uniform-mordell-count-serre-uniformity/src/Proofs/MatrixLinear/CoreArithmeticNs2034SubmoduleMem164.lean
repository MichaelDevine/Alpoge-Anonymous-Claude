module
public import Proofs.AbelianHeights.CoreArithmeticNs2034LinIndepMatrix

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

open Module Matrix

namespace MatrixLinearNs1760

theorem submodule_mem_lem_164 {ι X : Type} [Fintype ι] (F : ι → X → ℂ) :
    ∃ s : Finset ι, LinearIndepOn ℂ F (s : Set ι) ∧
      ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t : Finset ι => LinearIndepOn ℂ F (t : Set ι)) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hs
  refine ⟨s, hs.2, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · by_contra mvpoly_poly_submodule_exists_lem_6
    have h_mem_hyp_2722 : LinearIndepOn ℂ F ((insert i s : Finset ι) : Set ι) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hs.2, mvpoly_poly_submodule_exists_lem_6⟩
    have hle := hmax (insert i s) (by simpa using h_mem_hyp_2722)
    rw [Finset.card_insert_of_notMem hi] at hle
    omega

theorem mvpoly_poly_finrank_exists_lem {ι X : Type} [Fintype ι] (F : ι → X → ℂ) (x : ι → X) (s : Finset ι)
    (h_mem_hyp_2074 : ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι))) :
    (Matrix.of fun i j => F i (x j)).rank ≤ s.card := by
  classical
  let L : (X → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.funLeft ℂ ℂ x
  have artin_galois_le_lem_3434 : ∀ i, L (F i) ∈ Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ)) := by
    intro i
    rw [Finset.coe_image, show (fun k => L (F k)) = ⇑L ∘ F from rfl, Set.image_comp,
      Submodule.span_image]
    exact Submodule.mem_map_of_mem (h_mem_hyp_2074 i)
  rw [Matrix.rank_eq_finrank_span_row]
  calc finrank ℂ (Submodule.span ℂ (Set.range (Matrix.of fun i j => F i (x j)).row))
      ≤ finrank ℂ (Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact artin_galois_le_lem_3434 i
    _ ≤ (s.image fun k => L (F k)).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end MatrixLinearNs1760

open MatrixLinearNs1760 in
theorem matrix_linear_eq_lem_676 : IsAbelianHeightsEqPred1086 := by
  intro hR ι X _ F x
  obtain ⟨s, hind, h_mem_hyp_2074⟩ := submodule_mem_lem_164 F
  refine ⟨s, hind, ?_⟩
  have h := hR ι (Matrix.of fun i j => F i (x j))
  have hrank : ((Matrix.of fun i j => F i (x j)).rank : ℝ) ≤ s.card := by
    exact_mod_cast mvpoly_poly_finrank_exists_lem F x s h_mem_hyp_2074
  have matrix_linear_mem_lem_1702 : (Matrix.of fun i j => F i (x j)).trace = ∑ i, F i (x i) := by
    simp [Matrix.trace]
  rw [matrix_linear_mem_lem_1702] at h
  simp only [Matrix.of_apply] at h
  calc ‖∑ i, F i (x i)‖ ^ 2 ≤ _ := h
    _ ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hrank (by positivity)

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
