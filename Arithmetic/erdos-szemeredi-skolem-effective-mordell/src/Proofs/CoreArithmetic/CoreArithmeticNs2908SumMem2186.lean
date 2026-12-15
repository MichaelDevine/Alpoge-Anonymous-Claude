module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2908
open Finset Real
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

theorem sum_mem_lem_2186 (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

theorem log_sum_mem_lem_4 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) :
    μ.artinGaloisDef_934 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.normDef_24 fun ω' => X ω' = X ω) := by
  rw [CoreArithmeticNs1810.artinGaloisDef_934, ← sum_mem_lem_2186 μ.supp μ.w X (fun a => -Real.log (μ.normDef_24 fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, CoreArithmeticNs1810.normDef_24]
  ring

theorem log_sum_mem_lem_2 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β) :
    μ.abelianHeightsDef_846 X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.normDef_24 fun ω' => Y ω' = Y ω) - Real.log (μ.normDef_24 fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [CoreArithmeticNs1810.abelianHeightsDef_846, log_sum_mem_lem_4, log_sum_mem_lem_4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring

theorem log_sum_le_lem_200 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.IsSumLePred20)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (sum_le_lem_332 : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.abelianHeightsDef_846 X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set polynomial_rings_eq_lem_6492 : Ω → ℝ := fun ω => μ.normDef_24 fun ω' => Y ω' = Y ω with card_le_fld_18
  set h_step_hyp_32180 : Ω → ℝ := fun ω => μ.normDef_24 fun ω' => X ω' = X ω ∧ Y ω' = Y ω with h_step_hyp_24290
  have matrix_linear_exists_lem_288 : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (polynomial_rings_eq_lem_6492 ω) - Real.log (h_step_hyp_32180 ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < h_step_hyp_32180 ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : h_step_hyp_32180 ω ≤ polynomial_rings_eq_lem_6492 ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have h_step_hyp_26934 : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨h_step_hyp_41136, h_ne_zero_hyp_1736, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y h_step_hyp_41136 with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have h_abs_hyp_36 : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) h_step_hyp_41136 / c (X ω))) := by
            intro ω h_step_hyp_25822
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp h_step_hyp_25822
            have e1 : polynomial_rings_eq_lem_6492 ω = ∑ ω ∈ s, μ.w ω := by
              simp only [card_le_fld_18, CoreArithmeticNs1810.normDef_24, hs, hY]
            have e2 : h_step_hyp_32180 ω = c (X ω) := by
              simp only [h_step_hyp_24290, CoreArithmeticNs1810.normDef_24, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω h_step_hyp_41136 h_ne_zero_hyp_1736 hY]
            ring
          rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← sum_mem_lem_2186 s μ.w X (fun a => Q a h_step_hyp_41136 / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum h_step_hyp_41136 h_ne_zero_hyp_1736)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact sum_le_lem_332 h_step_hyp_41136 h_ne_zero_hyp_1736 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [log_sum_mem_lem_2]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω) - μ.w ω)) := Finset.sum_le_sum matrix_linear_exists_lem_288
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * polynomial_rings_eq_lem_6492 ω / h_step_hyp_32180 ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

theorem core_arithmetic_eq_lem_16108 {μ₁ : CoreArithmeticNs1810 Ω₁} {μ₂ : CoreArithmeticNs1810 Ω₂} (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumLePred20 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

theorem sum_le_lem_256 (μ : CoreArithmeticNs1810 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.normDef_24 (fun ω => X ω = a ∧ E ω) ≤ μ.normDef_24 E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.normDef_24 (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold CoreArithmeticNs1810.normDef_24
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)

theorem core_arithmetic_lt_lem_296 (μ : CoreArithmeticNs1810 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.normDef_24 E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))

theorem combinatorics_graph_le_lem_2374 (μ : CoreArithmeticNs1810 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)

end Corollaries.SumProduct.CoreArithmeticNs2908
