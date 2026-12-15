module
public import Proofs.CoreArithmetic.CoreArithmeticNs3892SumMem2126

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs1810.CoreArithmeticNs3412
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def coreArithmeticDef_1416 (μ : CoreArithmeticNs1810 Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.normDef_24 (fun ω => x ω = g ∧ al ω = a) / μ.normDef_24 (fun ω => al ω = a)

def coreArithmeticDef_2516 [Nonempty G] (μ : CoreArithmeticNs1810 Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => coreArithmeticDef_1416 μ x al g a) h)
  else Classical.arbitrary G

def IsConvexMeasureIffPred18 [Nonempty G] (μ : CoreArithmeticNs1810 Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - coreArithmeticDef_1416 μ x al (coreArithmeticDef_2516 μ x al a) a


theorem sum_le_lem_1354 {μ : CoreArithmeticNs1810 Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.normDef_24 (fun ω => x ω = g ∧ al ω = a) ≤ μ.normDef_24 (fun ω => al ω = a) := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.normDef_24 (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold normDef_24
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to mvpoly_poly_coeff_eq_lem_106 _
    _ ≤ μ.normDef_24 (fun ω => al ω = a) := by
        unfold normDef_24
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem sum_mem_lem_1834 (μ : CoreArithmeticNs1810 Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.normDef_24 E = ∑ a ∈ μ.supp.image al, μ.normDef_24 (fun ω => E ω ∧ al ω = a) := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold normDef_24
  rw [← Finset.sum_fiberwise_of_maps_to mvpoly_poly_coeff_eq_lem_106 μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem core_arithmetic_le_lem_3274 (g : G) (a : α) : 0 ≤ coreArithmeticDef_1416 μ x al g a ∧ coreArithmeticDef_1416 μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 _) (CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 _), ?_⟩
  have := sum_le_lem_1354 hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 _)

omit [Nonempty G] in
theorem sum_le_lem_406 (T : Finset G) (a : α) : ∑ g ∈ T, coreArithmeticDef_1416 μ x al g a ≤ 1 := by
  unfold coreArithmeticDef_1416
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_le_lem_1354 hμ.1 x al T a) (CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 _)

omit [Nonempty G] in
theorem core_arithmetic_lt_lem_624 {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < coreArithmeticDef_1416 μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (CoreArithmeticNs3892.core_arithmetic_le_lem_198 μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (CoreArithmeticNs3892.core_arithmetic_le_lem_198 μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem core_arithmetic_le_lem_4948 {ω : Ω} (h : ω ∈ μ.supp) :
    coreArithmeticDef_1416 μ x al (x ω) (al ω) ≤ 1 - IsConvexMeasureIffPred18 μ x al (al ω) := by
  have coeff_ne_zero_of_val_lem : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold IsConvexMeasureIffPred18 coreArithmeticDef_2516
  simp only [coeff_ne_zero_of_val_lem, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => coreArithmeticDef_1416 μ x al g (al ω)) coeff_ne_zero_of_val_lem)).2 (x ω)
    (mem_image_of_mem x h)

theorem core_arithmetic_le_lem_4412 {ω : Ω} (hx : x ω ≠ coreArithmeticDef_2516 μ x al (al ω)) :
    coreArithmeticDef_1416 μ x al (x ω) (al ω) ≤ IsConvexMeasureIffPred18 μ x al (al ω) := by
  have := sum_le_lem_406 μ hμ x al {x ω, coreArithmeticDef_2516 μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold IsConvexMeasureIffPred18
  linarith

theorem sum_ne_lem_22 (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then IsConvexMeasureIffPred18 μ x al (al ω) else 0) =
      μ.normDef_24 (fun ω => S (al ω) ∧ x ω ≠ coreArithmeticDef_2516 μ x al (al ω)) := by
  rw [CoreArithmeticNs3892.sum_mem_lem_2126 μ al (fun a => if S a then IsConvexMeasureIffPred18 μ x al a else 0),
    sum_mem_lem_1834 μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.normDef_24 (fun ω => al ω = a) = μ.normDef_24 (fun ω => x ω = coreArithmeticDef_2516 μ x al a ∧ al ω = a) +
        μ.normDef_24 (fun ω => (S (al ω) ∧ x ω ≠ coreArithmeticDef_2516 μ x al (al ω)) ∧ al ω = a) := by
      unfold normDef_24
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = coreArithmeticDef_2516 μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 (fun ω => x ω = coreArithmeticDef_2516 μ x al a ∧ al ω = a)
    have hr := CoreArithmeticNs3892.combinatorics_graph_le_lem_2950 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ coreArithmeticDef_2516 μ x al (al ω)) ∧ al ω = a)
    unfold IsConvexMeasureIffPred18 coreArithmeticDef_1416
    rcases eq_or_ne (μ.normDef_24 fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.normDef_24 (fun ω => al ω = a) * (1 - μ.normDef_24 (fun ω => x ω = coreArithmeticDef_2516 μ x al a ∧ al ω = a) /
          μ.normDef_24 (fun ω => al ω = a)) =
          μ.normDef_24 (fun ω => al ω = a) - μ.normDef_24 (fun ω => x ω = coreArithmeticDef_2516 μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold normDef_24
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
