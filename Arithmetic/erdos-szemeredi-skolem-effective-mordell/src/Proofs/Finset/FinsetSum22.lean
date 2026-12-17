module
public import Proofs.Finset.LogFinsetSumEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.aux_sym_4778.FinsetSumNs12
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def auxDef_6785 (μ : aux_sym_4778 Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.aux_sym_10912 (fun ω => x ω = g ∧ al ω = a) / μ.aux_sym_10912 (fun ω => al ω = a)

def finsetDef_391 [Nonempty G] (μ : aux_sym_4778 Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => auxDef_6785 μ x al g a) h)
  else Classical.arbitrary G

def aux_sym_8767 [Nonempty G] (μ : aux_sym_4778 Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - auxDef_6785 μ x al (finsetDef_391 μ x al a) a


theorem sum_le_of_finset_lem_112 {μ : aux_sym_4778 Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.aux_sym_10912 (fun ω => x ω = g ∧ al ω = a) ≤ μ.aux_sym_10912 (fun ω => al ω = a) := by
  have aux_sym_5060 : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.aux_sym_10912 (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold aux_sym_10912
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to aux_sym_5060 _
    _ ≤ μ.aux_sym_10912 (fun ω => al ω = a) := by
        unfold aux_sym_10912
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem sum_eq_lem_776 (μ : aux_sym_4778 Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.aux_sym_10912 E = ∑ a ∈ μ.supp.image al, μ.aux_sym_10912 (fun ω => E ω ∧ al ω = a) := by
  have aux_sym_5060 : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold aux_sym_10912
  rw [← Finset.sum_fiberwise_of_maps_to aux_sym_5060 μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem aux_le_lem_5031 (g : G) (a : α) : 0 ≤ auxDef_6785 μ x al g a ∧ auxDef_6785 μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (LogFinsetNs15.aux_le_lem_10016 μ hμ.1 _) (LogFinsetNs15.aux_le_lem_10016 μ hμ.1 _), ?_⟩
  have := sum_le_of_finset_lem_112 hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (LogFinsetNs15.aux_le_lem_10016 μ hμ.1 _)

omit [Nonempty G] in
theorem sum_le_of_finset_lem_33 (T : Finset G) (a : α) : ∑ g ∈ T, auxDef_6785 μ x al g a ≤ 1 := by
  unfold auxDef_6785
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_le_of_finset_lem_112 hμ.1 x al T a) (LogFinsetNs15.aux_le_lem_10016 μ hμ.1 _)

omit [Nonempty G] in
theorem aux_lt_lem_905 {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < auxDef_6785 μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (LogFinsetNs15.aux_le_lem_229 μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (LogFinsetNs15.aux_le_lem_229 μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem aux_le_lem_7677 {ω : Ω} (h : ω ∈ μ.supp) :
    auxDef_6785 μ x al (x ω) (al ω) ≤ 1 - aux_sym_8767 μ x al (al ω) := by
  have aux_sym_8036 : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold aux_sym_8767 finsetDef_391
  simp only [aux_sym_8036, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => auxDef_6785 μ x al g (al ω)) aux_sym_8036)).2 (x ω)
    (mem_image_of_mem x h)

theorem aux_le_lem_6808 {ω : Ω} (hx : x ω ≠ finsetDef_391 μ x al (al ω)) :
    auxDef_6785 μ x al (x ω) (al ω) ≤ aux_sym_8767 μ x al (al ω) := by
  have := sum_le_of_finset_lem_33 μ hμ x al {x ω, finsetDef_391 μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold aux_sym_8767
  linarith

theorem sum_ne_lem_4 (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then aux_sym_8767 μ x al (al ω) else 0) =
      μ.aux_sym_10912 (fun ω => S (al ω) ∧ x ω ≠ finsetDef_391 μ x al (al ω)) := by
  rw [LogFinsetNs15.sum_eq_lem_918 μ al (fun a => if S a then aux_sym_8767 μ x al a else 0),
    sum_eq_lem_776 μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.aux_sym_10912 (fun ω => al ω = a) = μ.aux_sym_10912 (fun ω => x ω = finsetDef_391 μ x al a ∧ al ω = a) +
        μ.aux_sym_10912 (fun ω => (S (al ω) ∧ x ω ≠ finsetDef_391 μ x al (al ω)) ∧ al ω = a) := by
      unfold aux_sym_10912
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = finsetDef_391 μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := LogFinsetNs15.aux_le_lem_10016 μ hμ.1 (fun ω => x ω = finsetDef_391 μ x al a ∧ al ω = a)
    have hr := LogFinsetNs15.aux_le_lem_10016 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ finsetDef_391 μ x al (al ω)) ∧ al ω = a)
    unfold aux_sym_8767 auxDef_6785
    rcases eq_or_ne (μ.aux_sym_10912 fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.aux_sym_10912 (fun ω => al ω = a) * (1 - μ.aux_sym_10912 (fun ω => x ω = finsetDef_391 μ x al a ∧ al ω = a) /
          μ.aux_sym_10912 (fun ω => al ω = a)) =
          μ.aux_sym_10912 (fun ω => al ω = a) - μ.aux_sym_10912 (fun ω => x ω = finsetDef_391 μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold aux_sym_10912
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
