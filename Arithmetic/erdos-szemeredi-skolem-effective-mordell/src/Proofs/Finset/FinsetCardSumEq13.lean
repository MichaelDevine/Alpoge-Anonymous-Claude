module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2
public import Proofs.Finset.FinsetSumEq10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetCardNs9
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem eq_of_finset_lem_100 (s t : Finset Ω) (aux_sym_1270 : t ⊆ s) (Z : Ω → α) (z : α) :
    (aux_sym_4778.aux_sym_250 s).aux_sym_10912 (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (aux_sym_4778.aux_sym_250 t).aux_sym_10912 fun ω => Z ω = z := by
  rw [FinsetSumNs2.eq_of_finset_lem_306, FinsetSumNs2.eq_of_finset_lem_306]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨aux_sym_1270 h.1, h.2, h.1⟩⟩

theorem sum_eq_of_finset_lem_120 (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (aux_sym_4778.aux_sym_250 t).aux_sym_10912 (fun ω => Z ω = z) = 1 := by
  simp only [FinsetSumNs2.eq_of_finset_lem_306, ← sum_div]
  have aux_sym_5060 : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise aux_sym_5060).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem mem_of_finset_lem_41 (s t : Finset Ω) (aux_sym_1270 : t ⊆ s) (Z : Ω → α) :
    (aux_sym_4778.aux_sym_250 s).aux_sym_6188 (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (aux_sym_4778.aux_sym_250 t).aux_sym_6188 Z + (#(s \ t) / #s : ℝ) * (aux_sym_4778.aux_sym_250 (s \ t)).aux_sym_6188 Z +
        (aux_sym_4778.aux_sym_250 s).aux_sym_6188 (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [FinsetSumNs2.sum_eq_of_finset_lem_40 _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    FinsetSumNs2.sum_eq_of_finset_lem_40 (aux_sym_4778.aux_sym_250 s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((aux_sym_4778.aux_sym_250 s).aux_sym_10912 fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (aux_sym_4778.aux_sym_250 t).aux_sym_10912 fun ω => Z ω = z := by
    intro z
    rw [← eq_of_finset_lem_100 s t aux_sym_1270 Z z]
    unfold aux_sym_4778.aux_sym_10912
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((aux_sym_4778.aux_sym_250 s).aux_sym_10912 fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (aux_sym_4778.aux_sym_250 (s \ t)).aux_sym_10912 fun ω => Z ω = z := by
    intro z
    rw [← eq_of_finset_lem_100 s (s \ t) hdiff Z z]
    unfold aux_sym_4778.aux_sym_10912
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, aux_sym_4778.aux_sym_250, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have h_step_8570 : ((aux_sym_4778.aux_sym_250 s).aux_sym_10912 fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [FinsetSumNs2.eq_of_finset_lem_306]
    simp only [decide_eq_true_eq]
    have h_step_5932 : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨aux_sym_1270 h, h⟩⟩
    rw [h_step_5932]
  have h_step_21675 : ((aux_sym_4778.aux_sym_250 s).aux_sym_10912 fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [FinsetSumNs2.eq_of_finset_lem_306]
    simp only [decide_eq_false_iff_not]
    have h_step_5932 : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [h_step_5932]
  have aux_sym_11019 : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (aux_sym_4778.aux_sym_250 u).aux_sym_10912 fun ω => Z ω = z) =
      (#u / #s : ℝ) * (aux_sym_4778.aux_sym_250 u).aux_sym_6188 Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have h_step_50837 : (aux_sym_4778.aux_sym_250 u).supp.image Z ⊆ S := image_subset_image hus
    rw [FinsetSumNs2.sum_eq_of_finset_lem_40 _ _ h_step_50837, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [sum_eq_of_finset_lem_120 u hu Z h_step_50837, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, h_step_8570, h_step_21675]
  rw [sum_add_distrib, aux_sym_11019 t aux_sym_1270, aux_sym_11019 (s \ t) hdiff]
  ring

theorem aux_eq_lem_1854 {β : Type} (μ : aux_sym_4778 Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.aux_sym_6188 (fun ω => f (X ω)) = μ.aux_sym_6188 X := by
  rw [FinsetSumNs2.sum_eq_of_finset_lem_40 μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    FinsetSumNs2.sum_eq_of_finset_lem_40 μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold aux_sym_4778.aux_sym_10912
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem mem_of_finset_lem_93 {β : Type} (s t : Finset Ω) (aux_sym_1270 : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (aux_sym_4778.aux_sym_250 s).auxDef_13926 X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (aux_sym_4778.aux_sym_250 t).auxDef_13926 X Y + (#(s \ t) / #s : ℝ) * (aux_sym_4778.aux_sym_250 (s \ t)).auxDef_13926 X Y := by
  unfold aux_sym_4778.auxDef_13926
  have h_step_45794 : (aux_sym_4778.aux_sym_250 s).aux_sym_6188 (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (aux_sym_4778.aux_sym_250 s).aux_sym_6188 (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := aux_eq_lem_1854 (aux_sym_4778.aux_sym_250 s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [h_step_45794, mem_of_finset_lem_41 s t aux_sym_1270 (fun ω => (X ω, Y ω)), mem_of_finset_lem_41 s t aux_sym_1270 Y]
  ring

end AuxNs3019.AuxNs6261.FinsetCardNs9
