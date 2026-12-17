module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureSubgroupFinsetEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

open Classical in
theorem finset_card_le_lem_66 {α β L : Type} [Fintype α] [Fintype β] (hc : Fintype.card α = Fintype.card β)
    (a : α → L) (b : β → L) : ∃ g : α ≃ β, ∀ l : L,
      min (Finset.univ.filter fun x => a x = l).card (Finset.univ.filter fun y => b y = l).card ≤
        (Finset.univ.filter fun x => a x = l ∧ b (g x) = l).card := by
  obtain ⟨g, -, hg⟩ := (Finset.univ : Finset (α ≃ β)).exists_max_image
    (fun g => (Finset.univ.filter fun x => b (g x) = a x).card) ⟨Fintype.equivOfCardEq hc, Finset.mem_univ _⟩
  refine ⟨g, fun l => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨x, hxl, hxb⟩ : ∃ x, a x = l ∧ b (g x) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (Finset.card_le_card fun z hz => ?_) (not_le.mpr h1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz, h z hz⟩
  obtain ⟨y, aux_sym_4173, hya⟩ : ∃ y, b y = l ∧ a (g.symm y) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (Finset.card_le_card_of_injOn g.symm (fun z hz => ?_) (fun z _ z' _ h_step_45611 => g.symm.injective h_step_45611))
      (not_le.mpr h2)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨h z hz, by simpa using hz⟩
  have hxx : x ≠ g.symm y := fun h => hya (h ▸ hxl)
  have key : (Finset.univ.filter fun z => b (g z) = a z) ⊂
      (Finset.univ.filter fun z => b (((Equiv.swap x (g.symm y)).trans g) z) = a z) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply, aux_sym_4173, hxl]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxl]
        exact hxb
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hzx : z ≠ x := by
        rintro rfl
        exact hxb (hz.trans hxl)
      have hzy : z ≠ g.symm y := by
        rintro rfl
        rw [Equiv.apply_symm_apply, aux_sym_4173] at hz
        exact hya hz.symm
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact hz
  exact absurd (Finset.card_lt_card key) (not_lt.mpr (hg _ (Finset.mem_univ _)))

open Classical in
theorem finset_card_le_lem_93 {α β L : Type} [Fintype α] [Fintype β] [Fintype L] (a : α → L) (b : β → L)
    (g : α ≃ β) (hg : ∀ l : L, min (Finset.univ.filter fun x => a x = l).card
      (Finset.univ.filter fun y => b y = l).card ≤ (Finset.univ.filter fun x => a x = l ∧ b (g x) = l).card) :
    ∑ l, min (Finset.univ.filter fun x => a x = l).card (Finset.univ.filter fun y => b y = l).card ≤
      (Finset.univ.filter fun x => b (g x) = a x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun l _ => (hg l).trans (le_of_eq ?_)
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.trans h1.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.trans h2⟩

private theorem aux_le_lem_6681 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem aux_eq_lem_11660 {A : aux_sym_1797 → Prop} (hA : Loc A) : aux_sym_297 (fun ω => ¬ A ω) = 1 - aux_sym_297 A := by
  unfold aux_sym_297
  have hs : MeasurableSet {ω | A ω} := aux_sym_1069.measurable_lem_141 hA
  rw [show {ω | ¬ A ω} = {ω | A ω}ᶜ from rfl, MeasureTheory.measureReal_compl hs, MeasureTheory.probReal_univ]

theorem aux_le_lem_5739 {Γ₁ Γ : Type} [Fintype Γ₁] [Fintype Γ] [AddCommGroup Γ] {T : aux_sym_1797 → Γ₁} {R : aux_sym_1797 → Γ}
    (hT : AuxNs2909 T) (hR : AuxNs2909 R) (hi : Indep T R) (κ : Γ₁ → Γ) {E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E') {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E' ω ≠ κ (T ω)) ≤ τ) :
    ∃ (E'' : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Γ₁), AuxNs2909 (aux_sym_352 E'' Z) ∧ auxDef_10189 (aux_sym_352 E'' Z) (aux_sym_352 T R) ∧
      auxDef_10189 (aux_sym_352 T R) (aux_sym_352 E'' Z) ∧ aux_sym_297 (fun ω => E'' ω ≠ κ (T ω)) ≤ τ := by
  classical
  haveI : Nonempty aux_sym_1797 := MeasureTheory.nonempty_of_isProbabilityMeasure aux_sym_7730
  obtain ⟨h_step_36316⟩ := (inferInstance : Nonempty aux_sym_1797)
  haveI : Nonempty Γ₁ := ⟨T h_step_36316⟩
  haveI : Nonempty Γ := ⟨R h_step_36316⟩
  have hc : Fintype.card (Γ₁ × Γ) = Fintype.card (Γ × Γ₁) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  obtain ⟨g, hg⟩ := finset_card_le_lem_66 hc (fun p : Γ₁ × Γ => κ p.1) (fun q : Γ × Γ₁ => q.1)
  have hsum := finset_card_le_lem_93 _ _ g hg
  have hTR : AuxNs2909 (aux_sym_352 T R) := aux_sym_3104.mpr ⟨hT, hR, hi⟩
  refine ⟨fun ω => (g (T ω, R ω)).1, fun ω => (g (T ω, R ω)).2, aux_sym_1069.aux_lem_17925 hTR g, ?_, ?_, ?_⟩
  · intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  · intro ω ω' h
    exact g.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hA : Loc (fun ω => E' ω = κ (T ω)) := (hE.1.aux_sym_352 hT.1).comp (fun p : Γ × Γ₁ => p.1 = κ p.2)
  have hle : aux_sym_297 (fun ω => E' ω = κ (T ω)) ≤ ∑ e : Γ, min (1 / (Fintype.card Γ : ℝ))
      ((Finset.univ.filter fun t => κ t = e).card / (Fintype.card Γ₁ : ℝ)) := by
    rw [← aux_sym_1069.sum_eq_of_finset_lem_43 hE.1 hA (s := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun e _ => le_min ?_ ?_
    · rw [← hE.2 e]
      exact aux_le_lem_6681 fun ω h => h.1
    · calc aux_sym_297 (fun ω => E' ω = e ∧ E' ω = κ (T ω)) ≤ aux_sym_297 (fun ω => κ (T ω) = e) :=
            aux_le_lem_6681 fun ω h => h.2.symm.trans h.1
        _ = _ := by rw [aux_sym_1069.aux_eq_lem_2616 hT (fun t => κ t = e)]; simp only [aux_sym_10343.aux_sym_297]
  have h_step_44123 : ∀ e, (Finset.univ.filter fun p : Γ₁ × Γ => κ p.1 = e).card =
      (Finset.univ.filter fun t => κ t = e).card * Fintype.card Γ := by
    intro e
    rw [show (Finset.univ.filter fun p : Γ₁ × Γ => κ p.1 = e) =
        (Finset.univ.filter fun t => κ t = e) ×ˢ (Finset.univ : Finset Γ) by ext p; simp,
      Finset.card_product, Finset.card_univ]
  have h_step_27651 : ∀ e, (Finset.univ.filter fun q : Γ × Γ₁ => q.1 = e).card = Fintype.card Γ₁ := by
    intro e
    rw [← Finset.card_univ (α := Γ₁)]
    refine Finset.card_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro q hq q' hq' h
      rw [Finset.mem_filter] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) h
    · intro z _
      exact ⟨(e, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  simp_rw [h_step_44123, h_step_27651] at hsum
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Γ₁ × Γ => (g x).1 = κ x.1)
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have hN₁ : (0 : ℝ) < Fintype.card Γ₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hN₂ : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have h_step_33349 : (∑ e : Γ, min ((Finset.univ.filter fun t => κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ)) ≤ (Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card := by
    exact_mod_cast hsum
  have aux_sym_2099 : ∀ e : Γ, min (1 / (Fintype.card Γ : ℝ)) ((Finset.univ.filter fun t => κ t = e).card /
      (Fintype.card Γ₁ : ℝ)) = min ((Finset.univ.filter fun t => κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ) / ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) := by
    intro e
    rw [min_comm _ (Fintype.card Γ₁ : ℝ), ← min_div_div_right (by positivity)]
    congr 1 <;> field_simp
  simp_rw [aux_sym_2099, ← Finset.sum_div] at hle
  have hP := aux_sym_1069.aux_eq_lem_2616 hTR (fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1)
  refine (le_of_eq hP).trans ?_
  simp only [aux_sym_10343.aux_sym_297, Fintype.card_prod, Nat.cast_mul]
  have hcard : ((Finset.univ.filter fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1).card : ℝ) =
      (Fintype.card Γ₁ : ℝ) * Fintype.card Γ - (Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    push_cast at this
    simp only [ne_eq]
    linarith
  have hfin : ((Finset.univ.filter fun p : Γ₁ × Γ => (g p).1 ≠ κ p.1).card : ℝ) /
      ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) ≤ τ := by
    rw [hcard, sub_div, div_self (by positivity)]
    have hnot := aux_eq_lem_11660 hA
    have h3 : aux_sym_297 (fun ω => E' ω = κ (T ω)) ≤
        ((Finset.univ.filter fun x : Γ₁ × Γ => (g x).1 = κ x.1).card : ℝ) /
          ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) :=
      hle.trans (div_le_div_of_nonneg_right h_step_33349 (by positivity))
    have h4 : aux_sym_297 (fun ω => E' ω ≠ κ (T ω)) = 1 - aux_sym_297 (fun ω => E' ω = κ (T ω)) := hnot
    linarith
  convert hfin

end aux_sym_9833
