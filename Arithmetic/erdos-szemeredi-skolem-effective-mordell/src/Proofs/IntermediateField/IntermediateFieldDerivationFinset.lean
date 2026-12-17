module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open IntermediateField

namespace AuxNs6393
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def aux_sym_10687 (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem eq_zero_of_derivation_lem_13 (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ aux_sym_10687 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {M : Type}
  [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))

private theorem aux_eq_zero_lem_897 {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine eq_zero_of_derivation_lem_13 (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have aux_sym_8036 : (Sum.inr i' : 𝓑.AuxNs73 ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.fld_2950, aux_sym_8036, ↓reduceIte]

open Classical in
private def aux_sym_104 [Fintype M] (r : M → ℕ) (h_step_5891 : M → Finset P.L) (h_step_25781 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  h_step_5891 i ∪ h_step_25781.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem subset_of_finset_lem_10 [Fintype M] (r : M → ℕ) (h_step_5891 : M → Finset P.L) (h_step_25781 : Finset K)
    (R : M → Finset P.L) (i : M) :
    h_step_5891 i ∪ h_step_25781.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ aux_sym_104 P r h_step_5891 h_step_25781 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem mem_of_finset_lem_104 [Fintype M] (r : M → ℕ) (h_step_5891 : M → Finset P.L) (h_step_25781 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ aux_sym_104 P r h_step_5891 h_step_25781 R i := by
  unfold aux_sym_104
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem mem_of_finset_lem_30 [Fintype M] (r : M → ℕ) (h_step_5891 : M → Finset P.L) (h_step_25781 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ aux_sym_104 P r h_step_5891 h_step_25781 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem aux_sym_8413 [Fintype M] (r : M → ℕ) (h_step_5891 : M → Finset P.L) (h_step_25781 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ aux_sym_104 P r h_step_5891 h_step_25781 R i) :
    u ∈ h_step_5891 i ∨ (∃ f ∈ h_step_25781, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [aux_sym_104, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem of_finset_lem_237 [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (h_step_5891 : M → Finset P.L)
    (h_step_25781 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ h_step_5891 i, u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ h_step_25781, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    AuxNs6727 (P.pd ∘ Sum.inr) (aux_sym_104 P r h_step_5891 h_step_25781 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [aux_sym_104, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => aux_eq_zero_lem_897 P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.fld_2950, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have aux_sym_8036 : (Sum.inr i' : 𝓑.AuxNs73 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.fld_2950, aux_sym_8036, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.AuxNs73 ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.fld_2950, hli, 𝓑.fld_969]
    · have h1 : (Sum.inr i' : 𝓑.AuxNs73 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.AuxNs73 ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.fld_2950, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def aux_sym_9881 (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem aux_injective_lem_266 (A : Set N) : Function.Injective (aux_sym_9881 A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold aux_sym_9881 at h
  split_ifs at h <;> omega

open Classical in
private theorem aux_lt_lem_1104 (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    aux_sym_9881 A x < aux_sym_9881 A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [aux_sym_9881, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem card_lt_lem_13 (A : Set N) (x : N) : aux_sym_9881 A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold aux_sym_9881
  split_ifs <;> omega

end Order

end AuxNs6393

open Classical AuxNs6393 in
theorem aux_lem_27396 : AuxNs6393 := by
  intro h_step_8321 k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha h_step_5891 h_step_25781 h_step_54160 hc h₀ h₁
  have h₀₁ : ∀ u ∈ h_step_25781 ∪ h_step_54160, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (h_step_8321 k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := aux_sym_9881 (insert o (Set.range j))
  have hr : Function.Injective r := aux_injective_lem_266 _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have h_step_29487 : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := card_lt_lem_13 _ x
    have hy : r y < 2 * Fintype.card M := card_lt_lem_13 _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (h_step_29487 x y).not.mp (by omega)
    have h2 := (h_step_29487 y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {aux_sym_177 P j o a₀ a₁ i}
  refine ⟨aux_sym_104 P r h_step_5891 (h_step_25781 ∪ h_step_54160) R, aux_sym_104 P r' h_step_5891 (h_step_25781 ∪ h_step_54160) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine of_finset_lem_237 P r hr h_step_5891 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [AuxNs3019.AuxNs6255.AuxNs336, h, zero_div]
    · have h_step_10416 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (aux_lt_lem_1104 _ h hi)
      exact (hgen i hi).2 i' h_step_10416 (by rintro rfl; exact lt_irrefl _ hi')
  · exact of_finset_lem_237 P r' hr' h_step_5891 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (subset_of_finset_lem_10 P r h_step_5891 _ R i) (subset_of_finset_lem_10 P r' h_step_5891 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (mem_of_finset_lem_104 P r h_step_5891 _ R h)
    · exact Finset.mem_union_right _ (mem_of_finset_lem_104 P r' h_step_5891 _ _ ((h_step_29487 l i).mpr h))
  · intro i hi
    exact mem_of_finset_lem_30 P r h_step_5891 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ h_step_5891 i ∨ (∃ f ∈ h_step_25781 ∪ h_step_54160, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact aux_sym_8413 P r h_step_5891 _ R hu
      · rcases aux_sym_8413 P r' h_step_5891 _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end AuxNs3019.AuxNs6255

