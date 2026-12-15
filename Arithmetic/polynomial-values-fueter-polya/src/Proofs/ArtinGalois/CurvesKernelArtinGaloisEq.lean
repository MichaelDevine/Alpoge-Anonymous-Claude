module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open IntermediateField

namespace ArtinGaloisKernelNs2
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def artin_galois_eq_lem_10260 (D : Derivation k L L) : IntermediateField k L where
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

private theorem schemes_curves_eq_zero_lem_20 (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ artin_galois_eq_lem_10260 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {M : Type}
  [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))

private theorem artin_galois_eq_zero_lem_382 {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine schemes_curves_eq_zero_lem_20 (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have coeff_ne_zero_of_val_lem : (Sum.inr i' : 𝓑.WittSubspaceNs16 ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.prop_fld_2364, coeff_ne_zero_of_val_lem, ↓reduceIte]

open Classical in
private def mvpolyPolyAbsDef [Fintype M] (r : M → ℕ) (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  h_step_hyp_6744 i ∪ h_step_hyp_29174.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem artin_galois_subset_lem_30 [Fintype M] (r : M → ℕ) (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 : Finset K)
    (R : M → Finset P.L) (i : M) :
    h_step_hyp_6744 i ∪ h_step_hyp_29174.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ mvpolyPolyAbsDef P r h_step_hyp_6744 h_step_hyp_29174 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem artin_galois_mem_lem_1236 [Fintype M] (r : M → ℕ) (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ mvpolyPolyAbsDef P r h_step_hyp_6744 h_step_hyp_29174 R i := by
  unfold mvpolyPolyAbsDef
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem artin_galois_mem_lem_314 [Fintype M] (r : M → ℕ) (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ mvpolyPolyAbsDef P r h_step_hyp_6744 h_step_hyp_29174 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem artin_galois_exists_lem_778 [Fintype M] (r : M → ℕ) (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ mvpolyPolyAbsDef P r h_step_hyp_6744 h_step_hyp_29174 R i) :
    u ∈ h_step_hyp_6744 i ∨ (∃ f ∈ h_step_hyp_29174, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [mvpolyPolyAbsDef, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem artin_galois_prop_of_inj_lem_34 [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (h_step_hyp_6744 : M → Finset P.L)
    (h_step_hyp_29174 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ h_step_hyp_6744 i, u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    CoreArithmeticNs3920 (P.pd ∘ Sum.inr) (mvpolyPolyAbsDef P r h_step_hyp_6744 h_step_hyp_29174 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [mvpolyPolyAbsDef, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => artin_galois_eq_zero_lem_382 P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.prop_fld_2364, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have coeff_ne_zero_of_val_lem : (Sum.inr i' : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.prop_fld_2364, coeff_ne_zero_of_val_lem, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.prop_fld_2364, hli, 𝓑.prop_fld_716]
    · have h1 : (Sum.inr i' : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.prop_fld_2364, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def combinatoricsGraphDef_614 (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem inj_eq_lem_358 (A : Set N) : Function.Injective (combinatoricsGraphDef_614 A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold combinatoricsGraphDef_614 at h
  split_ifs at h <;> omega

open Classical in
private theorem artin_galois_lt_lem_762 (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    combinatoricsGraphDef_614 A x < combinatoricsGraphDef_614 A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [combinatoricsGraphDef_614, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem card_lt_lem_26 (A : Set N) (x : N) : combinatoricsGraphDef_614 A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold combinatoricsGraphDef_614
  split_ifs <;> omega

end Order

end ArtinGaloisKernelNs2

open Classical ArtinGaloisKernelNs2 in
theorem artin_galois_ne_zero_lem_732 : ArtinGaloisKernelNs2 := by
  intro h_mem_hyp_686 k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha h_step_hyp_6744 h_step_hyp_29174 h_step_hyp_61210 hc h₀ h₁
  have h₀₁ : ∀ u ∈ h_step_hyp_29174 ∪ h_step_hyp_61210, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (h_mem_hyp_686 k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := combinatoricsGraphDef_614 (insert o (Set.range j))
  have hr : Function.Injective r := inj_eq_lem_358 _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have h_iff_hyp_48 : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := card_lt_lem_26 _ x
    have hy : r y < 2 * Fintype.card M := card_lt_lem_26 _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (h_iff_hyp_48 x y).not.mp (by omega)
    have h2 := (h_iff_hyp_48 y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {artin_galois_eq_lem_56 P j o a₀ a₁ i}
  refine ⟨mvpolyPolyAbsDef P r h_step_hyp_6744 (h_step_hyp_29174 ∪ h_step_hyp_61210) R, mvpolyPolyAbsDef P r' h_step_hyp_6744 (h_step_hyp_29174 ∪ h_step_hyp_61210) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine artin_galois_prop_of_inj_lem_34 P r hr h_step_hyp_6744 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [Corollaries.Curves.MatrixLinearNs108, h, zero_div]
    · have h_step_hyp_11820 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (artin_galois_lt_lem_762 _ h hi)
      exact (hgen i hi).2 i' h_step_hyp_11820 (by rintro rfl; exact lt_irrefl _ hi')
  · exact artin_galois_prop_of_inj_lem_34 P r' hr' h_step_hyp_6744 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (artin_galois_subset_lem_30 P r h_step_hyp_6744 _ R i) (artin_galois_subset_lem_30 P r' h_step_hyp_6744 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (artin_galois_mem_lem_1236 P r h_step_hyp_6744 _ R h)
    · exact Finset.mem_union_right _ (artin_galois_mem_lem_1236 P r' h_step_hyp_6744 _ _ ((h_iff_hyp_48 l i).mpr h))
  · intro i hi
    exact artin_galois_mem_lem_314 P r h_step_hyp_6744 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ h_step_hyp_6744 i ∨ (∃ f ∈ h_step_hyp_29174 ∪ h_step_hyp_61210, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact artin_galois_exists_lem_778 P r h_step_hyp_6744 _ R hu
      · rcases artin_galois_exists_lem_778 P r' h_step_hyp_6744 _ _ hu with h | h | h | h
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

end Corollaries.Curves

