module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3388
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_8605 {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace IntermediateFieldFinsetNs

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def finsetDef_66 (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem eq_of_finset_lem_286 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' finsetDef_66 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [finsetDef_66, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem of_finset_lem_349 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → finsetDef_66 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end IntermediateFieldFinsetNs

open IntermediateFieldFinsetNs in
theorem finset_card_eq_lem_24 {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, h_step_4156⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [finsetDef_66, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have h_step_51209 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A ∅) := (Finset.mem_filter.1 hA).2
  have h_step_17531 : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' finsetDef_66 A ∅ := by
      rw [eq_of_finset_lem_286]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra aux_sym_6778
      have h_step_35346 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 (insert j A) ∅) := by
        have : finsetDef_66 (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (finsetDef_66 A ∅) := by
          simp [finsetDef_66, Set.image_insert_eq]
        rw [this]
        exact h_step_51209.insert (by rw [← hr]; exact aux_sym_6778)
      have := h_step_4156 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_35346⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', h_step_19863, h_step_28030⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, h_step_51209⟩⟩
  obtain ⟨h_step_52583, h_step_24740⟩ := Finset.mem_filter.1 h_step_19863
  rw [Finset.mem_powerset] at h_step_52583
  have hB := of_finset_lem_349 Y ξ A T' h_step_24740
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases h_step_23382 : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, h_step_23382⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra aux_sym_6778
      have h_step_35346 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A (insert t T')) := by
        have : finsetDef_66 A (insert t T') = insert (Sum.inr t) (finsetDef_66 A T') := by
          simp [finsetDef_66, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact h_step_24740.insert (by rw [eq_of_finset_lem_286]; exact aux_sym_6778)
      have := h_step_28030 (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht h_step_52583), h_step_35346⟩)
      rw [Finset.card_insert_of_notMem h_step_23382] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', h_step_52583, hcard, hbasis, h_step_17531⟩

end AuxNs3019.AuxNs3294.AuxNs3388
