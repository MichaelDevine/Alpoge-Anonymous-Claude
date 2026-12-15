module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1502
open Arithmetic2.V.EffectiveForm

theorem artin_galois_prop_lem_856 {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace ArtinGaloisNs2922

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def polynomialRingsDef_196 (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem polynomial_rings_eq_lem_5016 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' polynomialRingsDef_196 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [polynomialRingsDef_196, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem polynomial_rings_eq_lem_6418 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → polynomialRingsDef_196 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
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

end ArtinGaloisNs2922

open ArtinGaloisNs2922 in
theorem card_exists_lem_58 {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, h_step_hyp_4738⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [polynomialRingsDef_196, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have h_submodule_hyp_62 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A ∅) := (Finset.mem_filter.1 hA).2
  have h_step_hyp_19808 : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' polynomialRingsDef_196 A ∅ := by
      rw [polynomial_rings_eq_lem_5016]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra matrix_linear_mem_lem_1702
      have h_mem_hyp_2722 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 (insert j A) ∅) := by
        have : polynomialRingsDef_196 (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (polynomialRingsDef_196 A ∅) := by
          simp [polynomialRingsDef_196, Set.image_insert_eq]
        rw [this]
        exact h_submodule_hyp_62.insert (by rw [← hr]; exact matrix_linear_mem_lem_1702)
      have := h_step_hyp_4738 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mem_hyp_2722⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', h_step_hyp_22472, h_step_hyp_31782⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, h_submodule_hyp_62⟩⟩
  obtain ⟨h_step_hyp_59430, h_step_hyp_27992⟩ := Finset.mem_filter.1 h_step_hyp_22472
  rw [Finset.mem_powerset] at h_step_hyp_59430
  have hB := polynomial_rings_eq_lem_6418 Y ξ A T' h_step_hyp_27992
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases h_mem_hyp_1858 : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, h_mem_hyp_1858⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra matrix_linear_mem_lem_1702
      have h_mem_hyp_2722 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A (insert t T')) := by
        have : polynomialRingsDef_196 A (insert t T') = insert (Sum.inr t) (polynomialRingsDef_196 A T') := by
          simp [polynomialRingsDef_196, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact h_step_hyp_27992.insert (by rw [polynomial_rings_eq_lem_5016]; exact matrix_linear_mem_lem_1702)
      have := h_step_hyp_31782 (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht h_step_hyp_59430), h_mem_hyp_2722⟩)
      rw [Finset.card_insert_of_notMem h_mem_hyp_1858] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', h_step_hyp_59430, hcard, hbasis, h_step_hyp_19808⟩

end Corollaries.LogCotangent.ArtinGaloisNs1502
