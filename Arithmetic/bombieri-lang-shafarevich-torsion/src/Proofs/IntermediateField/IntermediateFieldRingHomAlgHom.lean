import Mathlib
set_option autoImplicit false

namespace aux_sym_7646.B.aux_sym_7618
open Set AlgebraicIndependent
variable {A L L' : Type} [Field A] [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev aux_sym_1701 (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y
theorem aux_lem_18936 (h : y ∈ S) : aux_sym_1701 S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem aux_sym_2284 (f : L →+* L') (h : aux_sym_1701 S y) : aux_sym_1701 (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem aux_lem_1861 [Algebra A L] : aux_sym_1701 (range (algebraMap A L)) y ↔ IsAlgebraic A y := by
  rw [aux_sym_1701, ← RingHom.coe_range, Subring.closure_eq]
  exact isAlgebraic_ringHom_iff_of_comp_eq (RingEquiv.ofBijective (algebraMap A L).rangeRestrict
    ⟨(algebraMap A L).rangeRestrict.injective, RingHom.rangeRestrict_surjective _⟩) (RingHom.id L) Function.injective_id rfl
theorem alg_hom_lem_169 [Algebra A L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis A t) (y : L) : aux_sym_1701 (range (algebraMap A L) ∪ range t) y := by
  rw [aux_sym_1701, ← Algebra.adjoin_eq_ring_closure]
  exact h.isAlgebraic.isAlgebraic y
theorem top {Ω ι : Type} [Field Ω] [Algebra A L] [Algebra Ω L'] {φ : A →+* Ω} {j : L →+* L'} (h : ∀ c, j (algebraMap A L c) = algebraMap Ω L' (φ c))
    (t : IntermediateField.adjoin Ω (range j) = ⊤) {g : ι → L} (hg : IntermediateField.adjoin A (range g) = ⊤) : IntermediateField.adjoin Ω (range (j ∘ g)) = ⊤ :=
  top_unique (t.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun r => (IntermediateField.adjoin_le_iff
    (T := ((IntermediateField.adjoin Ω (range (j ∘ g))).toSubfield.comap j).toIntermediateField fun c =>
      Subfield.mem_comap.2 (by rw [h]; exact IntermediateField.algebraMap_mem _ _))).2
    (range_subset_iff.2 fun l => IntermediateField.subset_adjoin Ω (range (j ∘ g)) ⟨l, rfl⟩) (hg.ge (IntermediateField.mem_top (x := r))))))

variable [CharZero L]
theorem aux_sym_5142 : aux_sym_1701 S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem aux_sym_1701.trans (h : aux_sym_1701 S y) (h' : ∀ s ∈ S, aux_sym_1701 S' s) : aux_sym_1701 S' y :=
  aux_sym_5142.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => aux_sym_5142.1 (h' s m)) (aux_sym_5142.1 h))
theorem aux_lem_3341 [Algebra (AlgebraicClosure ℚ) L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis (AlgebraicClosure ℚ) t) (y : L) : aux_sym_1701 (range t) y :=
  (alg_hom_lem_169 h y).trans (by
    rintro _ (⟨c, rfl⟩ | m)
    · exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c)).ringHom_of_comp_eq (Int.castRingHom _)
        (algebraMap (AlgebraicClosure ℚ) L) Int.cast_injective (RingHom.ext_int _ _)
    · exact aux_lem_18936 m)
end aux_sym_7646.B.aux_sym_7618
