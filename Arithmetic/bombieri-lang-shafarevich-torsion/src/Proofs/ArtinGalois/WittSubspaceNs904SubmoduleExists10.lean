import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

noncomputable section

namespace Arithmetic2.WittSubspaceNs904

namespace ArtinGaloisNs1180

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem submodule_exists_lem_10 {A B : Set L} (h : A ⊆ B) : IsSubmoduleValAbsLtPred k O l A ≤ IsSubmoduleValAbsLtPred k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem artin_galois_mem_lem_1052 {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ IsSubmoduleValAbsLtPred k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ IsSubmoduleValAbsLtPred k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_step_hyp_21172⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, h_step_hyp_21172⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact submodule_exists_lem_10 (by simp) hxS
    · exact submodule_exists_lem_10 (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem artin_galois_ne_zero_lem_364 {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ IsSubmoduleValAbsLtPred k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ IsSubmoduleValAbsLtPred k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ IsSubmoduleValAbsLtPred k O l S) := by
    intro z hz
    by_cases h_step_hyp_21172 : z = 0
    · exact ⟨∅, by simp, fun h => (h h_step_hyp_21172).elim⟩
    · obtain ⟨S, hS, hm⟩ := artin_galois_mem_lem_1052 (h z hz h_step_hyp_21172)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz h_step_hyp_21172 => submodule_exists_lem_10 ?_ (hm z hz h_step_hyp_21172)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem matrix_linear_mem_of_mvpoly_poly_lem {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : IsArtinGaloisNeZeroPred14 k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ IsSubmoduleValAbsLtPred k O l T) :
    r x ∈ IsSubmoduleValAbsLtPred k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_step_hyp_21172⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz h_step_hyp_21172
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem artin_galois_exists_lem_290 (h_step_hyp_13192 : PolyDerivCoeffStruct2) (h_le_hyp_5486 : ArtinGaloisStruct272) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValNeZeroPred O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, IsArtinGaloisNeZeroPred14 k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_step_hyp_21172 => submodule_exists_lem_10 ?_ (h_step_hyp_13192 k L O l _ z hk hl h_step_hyp_21172 (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let CoreArithmeticNs3744 : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed CoreArithmeticNs3744 := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have h_mem_hyp_3332 : ∀ x ∈ F', x ∈ CoreArithmeticNs3744 := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have h_mem_hyp_2020 : ∀ y ∈ E, y ∈ CoreArithmeticNs3744 := fun y hy => h_mem_hyp_3332 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have h_mem_hyp_2818 : ∀ y ∈ s, y ∈ CoreArithmeticNs3744 := fun y hy => h_mem_hyp_3332 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, h_step_hyp_46970, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ CoreArithmeticNs3744, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (primeDef_174 k z, (l z : L)) ∈ IsSubmoduleValAbsLtPred k O l CoreArithmeticNs3744 := by
      by_cases htF : IsAlgebraic F' t
      · have h_mem_hyp_1166 : t ∈ CoreArithmeticNs3744 := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ CoreArithmeticNs3744 := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_mem_hyp_2020 x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact h_mem_hyp_1166
            · exact h_mem_hyp_2818 x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_step_hyp_21172 => ?_⟩
        exact h_step_hyp_13192 k L O l CoreArithmeticNs3744 z hk hl h_step_hyp_21172
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := CoreArithmeticNs3744.toSubalgebra) hle (hT z hz))
      · have matrix_linear_mem_lem_1702 : Transcendental CoreArithmeticNs3744 t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin CoreArithmeticNs3744 {t}).restrictScalars k
        have h_mem_hyp_378 : ∀ y ∈ CoreArithmeticNs3744, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin CoreArithmeticNs3744 {t}) (⟨y, hy⟩ : CoreArithmeticNs3744)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_mem_hyp_378 x (h_mem_hyp_2020 x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin CoreArithmeticNs3744 {x} (Set.mem_singleton x)
            · exact h_mem_hyp_378 x (h_mem_hyp_2818 x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (primeDef_174 k z, (l z : L)) ∈ IsSubmoduleValAbsLtPred k O l G := fun z hz h_step_hyp_21172 =>
          h_step_hyp_13192 k L O l G z hk hl h_step_hyp_21172
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, h_step_hyp_57512, hS⟩ := artin_galois_ne_zero_lem_364 T (fun z => (primeDef_174 k z, (l z : L))) hG
        obtain ⟨r1, h_step_hyp_46970, hr1⟩ := h_le_hyp_5486 k L O l CoreArithmeticNs3744 t S hk hl matrix_linear_mem_lem_1702 fun z hz => h_step_hyp_57512 hz
        exact ⟨r1, h_step_hyp_46970, fun z hz h_step_hyp_21172 => matrix_linear_mem_of_mvpoly_poly_lem (zero_mem CoreArithmeticNs3744) ⟨h_step_hyp_46970, hr1⟩ (hS z hz h_step_hyp_21172)⟩
    obtain ⟨S, h_step_hyp_13658, hS⟩ := artin_galois_ne_zero_lem_364 T (fun z => r1 (primeDef_174 k z, (l z : L))) hr1
    obtain ⟨r2, h_step_hyp_36342, norm_le_lem_480⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (h_step_hyp_13658 hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz h_step_hyp_21172 => matrix_linear_mem_of_mvpoly_poly_lem (zero_mem E) ⟨h_step_hyp_36342, norm_le_lem_480⟩ (hS z hz h_step_hyp_21172)⟩
    rw [LinearMap.comp_apply, h_step_hyp_46970 y (h_mem_hyp_2020 y hy), h_step_hyp_36342 y hy]

end ArtinGaloisNs1180

open ArtinGaloisNs1180 in
theorem artin_galois_eq_lem_9874 : ArtinGaloisNs266 := by
  intro h_step_hyp_13192 h_le_hyp_5486 k L _ _ _ _ _ O l E T hk hl
  exact artin_galois_exists_lem_290 h_step_hyp_13192 h_le_hyp_5486 E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end Arithmetic2.WittSubspaceNs904
