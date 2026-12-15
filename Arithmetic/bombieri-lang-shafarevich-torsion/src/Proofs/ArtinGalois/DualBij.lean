module
public import Proofs.PolynomialRings.DualPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs2844
open Cardinal Polynomial IntermediateField

variable [Algebra ArtinGaloisStruct462 ℂ]

def bijDef {X : Type} [Field X] [Algebra ArtinGaloisStruct462 X] (j : X →ₐ[ArtinGaloisStruct462] ℂ) : X ≃ₐ[ArtinGaloisStruct462] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem artin_galois_eq_lem_4360 {A : IntermediateField ArtinGaloisStruct462 ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem extend_2 (hX : IsArtinGaloisExistsPred372) (B : IntermediateField ArtinGaloisStruct462 ℂ) [Countable B] (j : B →ₐ[ArtinGaloisStruct462] ℂ) :
    ∃ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (bijDef j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((artin_galois_eq_lem_4360 hs).trans (artin_galois_eq_lem_4360 ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (bijDef j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem artin_galois_eq_lem_36 (hX : IsArtinGaloisExistsPred372) (E : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [Countable E] (i i' : E →ₐ[ArtinGaloisStruct462] ℂ) :
    ∃ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (bijDef i).toEquiv
  obtain ⟨σ, hσ⟩ := extend_2 hX i.fieldRange (i'.comp (bijDef i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (bijDef i y)
  rw [show ((bijDef i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem artin_galois_mem_lem_1382 (hX : IsArtinGaloisExistsPred372) (E : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [Countable E]
    (i : E →ₐ[ArtinGaloisStruct462] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (bijDef i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have IsPolyCoeffNatDegLePred6 : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have h_card_hyp_132 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_36 hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars ArtinGaloisStruct462) (j.restrictScalars ArtinGaloisStruct462)
    have h_step_hyp_40506 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (h_step_hyp_40506 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, val_prod_le_lem_4⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, coeff_ne_zero_of_val_lem⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [artin_galois_eq_lem_4360 val_prod_le_lem_4, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_step_hyp_31414, h_step_hyp_22064⟩ := hX A A (AlgEquiv.refl) t t _ _ val_prod_le_lem_4 val_prod_le_lem_4
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have h_step_hyp_40506 : σ a = a₂ := by
      have h := h_step_hyp_22064 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine coeff_ne_zero_of_val_lem (h_step_hyp_40506 ▸ ha σ fun y => ?_)
    exact h_step_hyp_31414 ⟨i y, hmem y⟩

theorem artin_galois_eq_lem_7090 (hX : IsArtinGaloisExistsPred372) : IsCoreArithmeticEqPred3026 := by
  unfold IsCoreArithmeticEqPred3026 ArtinGaloisNs2844
  intro _ E _ _ _ i
  exact ⟨fun a ha => artin_galois_mem_lem_1382 hX E i a ha, fun i' => artin_galois_eq_lem_36 hX E i i'⟩

end ArtinGaloisNs2844

public theorem artin_galois_eq_lem_5664 : IsCoreArithmeticEqPred3026 :=
  ArtinGaloisNs2844.artin_galois_eq_lem_7090 ArtinGaloisNs2844.polynomial_rings_eq_lem_7036

end Arithmetic2.AbelianHeights.Dual
