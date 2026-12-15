module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
namespace PolynomialRingsNs1782
open Cardinal Polynomial IntermediateField

theorem polynomial_rings_eq_lem_7036 (A A' : IntermediateField ℚ ℂ) (φ : A ≃ₐ[ℚ] A') {ι κ : Type} (v : ι → ℂ) (w : κ → ℂ)
    (core_arithmetic_eq_lem_15176 : IsTranscendenceBasis A v) (hw : IsTranscendenceBasis A' w) (e : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l) := by
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v core_arithmetic_eq_lem_15176
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let ψ : Algebra.adjoin A (Set.range v) ≃+* Algebra.adjoin A' (Set.range w) :=
    core_arithmetic_eq_lem_15176.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.renameEquiv A e).toRingEquiv.trans
      ((MvPolynomial.mapEquiv κ φ.toRingEquiv).trans hw.1.aevalEquiv.toRingEquiv))
  let σ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ ψ
  refine ⟨σ₀, fun x => ?_, fun l => ?_⟩
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ (algebraMap A _ x)
    have h1 : ψ (algebraMap A _ x) = algebraMap A' _ (φ x) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq]
      exact hw.1.aevalEquiv.commutes _
    rw [h1] at h
    exact h
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
    have hX : core_arithmetic_eq_lem_15176.1.aevalEquiv.symm ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = MvPolynomial.X l := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      exact (core_arithmetic_eq_lem_15176.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _) |>.symm
    have h1 : (ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : ℂ) = w (e l) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, hX,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]
      exact (hw.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    exact h.trans h1

def bijDef {X : Type} [Field X] [Algebra ℚ X] (j : X →ₐ[ℚ] ℂ) : X ≃ₐ[ℚ] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem artin_galois_eq_lem_4360 {A : IntermediateField ℚ ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem extend_2 (B : IntermediateField ℚ ℂ) [Countable B] (j : B →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : B, σ x = j x := by
  have : Countable j.fieldRange := Countable.of_equiv B (bijDef j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((artin_galois_eq_lem_4360 hs).trans (artin_galois_eq_lem_4360 ht).symm)
  obtain ⟨σ, hσ, -⟩ := polynomial_rings_eq_lem_7036 B j.fieldRange (bijDef j) _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem artin_galois_eq_lem_36 (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i i' : E →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y, σ (i y) = i' y := by
  have : Countable i.fieldRange := Countable.of_equiv E (bijDef i).toEquiv
  obtain ⟨σ, hσ⟩ := extend_2 i.fieldRange (i'.comp (bijDef i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (bijDef i y)
  rw [show ((bijDef i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem artin_galois_mem_lem_1382 (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i : E →ₐ[ℚ] ℂ) (a : ℂ)
    (ha : ∀ σ : ℂ ≃+* ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  have : Countable A := Countable.of_equiv E (bijDef i).toEquiv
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
      push Not at h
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
      simp
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_36 (adjoin A {a}) ((adjoin A {a}).val : adjoin A {a} →+* ℂ).toRatAlgHom
      (j : adjoin A {a} →+* ℂ).toRatAlgHom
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
      push Not at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      have := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [artin_galois_eq_lem_4360 val_prod_le_lem_4, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_step_hyp_31414, h_step_hyp_22064⟩ := polynomial_rings_eq_lem_7036 A A AlgEquiv.refl _ _ val_prod_le_lem_4 val_prod_le_lem_4
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have h_step_hyp_40506 : σ a = a₂ := by
      have h := h_step_hyp_22064 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    exact coeff_ne_zero_of_val_lem (h_step_hyp_40506 ▸ ha σ fun y => h_step_hyp_31414 ⟨i y, hmem y⟩)

end PolynomialRingsNs1782

open PolynomialRingsNs1782 in
public theorem polynomial_rings_eq_lem_828 : IsArtinGaloisExistsPred110 := by
  intro B _
  refine ⟨fun j => ?_, fun z hz => ?_⟩
  · obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_36 B (B.subtype : B →+* ℂ).toRatAlgHom j.toRatAlgHom
    exact ⟨σ, hσ⟩
  · obtain ⟨y, rfl⟩ := artin_galois_mem_lem_1382 B (B.subtype : B →+* ℂ).toRatAlgHom z
      fun σ hσ => hz σ fun y hy => hσ ⟨y, hy⟩
    exact y.2

end Arithmetic2.AbelianHeights.RelativeForm
