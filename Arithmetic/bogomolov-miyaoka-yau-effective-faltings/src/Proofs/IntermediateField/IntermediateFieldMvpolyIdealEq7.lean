import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldMvpolyNs63

open MvPolynomial

theorem ring_hom_eq_of_mvpoly_lem {k ι : Type} [Field k] (σ : k ≃+* k) (p : MvPolynomial ι k)
    (h : ∀ c ∈ p.coeffs, σ c = c) : map (σ : k →+* k) p = p := by
  ext m
  rw [coeff_map]
  by_cases hm : p.coeff m = 0
  · rw [hm, map_zero]
  · exact h _ (coeff_mem_coeffs m hm)

theorem finset_eq_lem_161 (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (f : F) : ∃ S : Finset F, f ∈ S ∧ IntermediateField.adjoin k (S : Set F) = ⊤ := by
  classical
  obtain ⟨x, -, hfin⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  let K := IntermediateField.adjoin k ({x} : Set F)
  let b := Module.finBasis K F
  refine ⟨insert f (insert x (Finset.univ.image fun i => b i)), Finset.mem_insert_self _ _, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hK : K ≤ IntermediateField.adjoin k
      ((insert f (insert x (Finset.univ.image fun i => b i)) : Finset F) : Set F) := by
    apply IntermediateField.adjoin.mono
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp
  rw [← b.sum_repr y]
  refine IntermediateField.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine IntermediateField.mul_mem _ (hK (b.repr y i).2) (IntermediateField.subset_adjoin _ _ ?_)
  simp

theorem ring_hom_alg_hom_eq_of_intermediate_field_lem (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset F)
    (hS : IntermediateField.adjoin k (S : Set F) = ⊤) : ∃ s : Finset k, ∀ σ : k ≃+* k,
    (∀ c ∈ s, σ c = c) → ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧
      ∀ z ∈ S, j z = z := by
  classical
  let φ : MvPolynomial S k →ₐ[k] F := aeval fun z : S => (z : F)
  let I : Ideal (MvPolynomial S k) := RingHom.ker φ.toRingHom
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian I : I.FG)
  refine ⟨t.biUnion coeffs, fun σ hσ => ?_⟩
  let e : MvPolynomial S k ≃+* MvPolynomial S k := mapEquiv S σ
  have hfix : ∀ g ∈ t, e g = g := fun g hg => ring_hom_eq_of_mvpoly_lem σ g fun c hc =>
    hσ c (Finset.mem_biUnion.mpr ⟨g, hg, hc⟩)
  have hI : I = I.map (e : MvPolynomial S k →+* MvPolynomial S k) := by
    have ht' : Ideal.span (t : Set (MvPolynomial S k)) = I := ht
    rw [← ht', Ideal.map_span]
    congr 1
    ext g
    constructor
    · intro hg
      exact ⟨g, hg, hfix g hg⟩
    · rintro ⟨g', hg', rfl⟩
      rw [RingEquiv.coe_toRingHom, hfix g' hg']
      exact hg'
  let A := MvPolynomial S k ⧸ I
  let _ : Algebra A F := (RingHom.kerLift φ.toRingHom).toAlgebra
  have aux_sym_1068 : ∀ p, algebraMap A F (Ideal.Quotient.mk I p) = φ p := fun p =>
    RingHom.kerLift_mk φ.toRingHom p
  have : FaithfulSMul A F :=
    (faithfulSMul_iff_algebraMap_injective A F).mpr (RingHom.kerLift_injective φ.toRingHom)
  have hrange : ∀ r ∈ Algebra.adjoin k (S : Set F), ∃ a : A, algebraMap A F a = r := by
    intro r hr
    have hr' : r ∈ Algebra.adjoin k (Set.range fun z : S => (z : F)) := by
      have h_step_34500 : (Set.range fun z : S => (z : F)) = (S : Set F) := by ext; simp
      rwa [h_step_34500]
    rw [Algebra.adjoin_range_eq_range_aeval] at hr'
    obtain ⟨p, rfl⟩ := hr'
    exact ⟨Ideal.Quotient.mk I p, aux_sym_1068 p⟩
  have : IsFractionRing A F := by
    refine IsFractionRing.of_field A F fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k (S : Set F) := by rw [hS]; trivial
    obtain ⟨r, hr, s', hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    obtain ⟨a, rfl⟩ := hrange r hr
    obtain ⟨b, rfl⟩ := hrange s' hs'
    exact ⟨a, b, rfl⟩
  let q : A ≃+* A := Ideal.quotientEquiv I I e hI
  refine ⟨IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F) q, fun c => ?_, fun z hz => ?_⟩
  · have h1 : algebraMap k F c = algebraMap A F (Ideal.Quotient.mk I (C c)) := by
      rw [aux_sym_1068]; simp [φ]
    have h2 : algebraMap k F (σ c) = algebraMap A F (Ideal.Quotient.mk I (C (σ c))) := by
      rw [aux_sym_1068]; simp [φ]
    rw [h1, h2, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (fun p => algebraMap A F (Ideal.Quotient.mk I p)) (map_C (σ : k →+* k) c)
  · have h1 : z = algebraMap A F (Ideal.Quotient.mk I (X ⟨z, hz⟩)) := by
      rw [aux_sym_1068]; simp [φ]
    rw [h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (fun p => algebraMap A F (Ideal.Quotient.mk I p)) (map_X (σ : k →+* k) _)

end aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldMvpolyNs63

namespace aux_sym_5167.AuxNs6291.AuxNs4657

theorem aux_lem_1787 : auxDef_646 := by
  intro _ k F _ _ _ _ f
  obtain ⟨S, aux_sym_3593, hS⟩ := IntermediateFieldMvpolyNs63.finset_eq_lem_161 k F f
  obtain ⟨s, hs⟩ := IntermediateFieldMvpolyNs63.ring_hom_alg_hom_eq_of_intermediate_field_lem k F S hS
  refine ⟨s, fun σ hσ => ?_⟩
  obtain ⟨j, hj, h_step_47315⟩ := hs σ hσ
  exact ⟨j, hj, h_step_47315 f aux_sym_3593⟩

end aux_sym_5167.AuxNs6291.AuxNs4657
