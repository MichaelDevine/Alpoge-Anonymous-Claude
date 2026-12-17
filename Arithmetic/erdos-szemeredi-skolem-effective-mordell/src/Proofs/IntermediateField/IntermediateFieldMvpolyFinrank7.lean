module
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module IntermediateField MvPolynomial

namespace AuxNs1853

variable {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F] {a : L →+* aux_sym_7787}
  {ψ : K →+* F} {g : ℕ} {x : Fin g → K}

theorem aux_lem_10619 (aux_sym_446 : AuxNs3603 a ψ) (h : AlgebraicIndependent aux_sym_7787 (ψ ∘ x)) :
    AlgebraicIndependent L x :=
  h.of_ringHom_of_comp_eq a ψ a.injective aux_sym_446.1.symm

theorem aux_mem_lem_1837 (aux_sym_446 : AuxNs3603 a ψ) {c : K} (hc : c ∈ adjoin L (Set.range x)) :
    ψ c ∈ adjoin aux_sym_7787 (Set.range (ψ ∘ x)) := by
  letI : Algebra L aux_sym_7787 := a.toAlgebra
  letI : Algebra L F := ((algebraMap aux_sym_7787 F).comp a).toAlgebra
  haveI : IsScalarTower L aux_sym_7787 F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_20216 : K →ₐ[L] F := { ψ with commutes' := fun l => RingHom.congr_fun aux_sym_446.1 l }
  have h1 : h_step_20216 c ∈ (adjoin L (Set.range x)).map h_step_20216 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (h_step_20216 '' Set.range x) ≤ (adjoin aux_sym_7787 (Set.range (ψ ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin aux_sym_7787 _ ⟨j, rfl⟩
  exact h2 h1

theorem aux_lem_33299 (aux_sym_446 : AuxNs3603 a ψ) (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin aux_sym_7787 (Set.range (ψ ∘ x))) F := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin aux_sym_7787 (Set.range (ψ ∘ x))
  let b := Module.finBasis K₀ K
  let f : K₀ →+* M := (ψ.comp (algebraMap K₀ K)).codRestrict M fun c => aux_mem_lem_1837 aux_sym_446 c.2
  have hint : ∀ i, IsIntegral M (ψ (b i)) := fun i =>
    IsIntegral.map_of_comp_eq f ψ (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (b i))
  let N := adjoin M (Set.range (ψ ∘ b))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap aux_sym_7787 F) ∪ Set.range ψ) := aux_sym_446.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap aux_sym_7787 F q, M.algebraMap_mem q⟩
    · rw [← b.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (b.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem lin_indep_lem_49 (aux_sym_446 : AuxNs3603 a ψ) (hind : AlgebraicIndependent L x) {n : ℕ} {k : Fin n → K}
    (hk : LinearIndependent (adjoin L (Set.range x)) k) :
    LinearIndependent (adjoin aux_sym_7787 (Set.range (ψ ∘ x))) (ψ ∘ k) := by
  classical
  letI : Algebra L aux_sym_7787 := a.toAlgebra
  have aux_sym_8385 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent aux_sym_7787 (ψ ∘ e) := by
    have h := aux_sym_446.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap aux_sym_7787 F).toAlgebra = ‹Algebra aux_sym_7787 F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have aux_sym_8159 : ∀ P : Fin n → MvPolynomial (Fin g) aux_sym_7787,
      ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 → ∀ i, P i = 0 := by
    intro P hP
    set S : Finset (Fin g →₀ ℕ) := Finset.univ.biUnion fun i => (P i).support
    let mono : (Fin g →₀ ℕ) → K := fun α => α.prod fun j m => x j ^ m
    let e : Fin n × S → K := fun p => mono p.2.1 * k p.1
    have hmono : ∀ α, ψ (mono α) = α.prod fun j m => (ψ ∘ x) j ^ m := fun α => by
      simp [mono, Finsupp.prod, map_prod, map_pow]
    have he : LinearIndependent L e := by
      rw [Fintype.linearIndependent_iff]
      intro l hl p
      let Q : Fin n → MvPolynomial (Fin g) L := fun i => ∑ α : S, monomial α.1 (l (i, α))
      have h_step_56023 : ∀ i, aeval x (Q i) ∈ adjoin L (Set.range x) := fun i =>
        IntermediateField.algebra_adjoin_le_adjoin L _
          (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q i, rfl⟩)
      have hc := Fintype.linearIndependent_iff.mp hk (fun i => ⟨aeval x (Q i), h_step_56023 i⟩) (by
        rw [← hl]
        simp only [Q, map_sum, aeval_monomial, Finset.sum_mul, Fintype.sum_prod_type, Algebra.smul_def,
          IntermediateField.algebraMap_apply, e, mono, mul_assoc])
      have hQ : Q p.1 = 0 := (algebraicIndependent_iff.mp hind) _ (congrArg Subtype.val (hc p.1))
      have h := congrArg (fun q => q.coeff p.2.1) hQ
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h
      rw [Finset.sum_eq_single p.2 (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
      exact h
    have h_step_17533 : LinearIndependent aux_sym_7787 (ψ ∘ e) := by
      let eq := Fintype.equivFin (Fin n × S)
      have h1 := (aux_sym_8385 _ (e ∘ eq.symm) (he.comp _ eq.symm.injective)).comp _ eq.injective
      convert h1 using 1
      funext p
      simp
    have aux_sym_4200 : ∀ i, aeval (ψ ∘ x) (P i) = ∑ α : S, algebraMap aux_sym_7787 F ((P i).coeff α.1) * ψ (mono α.1) := by
      intro i
      rw [Finset.sum_coe_sort S (fun α => algebraMap aux_sym_7787 F ((P i).coeff α) * ψ (mono α))]
      conv_lhs => rw [MvPolynomial.as_sum (P i)]
      rw [map_sum]
      rw [Finset.sum_subset (s₂ := S) (f := fun α => aeval (ψ ∘ x) (monomial α ((P i).coeff α)))
        (fun α hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩)
        (fun α _ hα => by rw [aeval_monomial, MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [aeval_monomial, hmono]
    have hz := Fintype.linearIndependent_iff.mp h_step_17533 (fun p => (P p.1).coeff p.2.1) (by
      rw [← hP]
      simp only [aux_sym_4200, Finset.sum_mul, Fintype.sum_prod_type, Function.comp_apply, e, map_mul,
        Algebra.smul_def, mul_assoc])
    intro i
    ext α
    show (P i).coeff α = 0
    by_cases hα : α ∈ S
    · exact hz (i, ⟨α, hα⟩)
    · exact MvPolynomial.notMem_support_iff.mp fun h => hα (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have h_step_43002 : ∀ i, ∃ r ∈ Algebra.adjoin aux_sym_7787 (Set.range (ψ ∘ x)), ∃ s ∈ Algebra.adjoin aux_sym_7787 (Set.range (ψ ∘ x)),
      s ≠ 0 ∧ (m i : F) = r / s := by
    intro i
    obtain ⟨r, hr, s, hs, he⟩ := mem_adjoin_iff_div.mp (m i).2
    by_cases h0 : s = 0
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, zero_div]
    · exact ⟨r, hr, s, hs, h0, he⟩
  choose r hr s hs hs0 hrs using h_step_43002
  set D := ∏ j, s j with h_step_7547
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs0 j
  have hmem : ∀ i, D * (m i : F) ∈ Algebra.adjoin aux_sym_7787 (Set.range (ψ ∘ x)) := by
    intro i
    have hsplit : D = s i * ∏ j ∈ Finset.univ.erase i, s j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have aux_sym_1515 : D * (m i : F) = r i * ∏ j ∈ Finset.univ.erase i, s j := by
      rw [hrs i, hsplit]
      field_simp [hs0 i]
    rw [aux_sym_1515]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hs j)
  simp only [Algebra.adjoin_range_eq_range_aeval] at hmem
  choose P hP using fun i => (AlgHom.mem_range _).mp (hmem i)
  have hsum : ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 := by
    simp only [hP, mul_assoc, ← Finset.mul_sum]
    have hm' : ∑ i, (m i : F) * ψ (k i) = 0 := by
      simpa [Algebra.smul_def] using hm
    rw [hm', mul_zero]
  have h0 := hP i
  rw [aux_sym_8159 P hsum i, map_zero] at h0
  exact Subtype.ext ((mul_eq_zero.mp h0.symm).resolve_left hD0)

theorem aux_lem_30510 (aux_sym_446 : AuxNs3603 a ψ) (hind : AlgebraicIndependent L x)
    (hfin : FiniteDimensional (adjoin aux_sym_7787 (Set.range (ψ ∘ x))) F) :
    FiniteDimensional (adjoin L (Set.range x)) K := by
  apply Module.rank_lt_aleph0_iff.mp
  refine lt_of_le_of_lt (rank_le (n := finrank (adjoin aux_sym_7787 (Set.range (ψ ∘ x))) F) fun s hs => ?_)
    Cardinal.natCast_lt_aleph0
  have h := lin_indep_lem_49 aux_sym_446 hind (hs.comp _ s.equivFin.symm.injective)
  simpa using h.fintype_card_le_finrank

end AuxNs1853

public theorem aux_lem_17429 : auxDef_6138 := by
  intro h_step_5444 L K F _ _ _ _ _ _ a ψ aux_sym_446 g φ x
  letI : Algebra L aux_sym_7787 := a.toAlgebra
  have hc : IsCompositumInternal (algebraMap L aux_sym_7787) (algebraMap L K) (algebraMap aux_sym_7787 F) ψ := aux_sym_446
  have hiff : AuxNs146 L x ↔ AuxNs146 aux_sym_7787 (ψ ∘ x) := by
    constructor
    · rintro ⟨hind, hfin⟩
      exact ⟨AuxNs1853.of_ring_hom_alg_hom_lem_37 hc hind, AuxNs1853.aux_lem_33299 aux_sym_446 hfin⟩
    · rintro ⟨h_step_5858, h_step_30417⟩
      have hind := AuxNs1853.aux_lem_10619 aux_sym_446 h_step_5858
      exact ⟨hind, AuxNs1853.aux_lem_30510 aux_sym_446 hind h_step_30417⟩
  refine ⟨hiff, fun hx hφ σ => ?_⟩
  obtain ⟨⟨m, aux_sym_2239, h_step_54988⟩, -⟩ := (h_step_5444 L K g).2 φ x hx hφ
  obtain ⟨m', hx', hf', ha'⟩ := AuxNs1853.ring_hom_alg_hom_eq_lem_36 hc m
  have hxf : (fun j => (m.coord j : K)) = x := funext h_step_54988
  have e1 := ((h_step_5444 L K g).1 m).2 (σ.comp a)
  rw [aux_sym_2239, hxf] at e1
  have e2 := ((h_step_5444 aux_sym_7787 F g).1 m').2 σ
  have hxf' : (fun j => (m'.coord j : F)) = ψ ∘ x := by
    funext j
    rw [hx', h_step_54988]
    rfl
  rw [hf', aux_sym_2239, hxf'] at e2
  rw [e1, e2, ha']
  rfl

end aux_sym_5167.aux_sym_6953.Dual
