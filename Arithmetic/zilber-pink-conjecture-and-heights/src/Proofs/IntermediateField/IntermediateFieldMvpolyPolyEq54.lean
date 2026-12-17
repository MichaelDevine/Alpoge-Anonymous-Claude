import Mathlib
import Proofs.Convex.ConvexMvpolyPoly10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mvpoly_poly_eq_of_subfield_lem {d : Type} {K : Subfield ℂ} {P : Polynomial (MvPolynomial d ℂ)} (h : mvpolyPolySubfieldDef K P) :
    ∃ P' : Polynomial (MvPolynomial d K), P'.map (MvPolynomial.map (algebraMap K ℂ)) = P :=
  (Polynomial.mem_lifts P).1 ((Polynomial.lifts_iff_coeff_lifts P).2 fun n =>
    ⟨∑ m ∈ (P.coeff n).support, MvPolynomial.monomial m ⟨_, h n m⟩, by
      rw [map_sum]
      simp only [MvPolynomial.map_monomial]
      exact (P.coeff n).as_sum.symm⟩)

theorem aux_lem_11861 : auxDef_10604 := by
  intro aux_sym_3677 κ _ K x φ v P hx hinj hφ hP hK aux_sym_398
  obtain ⟨ψ, hψ, h1, h2⟩ := aux_sym_3677 κ x v hx hinj
  set K' := K ⊔ Subfield.closure (Set.range (x v)) with hK'
  obtain ⟨P', rfl⟩ := mvpoly_poly_eq_of_subfield_lem (K := K') fun n m => (le_sup_left : K ≤ K') (hK n m)
  have hP' : P'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun h => hP (by rw [h, Polynomial.map_zero])
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w P'.leadingCoeff ≠ 0 := by
    by_contra h
    exact hP' (MvPolynomial.funext fun w => by simpa using not_exists.1 h w)
  let a : κ → K' := fun i => ⟨x v i, (le_sup_right : _ ≤ K') (Subfield.subset_closure ⟨i, rfl⟩)⟩
  let f : MvPolynomial κ K' →+* Polynomial (Polynomial K') := MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    fun i => Polynomial.C (Polynomial.C (a i)) + Polynomial.C (Polynomial.C (w i - a i)) * Polynomial.X
  have hR : P'.eval₂ f (Polynomial.C Polynomial.X) ≠ 0 := fun h => by
    have h3 := congrArg (Polynomial.evalRingHom 1) h
    have h4 : (Polynomial.evalRingHom 1).comp f = Polynomial.C.comp (MvPolynomial.eval w) :=
      MvPolynomial.ringHom_ext (fun c => by simp [f]) fun i => by simp [f]
    rw [Polynomial.hom_eval₂, h4, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_C] at h3
    have h5 := congrArg (fun p => p.coeff P'.natDegree) (show P'.map (MvPolynomial.eval w) = 0 from h3)
    simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h5
    exact hw h5
  obtain ⟨q, hq, aux_sym_2439⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hR 0
  rw [map_zero, sub_zero] at hq aux_sym_2439
  let z : κ → ℂ := fun i => (w i - a i : K')
  let E : ℂ → ℂ → Polynomial (Polynomial K') →+* ℂ := fun t y =>
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K' ℂ) y) t
  have hE : ∀ t y, E t y (P'.eval₂ f (Polynomial.C Polynomial.X)) =
      aux_sym_7206 (P'.map (MvPolynomial.map (algebraMap K' ℂ))) (x v + t • z) y := fun t y => by
    have h4 : (E t y).comp f = (MvPolynomial.eval (x v + t • z)).comp (MvPolynomial.map (algebraMap K' ℂ)) :=
      MvPolynomial.ringHom_ext (fun c => by simp [f, E]) fun i => by
        simp [f, E, z, a, mul_comm, Subfield.algebraMap_ofSubfield]
    rw [Polynomial.hom_eval₂, h4, aux_sym_7206, Polynomial.map_map, Polynomial.eval_map]
    simp [E]
  have t1 : Tendsto (fun t : ℂ => x v + t • z) (𝓝 0) (𝓝 (x v)) := by
    simpa using (show Continuous fun t : ℂ => x v + t • z by fun_prop).tendsto 0
  have t2 : Tendsto (fun t : ℂ => ψ (x v + t • z)) (𝓝 0) (𝓝 v) := by
    have := hψ.continuousAt.tendsto.comp t1
    rwa [h1.self_of_nhds] at this
  have aux_sym_9222 : Tendsto (fun t : ℂ => E t (φ (ψ (x v + t • z))) q) (𝓝 0) (𝓝 (E 0 (φ v) q)) := by
    simp only [E, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range (p := q)]
    exact tendsto_finset_sum _ fun i _ => ((((q.coeff i).continuous_eval₂ _).tendsto _).comp
      (hφ.tendsto.comp t2)).mul ((continuous_pow i).tendsto 0)
  have aux_sym_8421 : (fun t : ℂ => E t (φ (ψ (x v + t • z))) q) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (t1.eventually h2), nhdsWithin_le_nhds (t2.eventually aux_sym_398)]
      with t ht h3 h4
    rw [h3, ← hE, hq, map_mul, map_pow] at h4
    exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ (by simpa [E] using ht))
  have h5 := tendsto_nhds_unique (aux_sym_9222.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' aux_sym_8421.symm)
  refine ⟨q.coeff 0, fun h => aux_sym_2439 (Polynomial.X_dvd_iff.2 h), ?_⟩
  simpa [E, Polynomial.aeval_def] using h5

theorem of_subfield_complex_lem_5 {d : Type} {K : Subfield ℂ} {a : d → ℂ} {t : ℂ} (h : IsAlgebraic (Algebra.adjoin K (Set.range a)) t) :
    subfieldComplexDef_8 K a t := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨p, hp, h0⟩ := h
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (MvPolynomial.aeval (R := K) a).rangeRestrict.toRingHom
    (MvPolynomial.aeval (R := K) a).rangeRestrict_surjective p
  refine ⟨P.map (MvPolynomial.map (algebraMap K ℂ)), (Polynomial.map_ne_zero_iff
    (MvPolynomial.map_injective _ (algebraMap K ℂ).injective)).2 fun h => hp (by rw [h, Polynomial.map_zero]),
    fun n m => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map]; exact Subtype.property _, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h0
  rw [aux_sym_7206, Polynomial.map_map, Polynomial.eval_map]
  convert h0 using 2
  exact RingHom.ext fun Q => MvPolynomial.eval_map _ _ Q

theorem le_of_subfield_complex_lem {ι : Type} [Fintype ι] {K : Subfield ℂ} (x : ι → ℂ) {T : Set ℂ} (h : AlgebraicIndepOn K id T)
    (hT : T ⊆ Set.range x) : T.ncard ≤ subfieldComplexDef_10 K x := by
  have : Finite T := (Set.finite_range x).subset hT
  choose j hj using hT
  refine le_csSup ⟨Fintype.card ι, ?_⟩ ⟨fun k => j ((Finite.equivFin T).symm k).2, ?_⟩
  · rintro n ⟨j, h⟩
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp h.injective)
  · simp only [Function.comp_def, hj]
    exact AlgebraicIndependent.comp h _ (Finite.equivFin T).symm.injective

theorem aux_lem_5281 : subfieldComplexDef_9 := by
  intro ι₁ ι₂ κ _ _ _ K x₁ x₂ y
  classical
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K ℂ).exists_isBasis (Set.range x₁ ∪ Set.range x₂) (Set.subset_univ _)
  obtain ⟨J, aux_sym_5952, hIJ⟩ := hI.indep.subset_isBasis_of_subset (X := I ∪ Set.range y) Set.subset_union_left
    (Set.subset_univ _)
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 aux_sym_5952
  have h_step_14247 : I.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset aux_sym_4725
  have : Finite I := h_step_14247
  have : Finite ↥(J \ I) := ((h_step_14247.union (Set.finite_range y)).subset aux_sym_4350).diff
  let e := ((Finite.equivFin I).symm.sumCongr (Finite.equivFin ↥(J \ I)).symm).trans (Equiv.Set.sumDiffSubset hIJ)
  have r1 : Set.range (fun k => (e k : ℂ)) = J := (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have r2 : Set.range ((fun k => (e k : ℂ)) ∘ Sum.inl) = I :=
    ((Finite.equivFin I).symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  refine ⟨_, _, fun k => e k, AlgebraicIndependent.comp aux_sym_7167 _ e.injective, ?_, fun t ht => of_subfield_complex_lem_5 ?_,
    fun k => of_subfield_complex_lem_5 (by rw [r1]; exact aux_sym_725 _ (Or.inr ⟨k, rfl⟩))⟩
  · have h1 := le_of_subfield_complex_lem x₁ (aux_sym_7635.mono Set.inter_subset_left) Set.inter_subset_right
    have h2 := le_of_subfield_complex_lem x₂ (aux_sym_7635.mono Set.inter_subset_left) Set.inter_subset_right
    have h3 := Set.ncard_union_le (I ∩ Set.range x₁) (I ∩ Set.range x₂)
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 aux_sym_4725] at h3
    exact h3.trans (add_le_add h1 h2)
  · rw [r2, ← IntermediateField.isAlgebraic_adjoin_iff]
    set E := IntermediateField.adjoin K I
    obtain ⟨p, hp, h0⟩ := aux_lem_18200 (K' := (algebraicClosure E ℂ).toSubfield) (sup_le
      (fun s hs => (algebraicClosure E ℂ).algebraMap_mem (algebraMap K E ⟨s, hs⟩))
      (Subfield.closure_le.2 fun s hs => mem_algebraicClosure_iff.2
        (IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_5959 s hs)))) ht
    exact mem_algebraicClosure_iff.1 (aux_lem_14276 (K := (algebraicClosure E ℂ).toSubfield)
      (algebraicClosure.isAlgClosure E ℂ).isAlgClosed (p := p.map (algebraMap _ ℂ))
      ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 hp)
      (fun n => by rw [Polynomial.coeff_map]; exact Subtype.property _) (by rwa [Polynomial.eval_map_algebraMap]))

end aux_sym_2832.aux_sym_5475
