import Proofs.General.AuxLemmas912

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

open MvPolynomial IsLocalRing

private lemma aeval_eq_of_mvpoly_lem_114 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : A) (x : σ → A) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private lemma aux_eq_lem_5541 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : AuxNs781 A) : aux_sym_42 Δ (map f G) = f (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma mvpoly_alg_hom_ne_zero_lem_8 {k L ι : Type} [Field k] [Field L] [Algebra k L] [Finite ι]
    (v : ι → L) (Q : MvPolynomial ι k) (hQ : aeval v Q ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (f : MvPolynomial ι k →ₐ[k] K), (∀ P, aeval v P = 0 → f P = 0) ∧ f Q ≠ 0 := by
  let w : Option ι → L := fun o => o.elim (aeval v Q)⁻¹ v
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (RingHom.ker (aeval w : MvPolynomial (Option ι) k →ₐ[k] L))
    (by rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]; simp)
  let _ := Ideal.Quotient.field M
  have : Algebra.FiniteType k (MvPolynomial (Option ι) k ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M)
      (Ideal.Quotient.mkₐ_surjective k M)
  have aux_sym_5181 : ∀ P, aeval w P = 0 → Ideal.Quotient.mkₐ k M P = 0 := fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr hP))
  have hw : ∀ P : MvPolynomial ι k, aeval w (rename (Option.some : ι → Option ι) P) = aeval v P := fun P => by
    rw [aeval_rename]; congr 1
  refine ⟨_, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing k _,
    (Ideal.Quotient.mkₐ k M).comp (rename (R := k) (Option.some : ι → Option ι)), fun P hP => aux_sym_5181 _ ((hw P).trans hP), fun h0 => ?_⟩
  have h1 := aux_sym_5181 (X none * rename (Option.some : ι → Option ι) Q - 1) (by simp [hw, w, hQ])
  have h_step_51736 : Ideal.Quotient.mkₐ k M (rename (Option.some : ι → Option ι) Q) = 0 := h0
  rw [map_sub, map_mul, h_step_51736, mul_zero, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma aux_lem_477 {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra (ResidueField O) K] [Module.Finite (ResidueField O) K] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (ψ : R →+* K), Function.Surjective ψ ∧
      ψ.comp (algebraMap O R) = (algebraMap (ResidueField O) K).comp (residue O) ∧
      RingHom.ker ψ ≤ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ a : O, algebraMap O R a ∈ (maximalIdeal O ^ 2).map (algebraMap O R) →
        a ∈ maximalIdeal O ^ 2 := by
  have : Finite K := Module.finite_of_finite (ResidueField O)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ResidueField O) K
  have hint : IsIntegral (ResidueField O) θ := .of_finite _ θ
  obtain ⟨h, aux_sym_5060, aux_sym_8921, h_step_16576⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective residue_surjective _) (minpoly.monic hint)
  let ψ : AdjoinRoot h →+* K := AdjoinRoot.lift ((algebraMap _ K).comp (residue O)) θ (by
    rw [← Polynomial.eval₂_map, aux_sym_5060, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
  have hψ : ∀ q, ψ (AdjoinRoot.mk h q) = Polynomial.aeval θ (q.map (residue O)) := fun q => by
    rw [AdjoinRoot.lift_mk, Polynomial.aeval_def, Polynomial.eval₂_map]
  refine ⟨AdjoinRoot h, inferInstance, inferInstance, ψ, fun z => ?_, ?_, fun r hr => ?_, ?_⟩
  · have hz : z ∈ Algebra.adjoin (ResidueField O) {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective p
    exact ⟨AdjoinRoot.mk h q, hψ q⟩
  · ext a; simp [ψ, AdjoinRoot.algebraMap_eq]
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
    have hq : AdjoinRoot.mk h q = AdjoinRoot.mk h (q %ₘ h) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div q h]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [RingHom.mem_ker, hq, hψ] at hr
    have aux_sym_6647 : (q %ₘ h).map (residue O) = 0 := by
      by_contra aux_sym_8036
      have h1 := minpoly.degree_le_of_ne_zero (ResidueField O) θ aux_sym_8036 hr
      have h2 := (Polynomial.degree_map_le (f := residue O) (p := q %ₘ h)).trans_lt
        (Polynomial.degree_modByMonic_lt q h_step_16576)
      rw [Polynomial.degree_eq_natDegree h_step_16576.ne_zero, aux_sym_8921,
        ← Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    rw [hq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, aux_sym_6647, Polynomial.coeff_zero]
  · intro a ha
    let pb := AdjoinRoot.powerBasis' h_step_16576
    have hpos : 0 < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, aux_sym_8921]; exact minpoly.natDegree_pos hint
    let π : AdjoinRoot h →ₗ[O] O := (Finsupp.lapply ⟨0, hpos⟩).comp pb.basis.repr.toLinearMap
    have hπ : π (algebraMap O (AdjoinRoot h) a) = a := by
      have h1 : (1 : AdjoinRoot h) = pb.basis ⟨0, hpos⟩ := by simp [PowerBasis.coe_basis]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
      simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hle : (maximalIdeal O ^ 2) • (⊤ : Submodule O (AdjoinRoot h)) ≤
        Submodule.comap π (maximalIdeal O ^ 2) :=
      Submodule.smul_le.mpr fun r hr n _ => by
        rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
    have ha' : algebraMap O (AdjoinRoot h) a ∈ (maximalIdeal O ^ 2) • (⊤ : Submodule O _) := by
      rw [Ideal.smul_top_eq_map]; exact ha
    have := hle ha'
    rwa [Submodule.mem_comap, hπ] at this

theorem aux_lem_28662 : auxDef_6696 := by
  intro h_step_36126 δ Δ hδ hΔ O _ _ _ G hG aux_sym_1515 L _ _ x y i hxi hyi h_step_48548 h_step_31858 h_step_46667
  by_contra hy
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ : ∃ aux_sym_5270, y aux_sym_5270 ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have h_step_5433 : aux_sym_5270 ≠ i := fun h => aux_sym_6142 (h ▸ hyi)
  set G' : AuxNs781 (ResidueField O) := map (residue O) G with hG'
  have h_step_8612 : G'.IsHomogeneous δ := hG.map _
  let v : Fin 3 ⊕ Fin 3 → L := Sum.elim x y
  have aux_sym_6589 : ∀ P : MvPolynomial (Fin 3) (ResidueField O),
      aeval v (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) = aeval x P :=
    fun P => by rw [aeval_rename]; rfl
  obtain ⟨K, _, _, _, f, hf, h_step_34161⟩ := mvpoly_alg_hom_ne_zero_lem_8 v
    (X (Sum.inl i) * X (Sum.inr aux_sym_5270) : MvPolynomial (Fin 3 ⊕ Fin 3) (ResidueField O))
    (by simpa [v] using mul_ne_zero hxi aux_sym_6142)
  let x' : Fin 3 → K := fun j => f (X (Sum.inl j))
  let y' : Fin 3 → K := fun j => f (X (Sum.inr j))
  have hx' : ∀ P, aeval x' P = f (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) := fun P => by
    conv_rhs => rw [aeval_unique f, aeval_rename]
    rfl
  have h_step_45192 : x' i ≠ 0 := fun h => h_step_34161 (by simp [map_mul, x'] at h ⊢; exact Or.inl h)
  have h_step_19750 : y' aux_sym_5270 ≠ 0 := fun h => h_step_34161 (by simp [map_mul, y'] at h ⊢; exact Or.inr h)
  have h_step_7514 : y' i = 0 := hf _ (by simpa [v] using hyi)
  have aux_sym_4939 : aeval x' G' = 0 := by rw [hx']; exact hf _ (by rw [aux_sym_6589]; exact h_step_48548)
  have aux_sym_7803 : ∀ j, aeval x' (pderiv j G') = 0 := fun j => by
    rw [hx']; exact hf _ (by rw [aux_sym_6589]; exact congrFun h_step_31858 j)
  have aux_sym_7114 : ∀ j ≠ i, ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k = 0 := fun j hj => by
    have := hf (∑ k, rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (pderiv k (pderiv j G')) * X (Sum.inr k))
      (by simpa [aux_sym_6589, v] using h_step_46667 j hj)
    simpa [hx', y'] using this
  set c := (x' i)⁻¹
  set d := (y' aux_sym_5270)⁻¹
  let x'' := c • x'
  let y'' := d • y'
  have h_step_15562 : x'' i = 1 := by simp [x'', c, h_step_45192]
  have h_step_26837 : y'' i = 0 := by simp [y'', h_step_7514]
  have h_step_25560 : y'' aux_sym_5270 = 1 := by simp [y'', d, h_step_19750]
  have h_step_6656 : aeval x'' G' = 0 := by simp [x'', aeval_eq_of_mvpoly_lem_114 h_step_8612, aux_sym_4939]
  have h_step_43708 : ∀ j, aeval x'' (pderiv j G') = 0 := fun j => by
    simp [x'', aeval_eq_of_mvpoly_lem_114 h_step_8612.pderiv, aux_sym_7803 j]
  have h_step_2822 : ∀ j ≠ i, ∑ k, aeval x'' (pderiv k (pderiv j G')) * y'' k = 0 := fun j hj => by
    simp only [x'', y'', aeval_eq_of_mvpoly_lem_114 h_step_8612.pderiv.pderiv, Pi.smul_apply, smul_eq_mul]
    calc ∑ k, c ^ (δ - 1 - 1) * aeval x' (pderiv k (pderiv j G')) * (d * y' k)
        = c ^ (δ - 1 - 1) * d * ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [aux_sym_7114 j hj, mul_zero]
  obtain ⟨R, _, _, ψ, hsurj, hcomp, aux_sym_5181, h_step_23906⟩ := aux_lem_477 (O := O) K
  have aux_sym_6778 : ∀ (P : MvPolynomial (Fin 3) O) (z : Fin 3 → R),
      ψ (eval z (map (algebraMap O R) P)) = aeval (ψ ∘ z) (map (residue O) P) := fun P z => by
    rw [eval_map, hom_eval₂, hcomp, aeval_def, eval₂_map]; rfl
  let I := (maximalIdeal O).map (algebraMap O R)
  have hmem : ∀ t, ψ t = 0 → t ∈ I := fun t ht => aux_sym_5181 (RingHom.mem_ker.mpr ht)
  let aux_sym_6249 : Fin 3 → R := fun j => if j = i then 1 else Function.surjInv hsurj (x'' j)
  let aux_sym_6810 : Fin 3 → R := fun j =>
    if j = i then 0 else if j = aux_sym_5270 then 1 else Function.surjInv hsurj (y'' j)
  have hxt : ψ ∘ aux_sym_6249 = x'' := funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [aux_sym_6249, h_step_15562]
    · simp [aux_sym_6249, hj, Function.surjInv_eq hsurj]
  have aux_sym_5826 : ∀ k, ψ (aux_sym_6810 k) = y'' k := fun k => by
    by_cases hk : k = i
    · subst hk; simp [aux_sym_6810, h_step_26837]
    · by_cases hk' : k = aux_sym_5270
      · subst hk'; simp [aux_sym_6810, hk, h_step_25560]
      · simp [aux_sym_6810, hk, hk', Function.surjInv_eq hsurj]
  set aux_sym_5566 : AuxNs781 R := map (algebraMap O R) G
  have h_step_8381 : ∀ j, aux_sym_5438 aux_sym_5566 aux_sym_6249 j ∈ I := fun j => by
    apply hmem
    change ψ (eval aux_sym_6249 (pderiv j (map (algebraMap O R) G))) = 0
    rw [pderiv_map, aux_sym_6778, hxt, ← pderiv_map]
    exact h_step_43708 j
  have h_step_8291 : eval aux_sym_6249 aux_sym_5566 ∈ I := hmem _ (by rw [aux_sym_6778, hxt]; exact h_step_6656)
  have h_step_27289 : ∀ j ≠ i, ∑ k, eval aux_sym_6249 (pderiv k (pderiv j aux_sym_5566)) * aux_sym_6810 k ∈ I := fun j hj => by
    apply hmem
    simp only [map_sum, map_mul, aux_sym_5826, aux_sym_5566, pderiv_map, aux_sym_6778, hxt]
    simp only [← pderiv_map]
    exact h_step_2822 j hj
  have hsq := (h_step_36126 δ Δ hδ hΔ R aux_sym_5566 aux_sym_6249 i I (hG.map _) (by simp [aux_sym_6249]) h_step_8381).2 aux_sym_6810 aux_sym_5270 h_step_8291
    (by simp [aux_sym_6810]) (by simp [aux_sym_6810, h_step_5433]) h_step_27289
  rw [aux_eq_lem_5541] at hsq
  have h_step_12763 : algebraMap O R (aux_sym_42 Δ G) ∈ (maximalIdeal O ^ 2).map (algebraMap O R) := by
    rw [Ideal.map_pow]; exact hsq
  exact aux_sym_1515 (h_step_23906 _ h_step_12763)

end aux_sym_5167.aux_sym_7962.AuxNs1513
