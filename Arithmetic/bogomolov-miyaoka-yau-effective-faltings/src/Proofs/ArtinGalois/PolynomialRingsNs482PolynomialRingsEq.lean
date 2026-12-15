import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

open MvPolynomial IsLocalRing

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_662 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : A) (x : σ → A) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsPolyCoeffNatDegLePred6]
  ring

private lemma artin_galois_eq_of_mvpoly_poly_lem_134 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : PolynomialRingsNs232 A) : value_2 Δ (map f G) = f (value_2 Δ G) := by
  simp only [value_2, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma MvpolyPolyMvpolyStruct18 {k L ι : Type} [Field k] [Field L] [Algebra k L] [Finite ι]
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
  have det_exists_lem_30 : ∀ P, aeval w P = 0 → Ideal.Quotient.mkₐ k M P = 0 := fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr hP))
  have hw : ∀ P : MvPolynomial ι k, aeval w (rename (Option.some : ι → Option ι) P) = aeval v P := fun P => by
    rw [aeval_rename]; congr 1
  refine ⟨_, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing k _,
    (Ideal.Quotient.mkₐ k M).comp (rename (R := k) (Option.some : ι → Option ι)), fun P hP => det_exists_lem_30 _ ((hw P).trans hP), fun h0 => ?_⟩
  have h1 := det_exists_lem_30 (X none * rename (Option.some : ι → Option ι) Q - 1) (by simp [hw, w, hQ])
  have h_deriv_hyp_28 : Ideal.Quotient.mkₐ k M (rename (Option.some : ι → Option ι) Q) = 0 := h0
  rw [map_sub, map_mul, h_deriv_hyp_28, mul_zero, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma convex_measure_prop_lem_20 {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra (ResidueField O) K] [Module.Finite (ResidueField O) K] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (ψ : R →+* K), Function.Surjective ψ ∧
      ψ.comp (algebraMap O R) = (algebraMap (ResidueField O) K).comp (residue O) ∧
      RingHom.ker ψ ≤ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ a : O, algebraMap O R a ∈ (maximalIdeal O ^ 2).map (algebraMap O R) →
        a ∈ maximalIdeal O ^ 2 := by
  have : Finite K := Module.finite_of_finite (ResidueField O)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ResidueField O) K
  have hint : IsIntegral (ResidueField O) θ := .of_finite _ θ
  obtain ⟨h, mvpoly_poly_coeff_eq_lem_106, IsPolyCoeffNatDegLePred6, h_step_hyp_18768⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective residue_surjective _) (minpoly.monic hint)
  let ψ : AdjoinRoot h →+* K := AdjoinRoot.lift ((algebraMap _ K).comp (residue O)) θ (by
    rw [← Polynomial.eval₂_map, mvpoly_poly_coeff_eq_lem_106, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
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
    have witt_subspace_eq_zero_lem_174 : (q %ₘ h).map (residue O) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have h1 := minpoly.degree_le_of_ne_zero (ResidueField O) θ coeff_ne_zero_of_val_lem hr
      have h2 := (Polynomial.degree_map_le (f := residue O) (p := q %ₘ h)).trans_lt
        (Polynomial.degree_modByMonic_lt q h_step_hyp_18768)
      rw [Polynomial.degree_eq_natDegree h_step_hyp_18768.ne_zero, IsPolyCoeffNatDegLePred6,
        ← Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    rw [hq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, witt_subspace_eq_zero_lem_174, Polynomial.coeff_zero]
  · intro a ha
    let pb := AdjoinRoot.powerBasis' h_step_hyp_18768
    have hpos : 0 < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, IsPolyCoeffNatDegLePred6]; exact minpoly.natDegree_pos hint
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

theorem artin_galois_exists_lem_902 : IsCoreArithmeticEqPred1412 := by
  intro h_ideal_hyp_96 δ Δ hδ hΔ O _ _ _ G hG zmodDef_48 L _ _ x y i hxi hyi h_ne_zero_hyp_1812 h_log_height_hyp_54 h_step_hyp_52710
  by_contra hy
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ : ∃ linear_recurrence_eq_lem_476, y linear_recurrence_eq_lem_476 ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have h_ne_hyp_42 : linear_recurrence_eq_lem_476 ≠ i := fun h => core_arithmetic_exists_lem_758 (h ▸ hyi)
  set G' : PolynomialRingsNs232 (ResidueField O) := map (residue O) G with hG'
  have h_step_hyp_9788 : G'.IsHomogeneous δ := hG.map _
  let v : Fin 3 ⊕ Fin 3 → L := Sum.elim x y
  have core_arithmetic_eq_lem_15176 : ∀ P : MvPolynomial (Fin 3) (ResidueField O),
      aeval v (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) = aeval x P :=
    fun P => by rw [aeval_rename]; rfl
  obtain ⟨K, _, _, _, f, hf, h_mem_hyp_2654⟩ := MvpolyPolyMvpolyStruct18 v
    (X (Sum.inl i) * X (Sum.inr linear_recurrence_eq_lem_476) : MvPolynomial (Fin 3 ⊕ Fin 3) (ResidueField O))
    (by simpa [v] using mul_ne_zero hxi core_arithmetic_exists_lem_758)
  let x' : Fin 3 → K := fun j => f (X (Sum.inl j))
  let y' : Fin 3 → K := fun j => f (X (Sum.inr j))
  have hx' : ∀ P, aeval x' P = f (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) := fun P => by
    conv_rhs => rw [aeval_unique f, aeval_rename]
    rfl
  have h_ne_zero_hyp_1654 : x' i ≠ 0 := fun h => h_mem_hyp_2654 (by simp [map_mul, x'] at h ⊢; exact Or.inl h)
  have h_ne_zero_hyp_676 : y' linear_recurrence_eq_lem_476 ≠ 0 := fun h => h_mem_hyp_2654 (by simp [map_mul, y'] at h ⊢; exact Or.inr h)
  have h_step_hyp_8530 : y' i = 0 := hf _ (by simpa [v] using hyi)
  have val_fld_2938 : aeval x' G' = 0 := by rw [hx']; exact hf _ (by rw [core_arithmetic_eq_lem_15176]; exact h_ne_zero_hyp_1812)
  have val_fld_4718 : ∀ j, aeval x' (pderiv j G') = 0 := fun j => by
    rw [hx']; exact hf _ (by rw [core_arithmetic_eq_lem_15176]; exact congrFun h_log_height_hyp_54 j)
  have val_fld_4290 : ∀ j ≠ i, ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k = 0 := fun j hj => by
    have := hf (∑ k, rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (pderiv k (pderiv j G')) * X (Sum.inr k))
      (by simpa [core_arithmetic_eq_lem_15176, v] using h_step_hyp_52710 j hj)
    simpa [hx', y'] using this
  set c := (x' i)⁻¹
  set d := (y' linear_recurrence_eq_lem_476)⁻¹
  let x'' := c • x'
  let y'' := d • y'
  have h_step_hyp_17654 : x'' i = 1 := by simp [x'', c, h_ne_zero_hyp_1654]
  have h_step_hyp_30410 : y'' i = 0 := by simp [y'', h_step_hyp_8530]
  have h_step_hyp_28926 : y'' linear_recurrence_eq_lem_476 = 1 := by simp [y'', d, h_ne_zero_hyp_676]
  have h_le_hyp_1782 : aeval x'' G' = 0 := by simp [x'', polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_9788, val_fld_2938]
  have h_step_hyp_49376 : ∀ j, aeval x'' (pderiv j G') = 0 := fun j => by
    simp [x'', polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_9788.pderiv, val_fld_4718 j]
  have h_le_hyp_768 : ∀ j ≠ i, ∑ k, aeval x'' (pderiv k (pderiv j G')) * y'' k = 0 := fun j hj => by
    simp only [x'', y'', polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_9788.pderiv.pderiv, Pi.smul_apply, smul_eq_mul]
    calc ∑ k, c ^ (δ - 1 - 1) * aeval x' (pderiv k (pderiv j G')) * (d * y' k)
        = c ^ (δ - 1 - 1) * d * ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [val_fld_4290 j hj, mul_zero]
  obtain ⟨R, _, _, ψ, hsurj, hcomp, det_exists_lem_30, h_step_hyp_27034⟩ := convex_measure_prop_lem_20 (O := O) K
  have matrix_linear_mem_lem_1702 : ∀ (P : MvPolynomial (Fin 3) O) (z : Fin 3 → R),
      ψ (eval z (map (algebraMap O R) P)) = aeval (ψ ∘ z) (map (residue O) P) := fun P z => by
    rw [eval_map, hom_eval₂, hcomp, aeval_def, eval₂_map]; rfl
  let I := (maximalIdeal O).map (algebraMap O R)
  have hmem : ∀ t, ψ t = 0 → t ∈ I := fun t ht => det_exists_lem_30 (RingHom.mem_ker.mpr ht)
  let coreArithmeticDef_1672 : Fin 3 → R := fun j => if j = i then 1 else Function.surjInv hsurj (x'' j)
  let convex_measure_eq_lem_4552 : Fin 3 → R := fun j =>
    if j = i then 0 else if j = linear_recurrence_eq_lem_476 then 1 else Function.surjInv hsurj (y'' j)
  have hxt : ψ ∘ coreArithmeticDef_1672 = x'' := funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [coreArithmeticDef_1672, h_step_hyp_17654]
    · simp [coreArithmeticDef_1672, hj, Function.surjInv_eq hsurj]
  have polynomial_rings_le_lem_1006 : ∀ k, ψ (convex_measure_eq_lem_4552 k) = y'' k := fun k => by
    by_cases hk : k = i
    · subst hk; simp [convex_measure_eq_lem_4552, h_step_hyp_30410]
    · by_cases hk' : k = linear_recurrence_eq_lem_476
      · subst hk'; simp [convex_measure_eq_lem_4552, hk, h_step_hyp_28926]
      · simp [convex_measure_eq_lem_4552, hk, hk', Function.surjInv_eq hsurj]
  set MatrixLinearNs1452 : PolynomialRingsNs232 R := map (algebraMap O R) G
  have h_mem_hyp_690 : ∀ j, deriv_sum_eq_lem_42 MatrixLinearNs1452 coreArithmeticDef_1672 j ∈ I := fun j => by
    apply hmem
    change ψ (eval coreArithmeticDef_1672 (pderiv j (map (algebraMap O R) G))) = 0
    rw [pderiv_map, matrix_linear_mem_lem_1702, hxt, ← pderiv_map]
    exact h_step_hyp_49376 j
  have h_mem_hyp_684 : eval coreArithmeticDef_1672 MatrixLinearNs1452 ∈ I := hmem _ (by rw [matrix_linear_mem_lem_1702, hxt]; exact h_le_hyp_1782)
  have h_sum_ne_hyp : ∀ j ≠ i, ∑ k, eval coreArithmeticDef_1672 (pderiv k (pderiv j MatrixLinearNs1452)) * convex_measure_eq_lem_4552 k ∈ I := fun j hj => by
    apply hmem
    simp only [map_sum, map_mul, polynomial_rings_le_lem_1006, MatrixLinearNs1452, pderiv_map, matrix_linear_mem_lem_1702, hxt]
    simp only [← pderiv_map]
    exact h_le_hyp_768 j hj
  have hsq := (h_ideal_hyp_96 δ Δ hδ hΔ R MatrixLinearNs1452 coreArithmeticDef_1672 i I (hG.map _) (by simp [coreArithmeticDef_1672]) h_mem_hyp_690).2 convex_measure_eq_lem_4552 linear_recurrence_eq_lem_476 h_mem_hyp_684
    (by simp [convex_measure_eq_lem_4552]) (by simp [convex_measure_eq_lem_4552, h_ne_hyp_42]) h_sum_ne_hyp
  rw [artin_galois_eq_of_mvpoly_poly_lem_134] at hsq
  have h_sqrt_le_hyp_24 : algebraMap O R (value_2 Δ G) ∈ (maximalIdeal O ^ 2).map (algebraMap O R) := by
    rw [Ideal.map_pow]; exact hsq
  exact zmodDef_48 (h_step_hyp_27034 _ h_sqrt_le_hyp_24)

end Arithmetic2.MilnorWood.PolynomialRingsNs482
