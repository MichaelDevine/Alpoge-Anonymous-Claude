import Proofs.ArtinGalois.GMvpolyPolyEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.G.ArtinGaloisNs1924
open MvPolynomial MatrixLinearNs2372.F

theorem mvpoly_poly_le_lem_160 {s : ℕ} (a : Fin s → ℂ) : (s : ℕ∞) ≤ (RingHom.ker (aeval a : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ)).height := by
  let ψ : ℕ → MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ := fun i => aeval fun k => if k.1 < i then C (a k) else X k
  have le : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (χ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] B) i,
      (∀ k : Fin s, k.1 < i → χ (X k) = algebraMap ℂ B (a k)) → RingHom.ker (ψ i) ≤ RingHom.ker χ := fun χ i h f hf => by
    have e : χ.comp (ψ i) = χ := algHom_ext fun k => by
      simp only [ψ, AlgHom.comp_apply, aeval_X]
      split_ifs with c
      exacts [(algHom_C _ _).trans (h k c).symm, rfl]
    rw [RingHom.mem_ker, ← e, AlgHom.comp_apply, RingHom.mem_ker.1 hf, map_zero]
  rw [PrimeSpectrum.height_eq_orderHeight ⟨_, RingHom.ker_isPrime _⟩]
  refine Order.length_le_height (p := LTSeries.mk s (fun i => (⟨RingHom.ker (ψ i), RingHom.ker_isPrime _⟩ : PrimeSpectrum _))
    (Fin.strictMono_iff_lt_succ.2 fun i => ?_)) (le (aeval a) s fun k _ => aeval_X a k)
  refine lt_of_le_not_ge (le (ψ _) _ fun k h => by
    simp only [ψ, aeval_X]; exact if_pos (h.trans Fin.castSucc_lt_succ)) fun h => ?_
  have := h (show X i - C (a i) ∈ RingHom.ker (ψ _) by simp [ψ, RingHom.mem_ker])
  simpa [ψ] using congrArg (eval fun k => a k + 1) (RingHom.mem_ker.1 this)

theorem artin_galois_le_lem_3772 {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (ψ : B →ₐ[ℂ] ℂ) {r : ℕ}
    {x : Fin r → B} (h : AlgebraicIndependent ℂ x) : (r : ℕ∞) ≤ (RingHom.ker ψ).height := by
  obtain ⟨s, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℂ B
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) B := .of_algebraMap_eq fun c => (g.commutes c).symm
  haveI : FaithfulSMul (MvPolynomial (Fin s) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 g1
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) B := ⟨g2⟩
  haveI := Algebra.FiniteType.isNoetherianRing ℂ B
  have a1 := h.cardinalMk_le_trdeg
  rw [← trdeg_add_eq ℂ (MvPolynomial (Fin s) ℂ), trdeg_eq_zero (A := B), MvPolynomial.trdeg_of_isDomain] at a1
  haveI := RingHom.ker_isPrime ψ
  haveI := RingHom.ker_isPrime (ψ.comp g)
  haveI : (RingHom.ker ψ).LiesOver (RingHom.ker (ψ.comp g)) := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (RingHom.ker (ψ.comp g))]
  refine le_add_right (le_trans (b := (s : ℕ∞)) (by simpa using a1) ?_)
  rw [aeval_unique (ψ.comp g)]
  exact mvpoly_poly_le_lem_160 _

theorem matrix_linear_eq_lem_4618 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) {κ S : Type} [Fintype κ] [CommRing S] [IsNoetherianRing S] (φ : MvPolynomial κ ℂ →+* S)
    (h : Function.Surjective φ) (M : Ideal S) [M.IsPrime] :
    ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧ RingHom.ker φ ≤ P ∧ P ≤ M.comap φ ∧ M.height ≤ IsMvpolyPolyIdealExistsPred70 P := by
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := M.exists_ltSeries_length_eq_height
  refine ⟨(l 0).asIdeal.comap φ, inferInstance, Ideal.ker_le_comap _, Ideal.comap_mono (l.head_le_last.trans_eq l1), ?_⟩
  have : ∀ i : Fin (l.length + 1), IsMvpolyPolyIdealExistsPred70 ((l i).asIdeal.comap φ) + i ≤ IsMvpolyPolyIdealExistsPred70 ((l 0).asIdeal.comap φ) := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := (linear_recurrence_eq_lem_486 κ ((l i.castSucc).asIdeal.comap φ) inferInstance).2.2.1 ((l i.succ).asIdeal.comap φ) inferInstance
        (RingHom.strictMono_comap_of_surjective h (l.step i))
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      omega
  rw [← sqrtNormIntegralDef]
  exact Nat.cast_le.2 (le_of_add_le_right (this (Fin.last _)))

theorem witt_subspace_exists_of_finrank_inj_lem {K : Subfield ℂ} {ι σ : Type} [Fintype ι] [Fintype σ] {z : ι → ℂ} (x : σ → ℂ) (h : AlgebraicIndependent K z)
    (m : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ j : Fin (Fintype.card ι) → σ, AlgebraicIndependent K (x ∘ j) := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (AlgebraicIndependent.matroid K ℂ).exists_isBasis' (Set.range x)
  have a := (AlgebraicIndependent.matroid_indep_iff.2 h.coe_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid K ℂ).closure (Set.range x)) (by
      rintro _ ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨_, m i⟩ : IntermediateField.adjoin K _)))
  rw [Matroid.eRk_closure_eq, ← matrix_eq_zero_lem_168.encard_eq_eRk] at a
  obtain ⟨f, f1, f2⟩ := (Set.finite_range z).exists_injOn_of_encard_le a
  choose j hj using fun y : J => matrix_eq_zero_lem_168.subset y.2
  refine ⟨j ∘ (fun i => ⟨f (z i), f1 ⟨i, rfl⟩⟩) ∘ (Fintype.equivFin ι).symm, ?_⟩
  rw [← Function.comp_assoc, show x ∘ j = Subtype.val from funext hj]
  exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 matrix_eq_zero_lem_168.indep) _ (Function.Injective.comp
    (fun a b e => h.injective (f2 ⟨a, rfl⟩ ⟨b, rfl⟩ (congrArg Subtype.val e))) (Equiv.injective _))

theorem tensor_liouville_eq_of_matrix_lem_4 {σ : Type} (K : Subfield ℂ) (x : σ → ℂ) :
    IsMvpolyPolyIdealEqZeroPred2 K x = Ideal.span (map (algebraMap K ℂ) '' {f : MvPolynomial σ K | aeval x f = 0}) := by
  refine congrArg Ideal.span (Set.ext fun P => ⟨fun h => ?_, ?_⟩)
  · obtain ⟨f, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := P)).2 fun c hc => by
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h.1 m⟩, rfl⟩
    exact ⟨f, (eval_map _ _ _).symm.trans h.2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun m => by rw [coeff_map]; exact (f.coeff m).2, (eval_map _ _ _).trans hf⟩

theorem deriv_eq_lem_6 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (p1 : PolynomialRingsNs244) : MatrixLinearNs1232 := by
  intro κ _ K p q e y hK hy hm
  refine ⟨1, by simp, fun p' q' _ sp => ?_⟩
  haveI polynomial_rings_eq_lem_1446 := (p1 κ K p).1 hK
  haveI pB := (p1 _ K (Sum.elim p q)).1 hK
  obtain ⟨j₁, h₁⟩ := ((linear_recurrence_eq_lem_486 κ _ polynomial_rings_eq_lem_1446).1 _).1 le_rfl
  obtain ⟨j, hj⟩ := witt_subspace_exists_of_finrank_inj_lem (Sum.elim p q) ((((p1 κ K p).2.2 _ _).1 h₁).sumElim_of_tower (by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨j₁ i, rfl⟩⟩, rfl⟩) hy) (by
    rw [Set.Sum.elim_range]
    rintro (i | i)
    exacts [hm i, IntermediateField.subset_adjoin _ _ (.inl ⟨j₁ i, rfl⟩)])
  replace hj := ((p1 _ K _).2.2 _ _).2 hj
  have m1 : ∀ f : MvPolynomial (κ ⊕ κ) K, aeval (Sum.elim p q) f = 0 → map (algebraMap K ℂ) f ∈ IsMvpolyPolyIdealEqZeroPred2 K (Sum.elim p q) :=
    fun f h => by rw [tensor_liouville_eq_of_matrix_lem_4]; exact Ideal.subset_span ⟨f, h, rfl⟩
  have log_sum_prod_exists_lem : IsMvpolyPolyIdealEqZeroPred2 K (Sum.elim p q) ≤ RingHom.ker (aeval (Sum.elim p' q') : _ →ₐ[ℂ] ℂ) := by
    rw [tensor_liouville_eq_of_matrix_lem_4, Ideal.span_le]
    rintro _ ⟨f, h, rfl⟩
    exact (aeval_map_algebraMap ℂ _ f).trans (sp f h)
  have abelian_heights_eq_lem_2914 : IsMvpolyPolyIdealEqZeroPred2 K p ≤ (IsMvpolyPolyIdealEqZeroPred2 K (Sum.elim p q)).comap (rename Sum.inl : _ →ₐ[ℂ] _).toRingHom := by
    rw [tensor_liouville_eq_of_matrix_lem_4 K p, Ideal.span_le]
    rintro _ ⟨f, h, rfl⟩
    have := m1 (rename .inl f) (by rwa [aeval_rename])
    rwa [map_rename] at this
  generalize IsMvpolyPolyIdealEqZeroPred2 (K : Set ℂ) p = 𝔞 at polynomial_rings_eq_lem_1446 j hj abelian_heights_eq_lem_2914
  generalize IsMvpolyPolyIdealEqZeroPred2 (K : Set ℂ) (Sum.elim p q) = 𝔭 at pB hj m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (_ ⧸ 𝔭) →ₐ[ℂ] ℂ, ∀ f, ψ (Ideal.Quotient.mk 𝔭 f) = aeval (Sum.elim p' q') f :=
    ⟨Ideal.Quotient.liftₐ 𝔭 _ log_sum_prod_exists_lem, fun _ => rfl⟩
  letI := (Ideal.quotientMap 𝔭 _ abelian_heights_eq_lem_2914).toAlgebra
  haveI := RingHom.ker_isPrime ψ
  have a1 := artin_galois_le_lem_3772 ψ (x := fun i => Ideal.Quotient.mkₐ ℂ 𝔭 (X (j i))) (algebraicIndependent_iff.2 fun R h => hj R (by
    rw [← comp_aeval_apply] at h
    rw [rename_eq_aeval]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h))
  have a2 := Ideal.height_le_height_add_of_liesOver ((RingHom.ker ψ).under (MvPolynomial κ ℂ ⧸ 𝔞)) (RingHom.ker ψ)
  obtain ⟨P₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_4618 linear_recurrence_eq_lem_486 (Ideal.Quotient.mk 𝔞) Ideal.Quotient.mk_surjective
    ((RingHom.ker ψ).under (MvPolynomial κ ℂ ⧸ 𝔞))
  rw [Ideal.mk_ker] at polynomial_rings_eq_lem_4406
  have polynomial_rings_exists_lem_690 : IsMvpolyPolyIdealExistsPred70 P₀ ≤ IsMvpolyPolyIdealExistsPred70 𝔞 := polynomial_rings_eq_lem_4406.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => ((linear_recurrence_eq_lem_486 κ _ polynomial_rings_eq_lem_1446).2.2.1 _ mvpoly_poly_eq_lem_1986 h).le
  have c1 : ∀ i, Ideal.Quotient.mk 𝔭 (X (.inl i)) - Ideal.Quotient.mk 𝔭 (C (p' i)) ∈
      ((RingHom.ker ψ).under (MvPolynomial κ ℂ ⧸ 𝔞)).map (algebraMap _ (_ ⧸ 𝔭)) := fun i => by
    have e : algebraMap (_ ⧸ 𝔞) (_ ⧸ 𝔭) (Ideal.Quotient.mk 𝔞 (X i - C (p' i))) = Ideal.Quotient.mk 𝔭 (X (.inl i) - C (p' i)) :=
      Ideal.quotientMap_mk.trans (by simp)
    rw [← map_sub, ← e]
    refine Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ?_)
    rw [e, RingHom.mem_ker, hψ]
    simp
  have c2 : ((RingHom.ker ψ).under (MvPolynomial κ ℂ ⧸ 𝔞)).map (algebraMap _ (_ ⧸ 𝔭)) ≤ RingHom.ker ψ := Ideal.map_comap_le
  generalize ((RingHom.ker ψ).under (MvPolynomial κ ℂ ⧸ 𝔞)).map (algebraMap _ (_ ⧸ 𝔭)) = I at a2 c1 c2
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime c2
  let π := (Ideal.Quotient.mkₐ ℂ I).comp (Ideal.Quotient.mkₐ ℂ 𝔭)
  let τ : MvPolynomial (κ ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (p' i)) X)
  have matrix_linear_eq_lem_12938 : (π.comp (rename .inr)).comp τ = π := algHom_ext (by
    rintro (i | i)
    · simp only [τ, AlgHom.comp_apply, aeval_X, Sum.elim_inl, rename_C]
      exact (Ideal.Quotient.eq.2 (c1 i)).symm
    · simp only [τ, AlgHom.comp_apply, aeval_X, Sum.elim_inr, rename_X])
  obtain ⟨P, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := matrix_linear_eq_lem_4618 linear_recurrence_eq_lem_486 (π.comp (rename .inr)).toRingHom (fun z => by
    obtain ⟨w, rfl⟩ := (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) z
    exact ⟨τ w, AlgHom.congr_fun matrix_linear_eq_lem_12938 w⟩) ((RingHom.ker ψ).map (Ideal.Quotient.mk I))
  refine ⟨P, d1, ?_, fun f hf => ?_, fun q'' h f hf => ?_⟩
  · have := (a1.trans a2).trans (add_le_add polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_3474)
    rw [← Nat.cast_add, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  · have := (hψ (rename Sum.inr f)).symm.trans ((Ideal.mem_quotient_iff_mem c2).1 (d3 hf))
    rwa [aeval_rename] at this
  · have := h _ (d2 (show τ (map (algebraMap K ℂ) f) ∈ RingHom.ker _ from (AlgHom.congr_fun matrix_linear_eq_lem_12938 _).trans
      ((congrArg (Ideal.Quotient.mk I) (Ideal.Quotient.eq_zero_iff_mem.2 (m1 f hf))).trans (map_zero _))))
    rw [comp_aeval_apply, aeval_map_algebraMap] at this
    convert this using 3
    funext i
    cases i <;> simp

end PureShimura.G.ArtinGaloisNs1924
