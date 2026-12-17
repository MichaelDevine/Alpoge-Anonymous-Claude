module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] AuxNs4306.witt_lem_2

private noncomputable def aux_sym_8349 (i j : Fin 2) : Away aux_sym_8591 (X i) :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 1 (X j) (by simpa using aux_sym_3373 j)

private noncomputable def ringHomDef_134 (i : Fin 2) : ℚ →+* Away aux_sym_8591 (X i) :=
  (algebraMap (aux_sym_8591 0) (Away aux_sym_8591 (X i))).comp (algebraMap ℚ (aux_sym_8591 0))

private noncomputable def polyRingHomEvalDef_2 (i : Fin 2) : Polynomial ℚ →+* Away aux_sym_8591 (X i) :=
  Polynomial.eval₂RingHom (ringHomDef_134 i) (aux_sym_8349 i (i + 1))

private noncomputable def aux_sym_3584 (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def aux_sym_8005 (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := aux_sym_3584 i) (by simp [aux_sym_3584])

private lemma alg_hom_eq_of_poly_lem_13 (i : Fin 2) (p : Polynomial ℚ) :
    aux_sym_8005 i (algebraMap _ _ (polyRingHomEvalDef_2 i p)) = p := by
  have key : (aux_sym_8005 i).comp ((algebraMap (Away aux_sym_8591 (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (polyRingHomEvalDef_2 i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (aux_sym_8005 i) h
    simp only [map_mul, aux_sym_8005, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, polyRingHomEvalDef_2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, aux_sym_8349, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, aux_sym_8005]
    fin_cases i <;> simpa [aux_sym_3584] using h2
  exact RingHom.congr_fun key p

private lemma aux_injective_lem_102 (i : Fin 2) : Function.Injective (polyRingHomEvalDef_2 i) :=
  Function.LeftInverse.injective (g := fun y ↦ aux_sym_8005 i (algebraMap _ _ y))
    (alg_hom_eq_of_poly_lem_13 i)

private lemma mvpoly_alg_hom_eq_lem_28 (r : aux_sym_8591 0) :
    r = algebraMap ℚ (aux_sym_8591 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma mvpoly_eq_lem_216 :
    Algebra.adjoin (aux_sym_8591 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ aux_sym_8591 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : aux_sym_8591 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma prod_of_mvpoly_sum_lem (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (aux_sym_5436 : Fin 2 → ℕ)
    (hai : ∑ k, aux_sym_5436 k • 1 = a • 1) (hmem : (∏ k, X k ^ aux_sym_5436 k : MvPolynomial (Fin 2) ℚ) ∈
      aux_sym_8591 (a • 1)) :
    Away.mk aux_sym_8591 (aux_sym_3373 i) a (∏ k, X k ^ aux_sym_5436 k) hmem =
      aux_sym_8349 i j ^ aux_sym_5436 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, aux_sym_8349, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma aux_surjective_lem_73 (i : Fin 2) : Function.Surjective (polyRingHomEvalDef_2 i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (aux_sym_3373 i) (Fin 2) X
    mvpoly_eq_lem_216 (fun _ ↦ 1) aux_sym_3373
  have hx : x ∈ Algebra.adjoin (aux_sym_8591 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (polyRingHomEvalDef_2 i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, aux_sym_5436, hai, _, rfl⟩ := hy
    rw [prod_of_mvpoly_sum_lem i (i + 1) hij a aux_sym_5436 hai]
    exact ⟨Polynomial.X ^ aux_sym_5436 (i + 1), by simp [polyRingHomEvalDef_2]⟩
  | algebraMap r =>
    rw [mvpoly_alg_hom_eq_lem_28 r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [polyRingHomEvalDef_2, ringHomDef_134]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def polyRingHomDef (i : Fin 2) : Polynomial ℚ ≃+* Away aux_sym_8591 (X i) :=
  RingEquiv.ofBijective (polyRingHomEvalDef_2 i) ⟨aux_injective_lem_102 i, aux_surjective_lem_73 i⟩

private noncomputable def auxDef_10895 (i : Fin 2) :
    Away aux_sym_8591 (X i) →+* aux_sym_3157.functionField :=
  haveI := aux_lem_27615 i
  (aux_sym_3157.germToFunctionField (auxDef_10157 i)).hom.comp
    (Proj.awayToSection aux_sym_8591 (X i)).hom

private lemma aux_eq_lem_12758 : auxDef_1694 = auxDef_10895 0 (aux_sym_8349 0 1) := rfl

private lemma aux_mem_lem_2780 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma of_mvpoly_lem_160 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away aux_sym_8591 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma aux_nonempty_lem_35 : Nonempty (Proj.basicOpen aux_sym_8591 (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (aux_sym_3373 0) (aux_sym_3373 1)
  have := of_mvpoly_lem_160 (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen aux_sym_8591 _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away aux_sym_8591 (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, aux_mem_lem_2780 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway aux_sym_8591 _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma of_mvpoly_lem_304 (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ aux_sym_8591 1) (hx : X 0 * X 1 = X i * g)
    (a : Away aux_sym_8591 (X i)) :
    haveI := aux_nonempty_lem_35
    auxDef_10895 i a = aux_sym_3157.germToFunctionField (Proj.basicOpen aux_sym_8591 (X 0 * X 1))
      (Proj.awayToSection aux_sym_8591 (X 0 * X 1) (awayMap aux_sym_8591 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection aux_sym_8591 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [auxDef_10895, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma aux_eq_lem_1142 :
    awayMap aux_sym_8591 (aux_sym_3373 1) (x := X 0 * X 1) rfl (aux_sym_8349 0 1) *
      awayMap aux_sym_8591 (aux_sym_3373 0) (x := X 0 * X 1) (mul_comm _ _)
        (aux_sym_8349 1 0) = 1 := by
  apply val_injective
  rw [val_mul, aux_sym_8349, aux_sym_8349, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma aux_eq_lem_13065 : auxDef_1694⁻¹ = auxDef_10895 1 (aux_sym_8349 1 0) := by
  have := aux_nonempty_lem_35
  rw [aux_eq_lem_12758]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [of_mvpoly_lem_304 0 (aux_sym_3373 1) rfl,
    of_mvpoly_lem_304 1 (aux_sym_3373 0) (mul_comm _ _), ← map_mul, ← map_mul,
    aux_eq_lem_1142, map_one, map_one]

private lemma aux_eq_lem_13831 (b : Fin 2) :
    auxDef_10895 b (aux_sym_8349 b (b + 1)) = aux_sym_8884 (b + 1) / aux_sym_8884 b := by
  fin_cases b
  · change auxDef_10895 0 (aux_sym_8349 0 1) = aux_sym_8884 1 / aux_sym_8884 0
    simp [aux_sym_8884, aux_eq_lem_12758]
  · change auxDef_10895 1 (aux_sym_8349 1 0) = aux_sym_8884 0 / aux_sym_8884 1
    simp [aux_sym_8884, ← aux_eq_lem_13065]

theorem aux_lem_9916 : polyRingHomAlgHomDef_11 := by
  intro b
  have := aux_lem_27615 b
  let iso := Proj.basicOpenIsoAway aux_sym_8591 (X b) (aux_sym_3373 b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (polyRingHomDef b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := aux_sym_3157) hx, ← aux_eq_lem_13831]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, polyRingHomDef,
    RingEquiv.ofBijective_apply, polyRingHomEvalDef_2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end aux_sym_5167.V.aux_sym_956
