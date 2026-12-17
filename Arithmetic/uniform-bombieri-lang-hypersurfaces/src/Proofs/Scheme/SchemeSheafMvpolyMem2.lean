module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma aux_mem_lem_2780 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma aux_iff_lem_1551 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    AuxNs1037 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := aux_mem_lem_2780 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma aux_sym_9764 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, AuxNs1037 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra aux_sym_8036
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I aux_sym_8036
      obtain ⟨s, hs, hsy⟩ := (aux_iff_lem_1551 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (aux_mem_lem_2780 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

private lemma of_mvpoly_lem_160 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away aux_sym_8591 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma nonempty_of_mvpoly_lem {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ aux_sym_8591 m)
    (hm : 0 < m) (aux_sym_706 : f ≠ 0) : Nonempty (Proj.basicOpen aux_sym_8591 f) := by
  have := of_mvpoly_lem_160 aux_sym_706
  have hU := Proj.isAffineOpen_basicOpen aux_sym_8591 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away aux_sym_8591 f)) := inferInstance
  exact ⟨⟨_, aux_mem_lem_2780 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway aux_sym_8591 f hf hm).inv.hom q)⟩⟩

private lemma aux_nonempty_lem_43 (i : Fin 2) : Nonempty (auxDef_10157 i) :=
  nonempty_of_mvpoly_lem (aux_sym_3373 i) one_pos (X_ne_zero i)

private noncomputable def auxDef_10895 [IsIntegral aux_sym_3157] (i : Fin 2) :
    Away aux_sym_8591 (X i) →+* aux_sym_3157.functionField :=
  haveI := aux_nonempty_lem_43 i
  (aux_sym_3157.germToFunctionField (auxDef_10157 i)).hom.comp
    (Proj.awayToSection aux_sym_8591 (X i)).hom

private noncomputable def aux_sym_8349 (i j : Fin 2) : Away aux_sym_8591 (X i) :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 1 (X j) (by simpa using aux_sym_3373 j)

private lemma aux_lem_23757 [IsIntegral aux_sym_3157] (i : Fin 2) :
    haveI := aux_nonempty_lem_43 i
    Set.range (aux_sym_3157.germToFunctionField (auxDef_10157 i)) = Set.range (auxDef_10895 i) := by
  have := aux_nonempty_lem_43 i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway aux_sym_8591 (X i) (aux_sym_3373 i) one_pos).inv s, ?_⟩
    simp only [auxDef_10895, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway aux_sym_8591 (X i) (aux_sym_3373 i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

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

private lemma aux_mem_lem_86 [IsIntegral aux_sym_3157] (i j : Fin 2) (hij : i ≠ j)
    (x : Away aux_sym_8591 (X i)) :
    auxDef_10895 i x ∈ @Algebra.adjoin ℚ _ _ _ schemeRingHomDef_11 {auxDef_10895 i (aux_sym_8349 i j)} := by
  let := schemeRingHomDef_11
  have htop := Away.adjoin_mk_prod_pow_eq_top (aux_sym_3373 i) (Fin 2) X
    mvpoly_eq_lem_216 (fun _ ↦ 1) aux_sym_3373
  have hx : x ∈ Algebra.adjoin (aux_sym_8591 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, aux_sym_5436, hai, _, rfl⟩ := hy
    rw [prod_of_mvpoly_sum_lem i j hij a aux_sym_5436 hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [mvpoly_alg_hom_eq_lem_28 r]
    have h := eq_ratCast ((auxDef_10895 i).comp ((algebraMap (aux_sym_8591 0)
      (Away aux_sym_8591 (X i))).comp (algebraMap ℚ (aux_sym_8591 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ aux_sym_3157.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma aux_iff_lem_2039 [IsIntegral aux_sym_3157] (i j : Fin 2) (hij : i ≠ j)
    (y : aux_sym_3157.functionField) :
    (∀ x ∈ auxDef_10157 i, AuxNs1037 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeRingHomDef_11 {auxDef_10895 i (aux_sym_8349 i j)} := by
  let := schemeRingHomDef_11
  have := aux_nonempty_lem_43 i
  rw [← aux_sym_9764
    (Proj.isAffineOpen_basicOpen aux_sym_8591 (X i) (aux_sym_3373 i) one_pos),
    aux_lem_23757]
  constructor
  · rintro ⟨x, rfl⟩
    exact aux_mem_lem_86 i j hij x
  · intro hy
    let T : Subalgebra ℚ aux_sym_3157.functionField :=
      { (auxDef_10895 i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (aux_sym_8591 0) (Away aux_sym_8591 (X i))
            (algebraMap ℚ (aux_sym_8591 0) q), ?_⟩
          have h := eq_ratCast ((auxDef_10895 i).comp ((algebraMap (aux_sym_8591 0)
            (Away aux_sym_8591 (X i))).comp (algebraMap ℚ (aux_sym_8591 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {auxDef_10895 i (aux_sym_8349 i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨aux_sym_8349 i j, rfl⟩)
    exact hle hy

private lemma aux_eq_lem_12758 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    auxDef_1694 = auxDef_10895 0 (aux_sym_8349 0 1) := rfl

private lemma aux_nonempty_lem_35 : Nonempty (Proj.basicOpen aux_sym_8591 (X 0 * X 1)) :=
  nonempty_of_mvpoly_lem (SetLike.mul_mem_graded (aux_sym_3373 0) (aux_sym_3373 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma of_mvpoly_lem_304 [IsIntegral aux_sym_3157] (i : Fin 2)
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

private lemma aux_eq_lem_13065 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    auxDef_1694⁻¹ = auxDef_10895 1 (aux_sym_8349 1 0) := by
  have := aux_nonempty_lem_35
  rw [aux_eq_lem_12758]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [of_mvpoly_lem_304 0 (aux_sym_3373 1) rfl,
    of_mvpoly_lem_304 1 (aux_sym_3373 0) (mul_comm _ _), ← map_mul, ← map_mul,
    aux_eq_lem_1142, map_one, map_one]

theorem aux_lem_3871 : auxDef_11996 := by
  intro _ _ y
  rw [aux_eq_lem_13065, aux_eq_lem_12758]
  exact ⟨aux_iff_lem_2039 0 1 (by decide) y, aux_iff_lem_2039 1 0 (by decide) y⟩

end aux_sym_5167.V.aux_sym_956
