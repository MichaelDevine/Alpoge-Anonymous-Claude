module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] AuxNs4306.witt_lem_2
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev mvpolyDef_286 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma aux_mem_lem_2459 : mvpolyDef_286 ∈ aux_sym_8591 (3 • 1) := by
  have h0 := aux_sym_3373 0
  have h1 := aux_sym_3373 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private lemma nonempty_of_mvpoly_lem {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ aux_sym_8591 m)
    (hm : 0 < m) (aux_sym_706 : f ≠ 0) : Nonempty (Proj.basicOpen aux_sym_8591 f) := by
  have := of_mvpoly_lem_160 aux_sym_706
  have hU := Proj.isAffineOpen_basicOpen aux_sym_8591 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away aux_sym_8591 f)) := inferInstance
  exact ⟨⟨_, aux_mem_lem_2780 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway aux_sym_8591 f hf hm).inv.hom q)⟩⟩

private noncomputable def auxDef_10895 (i : Fin 2) :
    Away aux_sym_8591 (MvPolynomial.X i) →+* aux_sym_3157.functionField :=
  haveI : Nonempty (auxDef_10157 i) := aux_lem_27615 i
  (aux_sym_3157.germToFunctionField (auxDef_10157 i)).hom.comp
    (Proj.awayToSection aux_sym_8591 (MvPolynomial.X i)).hom

private noncomputable def aux_sym_8349 (i j : Fin 2) : Away aux_sym_8591 (MvPolynomial.X i) :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 1 (MvPolynomial.X j)
    (by simpa using aux_sym_3373 j)

private noncomputable def mvpolyDef_81 (i : Fin 2) : Away aux_sym_8591 (MvPolynomial.X i) :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 3 mvpolyDef_286 aux_mem_lem_2459

private lemma aux_eq_lem_12758 : auxDef_1694 = auxDef_10895 0 (aux_sym_8349 0 1) := rfl

private lemma aux_eq_lem_6105 (i : Fin 2) : aux_sym_8349 i i = 1 := by
  apply val_injective
  rw [aux_sym_8349, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma aux_lem_17124 (i : Fin 2) :
    mvpolyDef_81 i + aux_sym_8349 i 0 * aux_sym_8349 i 1 * aux_sym_8349 i 0 =
      aux_sym_8349 i 0 * aux_sym_8349 i 1 * aux_sym_8349 i 1 := by
  apply val_injective
  simp only [val_add, val_mul, mvpolyDef_81, aux_sym_8349, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma aux_nonempty_lem_35 :
    Nonempty (Proj.basicOpen aux_sym_8591 (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  nonempty_of_mvpoly_lem (SetLike.mul_mem_graded (aux_sym_3373 0) (aux_sym_3373 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma of_mvpoly_lem_304 (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ aux_sym_8591 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away aux_sym_8591 (MvPolynomial.X i)) :
    haveI := aux_nonempty_lem_35
    auxDef_10895 i a = aux_sym_3157.germToFunctionField
      (Proj.basicOpen aux_sym_8591 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection aux_sym_8591 (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap aux_sym_8591 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection aux_sym_8591 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [auxDef_10895, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma aux_eq_lem_1142 :
    awayMap aux_sym_8591 (aux_sym_3373 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (aux_sym_8349 0 1) *
      awayMap aux_sym_8591 (aux_sym_3373 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (aux_sym_8349 1 0) = 1 := by
  apply val_injective
  rw [val_mul, aux_sym_8349, aux_sym_8349, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma aux_eq_lem_11829 :
    auxDef_10895 0 (aux_sym_8349 0 1) * auxDef_10895 1 (aux_sym_8349 1 0) = 1 := by
  have := aux_nonempty_lem_35
  rw [of_mvpoly_lem_304 0 (aux_sym_3373 1) rfl,
    of_mvpoly_lem_304 1 (aux_sym_3373 0) (mul_comm _ _), ← map_mul, ← map_mul,
    aux_eq_lem_1142, map_one, map_one]

private lemma aux_eq_lem_13065 : auxDef_1694⁻¹ = auxDef_10895 1 (aux_sym_8349 1 0) := by
  rw [aux_eq_lem_12758]
  exact (eq_inv_of_mul_eq_one_right aux_eq_lem_11829).symm

private lemma number_field_mvpoly_lem_2 (f : Fin 2 → aux_sym_3157.functionField) :
    @MvPolynomial.aeval ℚ aux_sym_3157.functionField (Fin 2) _ _ schemeRingHomDef_11 f
        (mvpolyDef_128.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ aux_sym_3157.functionField := schemeRingHomDef_11
  simp [mvpolyDef_128]

private lemma aux_lem_5307 :
    @Eq aux_sym_3157.functionField (algHomAevalDef_6 0) (auxDef_1694 * (auxDef_1694 - 1)) := by
  refine (number_field_mvpoly_lem_2
    (fun i ↦ aux_sym_8884 i / aux_sym_8884 0)).trans ?_
  simp [aux_sym_8884]

private lemma aux_lem_8689 :
    @Eq aux_sym_3157.functionField (algHomAevalDef_6 1) (auxDef_1694⁻¹ * (1 - auxDef_1694⁻¹)) := by
  have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_lem_12798
  refine (number_field_mvpoly_lem_2
    (fun i ↦ aux_sym_8884 i / aux_sym_8884 1)).trans ?_
  simp [aux_sym_8884, div_self ht]

private lemma aux_eq_lem_10571 :
    auxDef_10895 0 (mvpolyDef_81 0) = algHomAevalDef_6 0 := by
  refine Eq.trans ?_ aux_lem_5307.symm
  have h := congrArg (auxDef_10895 0) (aux_lem_17124 0)
  simp only [map_add, map_mul, aux_eq_lem_6105, map_one, ← aux_eq_lem_12758] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma aux_eq_lem_3851 :
    auxDef_10895 1 (mvpolyDef_81 1) = algHomAevalDef_6 1 := by
  refine Eq.trans ?_ aux_lem_8689.symm
  have h := congrArg (auxDef_10895 1) (aux_lem_17124 1)
  simp only [map_add, map_mul, aux_eq_lem_6105, map_one, ← aux_eq_lem_13065] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma aux_eq_lem_3601 (b : Fin 2) :
    auxDef_10895 b (mvpolyDef_81 b) = algHomAevalDef_6 b := by
  fin_cases b
  exacts [aux_eq_lem_10571, aux_eq_lem_3851]

private lemma mvpoly_alg_hom_eq_lem_45 (i : Fin 2) (x : aux_sym_3157)
    (hx : x ∈ auxDef_10157 i) (a : Away aux_sym_8591 (MvPolynomial.X i)) :
    algebraMap (aux_sym_3157.presheaf.stalk x) aux_sym_3157.functionField
      (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
        (Proj.awayToSection aux_sym_8591 (MvPolynomial.X i) a)) = auxDef_10895 i a := by
  have : Nonempty (auxDef_10157 i) := aux_lem_27615 i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := aux_sym_3157) hx _

private def schemeDef_115 (x : aux_sym_3157) : ProjectiveSpectrum aux_sym_8591 := x

private instance h_step_31401 (x : ProjectiveSpectrum aux_sym_8591) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma mvpoly_iff_lem_6 (i : Fin 2) (x : aux_sym_3157) (hx : x ∈ auxDef_10157 i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ aux_sym_8591 (n • 1)) :
    IsUnit (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
      (Proj.awayToSection aux_sym_8591 (MvPolynomial.X i)
        (Away.mk aux_sym_8591 (aux_sym_3373 i) n g hg))) ↔
      g ∉ (schemeDef_115 x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (schemeDef_115 x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' aux_sym_8591 (schemeDef_115 x)
      (aux_sym_3157.presheaf.germ (auxDef_10157 i) x hx
        (Proj.awayToSection aux_sym_8591 (MvPolynomial.X i)
          (Away.mk aux_sym_8591 (aux_sym_3373 i) n g hg))) =
      mapId aux_sym_8591 (Submonoid.powers_le.mpr hxi)
        (Away.mk aux_sym_8591 (aux_sym_3373 i) n g hg) :=
    Proj.stalkIso'_germ aux_sym_8591 _ (schemeDef_115 x) hx _
  have h2 : (mapId aux_sym_8591 (Submonoid.powers_le.mpr hxi)
        (Away.mk aux_sym_8591 (aux_sym_3373 i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (schemeDef_115 x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (schemeDef_115 x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have aux_sym_6589 : IsUnit (mapId aux_sym_8591 (Submonoid.powers_le.mpr hxi)
        (Away.mk aux_sym_8591 (aux_sym_3373 i) n g hg)) ↔
      g ∉ (schemeDef_115 x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' aux_sym_8591 (schemeDef_115 x))).symm.trans ?_
  convert aux_sym_6589 using 2

private lemma aux_iff_lem_1870 (x : aux_sym_3157) :
    x ∈ (aux_decl_1020 : Set aux_sym_3157) ↔ mvpolyDef_286 ∈ (schemeDef_115 x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus aux_sym_8591 (schemeDef_115 x) {mvpolyDef_286}).trans
    Set.singleton_subset_iff

private lemma ideal_alg_hom_mem_lem_4 (b : Fin 2) (h : Γ(aux_sym_3157, auxDef_10157 b))
    (h_step_3470 : (Ideal.span {h}).IsRadical)
    (aux_sym_1515 : ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 b),
      algebraMap _ aux_sym_3157.functionField
          (aux_sym_3157.presheaf.germ (auxDef_10157 b) x hx h) =
        algHomAevalDef_6 b) :
    (auxDef_5081 b).2.fromSpec ⁻¹' (aux_decl_1020 : Set aux_sym_3157) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 b),
        algebraMap _ aux_sym_3157.functionField
            (aux_sym_3157.presheaf.germ (auxDef_10157 b) x hx h) =
          algHomAevalDef_6 b := by
  refine ⟨?_, h_step_3470, aux_sym_1515⟩
  ext q
  have hU : IsAffineOpen (auxDef_10157 b) := (auxDef_5081 b).2
  have hx : hU.fromSpec q ∈ auxDef_10157 b := aux_mem_lem_2780 hU q
  have h_step_41252 : aux_sym_3157.presheaf.germ (auxDef_10157 b) _ hx h =
      aux_sym_3157.presheaf.germ (auxDef_10157 b) _ hx
        (Proj.awayToSection aux_sym_8591 (MvPolynomial.X b) (mvpolyDef_81 b)) := by
    apply IsFractionRing.injective (aux_sym_3157.presheaf.stalk _) aux_sym_3157.functionField
    rw [aux_sym_1515, mvpoly_alg_hom_eq_lem_45]
    exact (aux_eq_lem_3601 b).symm
  have hb : hU.fromSpec q ∈ aux_sym_3157.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(aux_sym_3157, auxDef_10157 b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (mvpoly_iff_lem_6 b _ hx aux_mem_lem_2459).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) h_step_41252)).symm
  have hT : hU.fromSpec q ∈ (aux_decl_1020 : Set aux_sym_3157) ↔ h ∈ q.asIdeal :=
    (aux_iff_lem_1870 _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma poly_ideal_lem_4 :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma ideal_of_ring_hom_lem_3 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem aux_lem_16908 : auxDef_13102 := by
  intro aux_sym_8159
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := aux_sym_8159 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), ideal_alg_hom_mem_lem_4 0 _
      (ideal_of_ring_hom_lem_3 e poly_ideal_lem_4) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ aux_lem_5307.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [aux_sym_8884]
  · obtain ⟨e, he⟩ := aux_sym_8159 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), ideal_alg_hom_mem_lem_4 1 _
      (ideal_of_ring_hom_lem_3 e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact poly_ideal_lem_4
    refine Eq.trans ?_ aux_lem_8689.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [aux_sym_8884]

end aux_sym_5167.V.aux_sym_956
