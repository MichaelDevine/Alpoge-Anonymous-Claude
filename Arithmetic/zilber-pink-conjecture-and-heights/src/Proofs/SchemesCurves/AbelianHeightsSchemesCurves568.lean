module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart2
public import Proofs.PolynomialRings.CoreArithmeticNs3048PolynomialRingsMvpoly
public import Proofs.SchemesCurves.PolynomialRingsNs260SchemesCurves740

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev schemesCurvesDef_568 (M : ℕ) (f : Frame g M) : IsAbsMemPred30 g M :=
  ⟨combinatoricsGraphDef_520 M f, matrix_linear_mem_lem_1772 M f⟩

abbrev schemesCurvesDef_358 (M : ℕ) (a : CoreArithmeticNs3768 g M) : IsAbsMemPred30 g M :=
  ⟨matrixSumMatrixDef_10 M a, matrix_linear_mem_lem_1004 M a⟩

private def matrixLinearDef_18 (g M : ℕ) : IsAbsMemPred30 g M →ₐ[ℚ] WittSubspaceStruct322 g :=
  (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (IsAbsMemPred30 g M).val

private theorem schemes_curves_eq_lem_3994 (r : IsAbsMemPred30 g M) :
    matrixLinearDef_18 g M r = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) r.1 := rfl

private theorem inj_prop_lem_54 (g M : ℕ) : Function.Injective (matrixLinearDef_18 g M) :=
  (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp Subtype.val_injective

private theorem schemes_curves_mem_lem_246 (r : IsAbsMemPred30 g M) : matrixLinearDef_18 g M r ∈ matrixLinearDef_674 g M :=
  ⟨r.1, r.2, rfl⟩

private theorem polynomial_rings_prop_lem_1978 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem schemes_curves_eq_lem_3574 (hfin : IsSubmoduleExistsPred54 g M) :
    ∃ s : Set (IsAbsMemPred30 g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (combinatoricsGraphDef_64 g)) ∪ Set.range (schemesCurvesDef_358 M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (combinatoricsGraphDef_64 g)) ∪
      Set.range (schemesCurvesDef_358 M))).map (IsAbsMemPred30 g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M)))
        (s : Set (combinatoricsGraphDef_64 g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M)))
        (s : Set (combinatoricsGraphDef_64 g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (combinatoricsGraphDef_64 g)) ∪
          Set.range (schemesCurvesDef_358 M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ IsAbsMemPred30 g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨schemesCurvesDef_358 M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem schemes_curves_eq_zero_lem_60 : matrixLinearDef_18 g M 0 = 0 := map_zero (matrixLinearDef_18 g M)

private theorem schemes_curves_eq_lem_784 (a b : IsAbsMemPred30 g M) : matrixLinearDef_18 g M (a + b) = matrixLinearDef_18 g M a + matrixLinearDef_18 g M b :=
  map_add (matrixLinearDef_18 g M) a b

private theorem matrix_eq_lem_1256 (a b : IsAbsMemPred30 g M) : matrixLinearDef_18 g M (a * b) = matrixLinearDef_18 g M a * matrixLinearDef_18 g M b :=
  map_mul (matrixLinearDef_18 g M) a b

private theorem schemes_curves_eq_lem_3996 (a : IsAbsMemPred30 g M) (k : ℕ) : matrixLinearDef_18 g M (a ^ k) = matrixLinearDef_18 g M a ^ k :=
  map_pow (matrixLinearDef_18 g M) a k

private theorem witt_subspace_prop_lem_20 {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem mvpoly_poly_prop_lem_374 {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact polynomial_rings_prop_lem_1978 h e.toRingEquiv

private theorem schemes_curves_mem_lem_214 {s : Set (IsAbsMemPred30 g M)} (h_step_hyp_16792 : Algebra.adjoin ℚ s = ⊤)
    (t' : WittSubspaceStruct322 g) (c : IsAbsMemPred30 g M) :
    matrixLinearDef_18 g M c ∈ Algebra.adjoin ℚ (insert t' (matrixLinearDef_18 g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, h_step_hyp_16792]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem matrix_prop_lem_8 (f : Frame g M) :
    (Matrix.of fun a j ↦ matrixLinearDef_372 (g := g) a (matrixLinearDef_18 g M (schemesCurvesDef_358 M (f j)))).det =
      matrixLinearDef_18 g M (schemesCurvesDef_568 M f) :=
  matrix_det_eq_lem_284 fun j ↦ matrixSumMatrixDef_10 M (f j)

private theorem matrix_prop_lem_30 {s : Set (IsAbsMemPred30 g M)} (h_step_hyp_16792 : Algebra.adjoin ℚ s = ⊤)
    (t' : WittSubspaceStruct322 g) (f : Frame g M) (y : IsAbsMemPred30 g M) (i : matrixDef_596 g) :
    ((Matrix.of fun a j ↦ matrixLinearDef_372 (g := g) a (matrixLinearDef_18 g M (schemesCurvesDef_358 M (f j)))).updateCol i
      fun a ↦ matrixLinearDef_372 a (matrixLinearDef_18 g M y)).det ∈ Algebra.adjoin ℚ (insert t' (matrixLinearDef_18 g M '' s)) := by
  have h_eq_hyp_8270 : (Matrix.of fun a j ↦ matrixLinearDef_372 (g := g) a
      (matrixLinearDef_18 g M (schemesCurvesDef_358 M (f j)))).updateCol i (fun a ↦ matrixLinearDef_372 a (matrixLinearDef_18 g M y)) =
      Matrix.of fun a j ↦ matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
        (Function.update (fun s ↦ matrixSumMatrixDef_10 M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [h_eq_hyp_8270, matrix_det_eq_lem_284]
  exact schemes_curves_mem_lem_214 h_step_hyp_16792 t' ⟨_, matrix_linear_mem_lem_682 y.2 f i⟩

private theorem mvpoly_poly_ne_zero_lem_152 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M)
    (f : Frame g M) (h0 : combinatoricsGraphDef_520 M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (IsAbsMemPred30 g M)
      (Localization.Away (algebraMap ℚ (IsAbsMemPred30 g M) a * schemesCurvesDef_568 M f)) (schemesCurvesDef_358 M (f i))) :
        MvPolynomial (matrixDef_596 g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have coeff_ne_zero_of_val_lem : matrixLinearDef_18 g M (schemesCurvesDef_568 M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))).mpr h0
  obtain ⟨s, hsfin, h_step_hyp_16792⟩ := schemes_curves_eq_lem_3574 hfin
  exact CoreArithmeticNs3048.polynomial_rings_prop_of_inj_lem_24 (A := ℚ) (K := ℚ) (H := WittSubspaceStruct322 g) (matrixLinearDef_18 g M)
    (inj_prop_lem_54 g M) s hsfin h_step_hyp_16792 (schemesCurvesDef_568 M f) (matrixLinearDef_18 g M (schemesCurvesDef_568 M f))⁻¹
    (mul_inv_cancel₀ coeff_ne_zero_of_val_lem) (fun i ↦ schemesCurvesDef_358 M (f i)) (fun i ↦ matrixLinearDef_372 i)
    (matrixLinearDef_18 g M (schemesCurvesDef_568 M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [matrix_prop_lem_8]; exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem) (fun y _ i ↦ matrix_prop_lem_30 h_step_hyp_16792 _ f y i) matrix_linear_mem_lem_1702

theorem mvpoly_poly_eq_lem_404 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (IsAbsMemPred30 g M) (Localization.Away (schemesCurvesDef_568 M f)) (schemesCurvesDef_358 M (f i))) :
      MvPolynomial (matrixDef_596 g) ℚ →ₐ[ℚ] Localization.Away (schemesCurvesDef_568 M f)).toRingHom.Etale := by
  by_cases h0 : combinatoricsGraphDef_520 M f = 0
  · have ht : schemesCurvesDef_568 M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (schemesCurvesDef_568 M f))
      (schemesCurvesDef_568 M f)
    have h1 : algebraMap (IsAbsMemPred30 g M) (Localization.Away (schemesCurvesDef_568 M f)) (schemesCurvesDef_568 M f) = 0 :=
      (congrArg (algebraMap (IsAbsMemPred30 g M) (Localization.Away (schemesCurvesDef_568 M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact witt_subspace_prop_lem_20 _
  obtain ⟨a, ha, het⟩ := mvpoly_poly_ne_zero_lem_152 hfin matrix_linear_mem_lem_1702 f h0
  exact mvpoly_poly_prop_lem_374 ((IsUnit.mk0 a ha).map _) _ het

private theorem schemes_curves_exists_of_inj_lem_2 {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have h_inj_hyp_334 : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) h_inj_hyp_334
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap h_inj_hyp_334 z
  have h_le_hyp_5122 : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← h_le_hyp_5122] at hxA
  have h_step_hyp_42424 : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp h_step_hyp_42424
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have h_step_hyp_21018 : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← h_le_hyp_5122, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp h_step_hyp_21018
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem schemes_curves_prop_lem_1320 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M)
    (f : Frame g M) (h0 : combinatoricsGraphDef_520 M f ≠ 0) : IsIntegrallyClosed (Localization.Away (schemesCurvesDef_568 M f)) := by
  have matrix_linear_exists_lem_1318 : schemesCurvesDef_568 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (schemesCurvesDef_568 M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors matrix_linear_exists_lem_1318)
  let : Algebra (MvPolynomial (matrixDef_596 g) ℚ) (Localization.Away (schemesCurvesDef_568 M f)) :=
    (aeval (fun i ↦ algebraMap (IsAbsMemPred30 g M) (Localization.Away (schemesCurvesDef_568 M f))
      (schemesCurvesDef_358 M (f i))) : MvPolynomial (matrixDef_596 g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (matrixDef_596 g) ℚ) (Localization.Away (schemesCurvesDef_568 M f)) :=
    mvpoly_poly_eq_lem_404 hfin matrix_linear_mem_lem_1702 f
  exact Arithmetic2.PolynomialRingsNs260.schemes_curves_prop_lem_740 (P := MvPolynomial (matrixDef_596 g) ℚ)

private theorem mvpoly_poly_eq_lem_2038 {x : WittSubspaceStruct322 g} (hx : x ∈ matrixLinearDef_302 g M) :
    ∃ p q : IsAbsMemPred30 g M, x = matrixLinearDef_18 g M p / matrixLinearDef_18 g M q := by
  rw [matrixLinearDef_302, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem schemes_curves_prop_lem_1278 {x : WittSubspaceStruct322 g} (hxi : IsIntegral (matrixLinearDef_674 g M) x) :
    IsIntegral (IsAbsMemPred30 g M) x := by
  let e : IsAbsMemPred30 g M ≃ₐ[ℚ] matrixLinearDef_674 g M := Subalgebra.equivMapOfInjective (IsAbsMemPred30 g M)
    (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)) (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
  have hcomp : (algebraMap (IsAbsMemPred30 g M) (WittSubspaceStruct322 g)).comp e.symm.toRingHom =
      (RingHom.id (WittSubspaceStruct322 g)).comp (algebraMap (matrixLinearDef_674 g M) (WittSubspaceStruct322 g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem schemes_curves_mem_lem_268 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M)
    (f : Frame g M) {x : WittSubspaceStruct322 g} (hx : x ∈ matrixLinearDef_302 g M) (hxi : IsIntegral (matrixLinearDef_674 g M) x) :
    ∃ k : ℕ, x * matrixLinearDef_18 g M (schemesCurvesDef_568 M f) ^ k ∈ matrixLinearDef_674 g M := by
  by_cases h0 : combinatoricsGraphDef_520 M f = 0
  · refine ⟨1, ?_⟩
    have h1 : matrixLinearDef_18 g M (schemesCurvesDef_568 M f) = 0 := by
      rw [schemes_curves_eq_lem_3994]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have matrix_linear_exists_lem_1318 : schemesCurvesDef_568 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := schemes_curves_prop_lem_1320 hfin matrix_linear_mem_lem_1702 f h0
  obtain ⟨p, q, rfl⟩ := mvpoly_poly_eq_lem_2038 hx
  obtain ⟨k, c, hc⟩ := schemes_curves_exists_of_inj_lem_2 (K := WittSubspaceStruct322 g) (inj_prop_lem_54 g M) matrix_linear_exists_lem_1318
    (schemes_curves_prop_lem_1278 hxi)
  refine ⟨k, ?_⟩
  have hc' : matrixLinearDef_18 g M c = matrixLinearDef_18 g M p / matrixLinearDef_18 g M q * matrixLinearDef_18 g M (schemesCurvesDef_568 M f) ^ k := hc
  rw [← hc']
  exact schemes_curves_mem_lem_246 c

theorem schemes_curves_mem_lem_352 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M)
    (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) {n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) {x : WittSubspaceStruct322 g} (hx : x ∈ matrixLinearDef_302 g M)
    (hxi : IsIntegral (matrixLinearDef_674 g M) x) :
    ∃ m : ℕ, x * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n) ^ m ∈ matrixLinearDef_674 g M := by
  classical
  let J : Ideal (IsAbsMemPred30 g M) :=
    { carrier := {r | x * matrixLinearDef_18 g M r ∈ matrixLinearDef_674 g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * matrixLinearDef_18 g M (a + b) ∈ matrixLinearDef_674 g M
        rw [schemes_curves_eq_lem_784, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * matrixLinearDef_18 g M 0 ∈ matrixLinearDef_674 g M
        rw [schemes_curves_eq_zero_lem_60, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * matrixLinearDef_18 g M (c * r) ∈ matrixLinearDef_674 g M
        rw [matrix_eq_lem_1256, mul_left_comm]
        exact mul_mem (schemes_curves_mem_lem_246 c) hr }
  have hW : ∀ f, schemesCurvesDef_568 M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := schemes_curves_mem_lem_268 hfin matrix_linear_mem_lem_1702 f hx hxi
    refine ⟨k, ?_⟩
    change x * matrixLinearDef_18 g M (schemesCurvesDef_568 M f ^ k) ∈ matrixLinearDef_674 g M
    rwa [schemes_curves_eq_lem_3996]
  have h_mem_hyp_2074 : Ideal.span (Set.range fun f : Frame g M => schemesCurvesDef_568 M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, IsCombinatoricsGraphEqPred32 σ → IsProdIffPred4 M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono h_mem_hyp_2074 (h_integral_hyp_2.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨sumDef_478 M n, matrix_linear_mem_lem_862 M n⟩ : IsAbsMemPred30 g M) =
      ∑ σ, (n σ : IsAbsMemPred30 g M) * IsProdIffPred4 M σ := by
    apply Subtype.ext
    simp [sumDef_478]
  have hch : (⟨sumDef_478 M n, matrix_linear_mem_lem_862 M n⟩ : IsAbsMemPred30 g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * matrixLinearDef_18 g M (⟨sumDef_478 M n, matrix_linear_mem_lem_862 M n⟩ ^ m) ∈ matrixLinearDef_674 g M := hm
  rwa [schemes_curves_eq_lem_3996] at h

end Arithmetic2.AbelianHeights
